//! Generated runner binaries: proptest (differential testing), bench (interleaved timing)
//! and replay (run a Kani counterexample natively through both versions).
use crate::model::*;

/// Proptest value type for a parameter.
fn pt_ty(p: &Param) -> String {
    match &p.kind {
        ParamKind::Value { ty } => ty.rust(),
        ParamKind::RefArray { elem, len } | ParamKind::MutArray { elem, len } => format!("[{}; {len}]", elem.rust()),
        ParamKind::Slice { elem, .. } | ParamKind::MutSlice { elem, .. } => format!("Vec<{}>", elem.rust()),
    }
}

/// Fixed-size storage type (bench + replay).
fn buf_ty(p: &Param) -> String {
    match &p.kind {
        ParamKind::Value { ty } => ty.rust(),
        ParamKind::RefArray { elem, len } | ParamKind::MutArray { elem, len } => format!("[{}; {len}]", elem.rust()),
        ParamKind::Slice { elem, bound } | ParamKind::MutSlice { elem, bound } => format!("SliceBuf<{}, {bound}>", elem.rust()),
    }
}

fn pt_strat(p: &Param) -> String {
    match &p.kind {
        ParamKind::Slice { elem, bound } | ParamKind::MutSlice { elem, bound } => format!("slice_strat::<{}>({bound})", elem.rust()),
        _ => format!("<{} as Strat>::strat()", pt_ty(p)),
    }
}

fn tuple_pat(e: &Entry) -> String {
    let names: Vec<String> = e.params.iter().map(|p| p.name.clone()).collect();
    format!("({}{})", names.join(", "), if names.len() == 1 { "," } else { "" })
}

/// `{ let x: &[T] = ...; (req) }` with views of each param as the signature type.
/// `storage` is "pt" (Vec / arrays by value) or "buf" (SliceBuf / arrays by value).
fn requires_expr(e: &Entry, storage: &str) -> String {
    if e.requires.is_empty() {
        return "true".into();
    }
    let mut views = String::new();
    for p in &e.params {
        let n = &p.name;
        match &p.kind {
            ParamKind::Value { .. } => {}
            ParamKind::RefArray { .. } | ParamKind::MutArray { .. } => views += &format!("let {n} = &{n}; "),
            ParamKind::Slice { elem, .. } | ParamKind::MutSlice { elem, .. } => {
                if storage == "pt" {
                    views += &format!("let {n}: &[{}] = &{n}[..]; ", elem.rust());
                } else {
                    views += &format!("let {n}: &[{}] = {n}.as_slice(); ", elem.rust());
                }
            }
        }
    }
    let req = e.requires.iter().map(|r| format!("({r})")).collect::<Vec<_>>().join(" && ");
    format!("{{ {views}{req} }}")
}

/// Expression calling `module::f` and returning `(ret, mut params...)` (or just `ret`).
/// `storage` as above; `byref` means params are references (bench iteration).
fn call(e: &Entry, module: &str, storage: &str, byref: bool) -> String {
    let mut pre = String::new();
    let mut args = vec![];
    let mut outs = vec![];
    let d = if byref { "*" } else { "" };
    for p in &e.params {
        let n = &p.name;
        match &p.kind {
            ParamKind::Value { .. } => args.push(format!("{d}{n}")),
            ParamKind::RefArray { .. } => args.push(if byref { n.clone() } else { format!("&{n}") }),
            ParamKind::Slice { .. } => args.push(if storage == "pt" { format!("&{n}[..]") } else { format!("{n}.as_slice()") }),
            ParamKind::MutSlice { .. } => {
                if storage == "pt" {
                    pre += &format!("let mut m_{n} = {n}.clone(); ");
                    args.push(format!("&mut m_{n}[..]"));
                    outs.push(format!("m_{n}"));
                } else {
                    pre += &format!("let mut m_{n} = {d}{n}; ");
                    args.push(format!("m_{n}.as_mut_slice()"));
                    outs.push(format!("m_{n}.as_slice().to_vec()"));
                }
            }
            ParamKind::MutArray { .. } => {
                pre += &format!("let mut m_{n} = {d}{n}; ");
                args.push(format!("&mut m_{n}"));
                outs.push(format!("m_{n}"));
            }
        }
    }
    let c = format!("vlab_core::{module}::{}({})", e.name, args.join(", "));
    if byref {
        // Bench: keep mutated buffers observable without allocating in the timed loop.
        let keep: String = e.params.iter().filter(|p| p.kind.is_mut()).map(|p| format!("black_box(&m_{}); ", p.name)).collect();
        return format!("{{ {pre}let r = {c}; {keep}r }}");
    }
    if outs.is_empty() {
        format!("{{ {pre}{c} }}")
    } else if e.ret_src == "()" {
        // Unit return: compare (and show) only the mutated buffers.
        let o = if outs.len() == 1 { outs[0].clone() } else { format!("({})", outs.join(", ")) };
        format!("{{ {pre}{c}; {o} }}")
    } else {
        format!("{{ {pre}let r = {c}; (r, {}) }}", outs.join(", "))
    }
}

fn input_fmt(e: &Entry, storage: &str) -> String {
    let mut fmts = vec![];
    let mut args = vec![];
    for p in &e.params {
        fmts.push(format!("{} = {{:?}}", p.name));
        args.push(if p.kind.is_slice() && storage == "buf" { format!("{}.as_slice()", p.name) } else { p.name.clone() });
    }
    if args.is_empty() {
        "String::from(\"()\")".into()
    } else {
        format!("format!(\"{}\", {})", fmts.join(", "), args.join(", "))
    }
}

fn out_label(e: &Entry) -> String {
    let muts: Vec<&str> = e.params.iter().filter(|p| p.kind.is_mut()).map(|p| p.name.as_str()).collect();
    if muts.is_empty() {
        "return value".into()
    } else if e.ret_src == "()" {
        format!("{} after call", muts.join(", "))
    } else {
        format!("(return value, {} after call)", muts.join(", "))
    }
}

pub fn proptest_bin(entries: &[Entry]) -> String {
    let mut s = String::from(
        "//! Generated by vlab gen: differential property tests, reference vs candidate.\n\
         use vlab_runner::*;\nuse vlab_runner::proptest::prelude::*;\nuse vlab_runner::proptest::test_runner::TestError;\nuse std::time::Instant;\n\n",
    );
    for e in entries {
        let pat = tuple_pat(e);
        let strat = if e.params.is_empty() {
            "Just(())".to_string()
        } else {
            let ss: Vec<String> = e.params.iter().map(pt_strat).collect();
            format!("({}{})", ss.join(", "), if ss.len() == 1 { "," } else { "" })
        };
        let pat_in = if e.params.is_empty() { "_unit".to_string() } else { pat.clone() };
        s += &format!(
            r#"fn pt_{f}(cases: u32) -> String {{
    let t0 = Instant::now();
    let strat = {strat};
    let mut runner = runner(cases);
    let result = runner.run(&strat, |{pat_in}| {{
        if !({req}) {{ return Err(TestCaseError::reject("requires")); }}
        let r = catch(|| {cr});
        let c = catch(|| {cc});
        if r != c {{ return Err(TestCaseError::fail(cex_reason(&show(&r), &show(&c)))); }}
        Ok(())
    }});
    let ms = t0.elapsed().as_millis();
    match result {{
        Ok(()) => format!("{{{{\"fn\":{fq},\"ok\":true,\"cases\":{{}},\"ms\":{{}}}}}}", cases, ms),
        Err(TestError::Fail(reason, {pat_in})) => {{
            let msg = reason.message().to_string();
            let mut it = msg.splitn(2, SEP);
            let expected = it.next().unwrap_or("").to_string();
            let got = it.next().unwrap_or("").to_string();
            let failed = if got.starts_with("panic") {{ "candidate panicked".to_string() }} else if expected.starts_with("panic") {{ "reference panicked".to_string() }} else {{ {label}.to_string() }};
            let input = {input};
            format!("{{{{\"fn\":{fq},\"ok\":false,\"cases\":{{}},\"ms\":{{}},\"counterexample\":{{{{\"input\":{{}},\"expected\":{{}},\"got\":{{}},\"failedProperty\":{{}}}}}}}}}}",
                cases, ms, json_str(&input), json_str(&expected), json_str(&got), json_str(&failed))
        }}
        Err(TestError::Abort(m)) => format!("{{{{\"fn\":{fq},\"ok\":false,\"cases\":{{}},\"ms\":{{}},\"abort\":{{}}}}}}", cases, ms, json_str(&m.message().to_string())),
    }}
}}

"#,
            f = e.name,
            fq = format!("\\\"{}\\\"", e.name),
            req = requires_expr(e, "pt"),
            cr = call(e, "reference", "pt", false),
            cc = call(e, "candidate", "pt", false),
            label = format!("{:?}", out_label(e)),
            input = input_fmt(e, "pt"),
        );
    }
    s += "fn main() {\n    quiet_panics();\n    let args: Vec<String> = std::env::args().collect();\n    \
          let cases: u32 = args.get(1).and_then(|s| s.parse().ok()).unwrap_or(10_000);\n    \
          let only = args.get(2).cloned();\n";
    for e in entries {
        s += &format!("    if only.as_deref().map_or(true, |o| o == \"{0}\") {{ println!(\"{{}}\", pt_{0}(cases)); }}\n", e.name);
    }
    s += "}\n";
    s
}

pub fn bench_bin(entries: &[Entry]) -> String {
    let mut s = String::from(
        "//! Generated by vlab gen: interleaved benchmark of reference, best and candidate.\n\
         use vlab_runner::*;\nuse std::hint::black_box;\n\n",
    );
    for e in entries {
        let names: Vec<String> = e.params.iter().map(|p| p.name.clone()).collect();
        let tys: Vec<String> = e.params.iter().map(buf_ty).collect();
        let tuple_ty = format!("({}{})", tys.join(", "), if tys.len() == 1 { "," } else { "" });
        let pat = tuple_pat(e);
        let gens: String = e.params.iter().map(|p| format!("let {}: {} = Gen::gen(&mut rng); ", p.name, buf_ty(p))).collect();
        let mut extras = String::new();
        for b in &e.benches {
            let conv: Vec<String> = e.params.iter().map(|p| match &p.kind {
                ParamKind::Slice { elem, bound } | ParamKind::MutSlice { elem, bound } => {
                    format!("SliceBuf::<{}, {bound}>::from_slice(AsRef::<[{}]>::as_ref(&{}))", elem.rust(), elem.rust(), p.name)
                }
                _ => p.name.clone(),
            }).collect();
            let destruct = if names.len() == 1 { format!("let ({},) = ({},);", names[0], b.expr) } else { format!("let {pat} = {};", b.expr) };
            extras += &format!(
                "    {{ {destruct} inputs.push(({}{})); extra.push({:?}); }}\n",
                conv.join(", "),
                if conv.len() == 1 { "," } else { "" },
                b.name
            );
        }
        let body = |m: &str| format!("for {pat} in inp.iter() {{ black_box({}); }}", call(e, m, "buf", true));
        let blackbox_args = |m: &str| body(m);
        s += &format!(
            r#"fn bench_{f}(n: usize, seed: u64, rounds: usize) -> String {{
    let mut rng = Rng::new(seed);
    let mut inputs: Vec<{tuple_ty}> = Vec::with_capacity(n + 8);
    let mut tries = 0usize;
    while inputs.len() < n && tries < n * 1000 {{
        tries += 1;
        {gens}
        if !({req}) {{ continue; }}
        inputs.push({pat});
    }}
    let generated = inputs.len();
    let mut extra: Vec<&str> = Vec::new();
{extras}    if inputs.is_empty() {{
        return format!("{{{{\"fn\":{fq},\"ok\":false,\"error\":\"no input satisfies @requires\"}}}}");
    }}
    let calls = inputs.len();
    let inp = black_box(&inputs);
    let mut f_ref = || {{ {br} }};
    let mut f_best = || {{ {bb} }};
    let mut f_cand = || {{ {bc} }};
    let st = measure(&mut [&mut f_ref, &mut f_best, &mut f_cand], calls, rounds);
    format!("{{{{\"fn\":{fq},\"ok\":true,\"inputs\":{{}},\"extras\":{{}},\"refNs\":{{:.3}},\"bestNs\":{{:.3}},\"candNs\":{{:.3}},\"refCi\":{{:.2}},\"bestCi\":{{:.2}},\"candCi\":{{:.2}}}}}}",
        generated, extra.len(), st[0].median_ns, st[1].median_ns, st[2].median_ns, st[0].ci_pct, st[1].ci_pct, st[2].ci_pct)
}}

"#,
            f = e.name,
            fq = format!("\\\"{}\\\"", e.name),
            req = requires_expr(e, "buf"),
            br = blackbox_args("reference"),
            bb = blackbox_args("best"),
            bc = blackbox_args("candidate"),
        );
    }
    s += "fn main() {\n    let args: Vec<String> = std::env::args().collect();\n    \
          let n: usize = args.get(1).and_then(|s| s.parse().ok()).unwrap_or(1024);\n    \
          let rounds: usize = args.get(2).and_then(|s| s.parse().ok()).unwrap_or(60);\n    \
          let only = args.get(3).cloned();\n";
    for e in entries {
        s += &format!("    if only.as_deref().map_or(true, |o| o == \"{0}\") {{ println!(\"{{}}\", bench_{0}(n, 0x5EED, rounds)); }}\n", e.name);
    }
    s += "}\n";
    s
}

pub fn replay_bin(entries: &[Entry]) -> String {
    let mut s = String::from(
        "//! Generated by vlab gen: replay a Kani concrete-playback input through both versions.\n\
         //! Usage: vlab_replay <fn> <hex-bytes-per-any-call>...\nuse vlab_runner::*;\n\n",
    );
    for e in entries {
        let feeds: String = e.params.iter().map(|p| format!("    let {}: {} = Feed::feed(&mut fd);\n", p.name, buf_ty(p))).collect();
        s += &format!(
            r#"fn replay_{f}(vals: Vec<Vec<u8>>) -> String {{
    let mut fd = Feeder::new(vals);
{feeds}    let input = {input};
    let r = catch(|| {cr});
    let c = catch(|| {cc});
    let failed = if c.is_err() {{ "candidate panicked".to_string() }} else if r.is_err() {{ "reference panicked".to_string() }} else {{ {label}.to_string() }};
    format!("{{{{\"input\":{{}},\"expected\":{{}},\"got\":{{}},\"differs\":{{}},\"failedProperty\":{{}}}}}}",
        json_str(&input), json_str(&show(&r)), json_str(&show(&c)), r != c, json_str(&failed))
}}

"#,
            f = e.name,
            input = input_fmt(e, "buf"),
            cr = call(e, "reference", "buf", false),
            cc = call(e, "candidate", "buf", false),
            label = format!("{:?}", out_label(e)),
        );
    }
    s += "fn main() {\n    quiet_panics();\n    let args: Vec<String> = std::env::args().collect();\n    \
          let f = args.get(1).cloned().unwrap_or_default();\n    \
          let vals: Vec<Vec<u8>> = args.iter().skip(2).map(|h| (0..h.len() / 2).map(|i| u8::from_str_radix(&h[2 * i..2 * i + 2], 16).unwrap_or(0)).collect()).collect();\n    \
          match f.as_str() {\n";
    for e in entries {
        s += &format!("        \"{0}\" => println!(\"{{}}\", replay_{0}(vals)),\n", e.name);
    }
    s += "        _ => { eprintln!(\"unknown fn\"); std::process::exit(2); }\n    }\n}\n";
    s
}
