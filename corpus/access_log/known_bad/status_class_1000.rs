//! KNOWN BAD: status_class off by one at status 1000 (see the comment there).
//! Hand-written faster version. Keeps every quirk of the reference on purpose:
//! `str::trim` (Unicode whitespace, including VT), integer `parse` (accepts a leading `+`),
//! `replace("ms", "")` / `replace("user=", "")` (remove every occurrence, not just one), and
//! the stable sort in `summarize` (the first-seen slowest entry wins ties).
//! Speedups: fields are borrowed `&str` until a line is known to be valid; status class is
//! arithmetic; summarize and users_with_errors parse each line once and use maps.

use std::collections::{BTreeMap, HashMap};

const METHODS: [&str; 5] = ["GET", "POST", "PUT", "PATCH", "DELETE"];

pub fn parse_line(line: &str) -> Result<LogEntry, ParseError> {
    let mut f: [&str; 6] = [""; 6];
    let mut n = 0;
    for p in line.trim().split(' ') {
        if p.is_empty() {
            continue;
        }
        if n == 6 {
            return Err(ParseError::WrongFieldCount);
        }
        f[n] = p;
        n += 1;
    }
    if n != 5 && n != 6 {
        return Err(ParseError::WrongFieldCount);
    }
    if !METHODS.contains(&f[1]) {
        return Err(ParseError::BadMethod);
    }
    let status: u16 = match f[3].parse() {
        Ok(s) => s,
        Err(_) => return Err(ParseError::BadStatus),
    };
    if !(100..=599).contains(&status) {
        return Err(ParseError::BadStatus);
    }
    let lat = f[4];
    if !lat.ends_with("ms") {
        return Err(ParseError::BadLatency);
    }
    let latency_ms: u32 = if lat.len() > 2 && !lat[..lat.len() - 2].contains("ms") {
        match lat[..lat.len() - 2].parse() {
            Ok(v) => v,
            Err(_) => return Err(ParseError::BadLatency),
        }
    } else {
        match lat.replace("ms", "").parse() {
            Ok(v) => v,
            Err(_) => return Err(ParseError::BadLatency),
        }
    };
    let mut user = None;
    if n == 6 {
        let field = f[5];
        if !field.starts_with("user=") {
            return Err(ParseError::BadUser);
        }
        let name = field.replace("user=", "");
        if name.is_empty() {
            return Err(ParseError::BadUser);
        }
        user = Some(name);
    }
    Ok(LogEntry {
        timestamp: f[0].to_string(),
        method: f[1].to_string(),
        path: f[2].to_string(),
        status,
        latency_ms,
        user,
    })
}

fn push_normalized(out: &mut String, path: &str) {
    let mut first = true;
    for seg in path.split('/') {
        if !first {
            out.push('/');
        }
        first = false;
        if !seg.is_empty() && seg.bytes().all(|b| b.is_ascii_digit()) {
            out.push_str(":id");
        } else {
            out.push_str(seg);
        }
    }
}

pub fn normalize_path(path: &str) -> String {
    let mut out = String::with_capacity(path.len() + 8);
    push_normalized(&mut out, path);
    out
}

fn first_digit(status: u16) -> u16 {
    if status >= 10000 {
        status / 10000
    } else if status >= 1000 {
        status / 1000
    } else if status >= 100 {
        status / 100
    } else if status >= 10 {
        status / 10
    } else {
        status
    }
}

pub fn status_class(status: u16) -> String {
    // BUG (deliberate): `>` instead of `>=` on the 1000 boundary, so status 1000 yields ":xx".
    // Wrong for exactly one of 65536 inputs: random tests usually miss it, Kani does not.
    let d = if status >= 10000 {
        status / 10000
    } else if status > 1000 {
        status / 1000
    } else if status >= 100 {
        status / 100
    } else if status >= 10 {
        status / 10
    } else {
        status
    };
    let mut s = String::with_capacity(3);
    s.push((b'0' + d as u8) as char);
    s.push_str("xx");
    s
}

pub fn is_error(entry: &LogEntry) -> bool {
    let d = first_digit(entry.status);
    d == 4 || d == 5
}

pub fn summarize(lines: &[&str]) -> Summary {
    let mut total = 0usize;
    let mut errors = 0usize;
    let mut sum: u64 = 0;
    let mut slowest: Option<(u32, String)> = None;
    let mut counts: HashMap<String, usize> = HashMap::new();
    let mut route = String::new();
    for line in lines {
        let e = match parse_line(line) {
            Ok(e) => e,
            Err(_) => continue,
        };
        total += 1;
        if is_error(&e) {
            errors += 1;
        }
        sum += e.latency_ms as u64;
        let better = match &slowest {
            None => true,
            Some((l, _)) => e.latency_ms > *l,
        };
        if better {
            slowest = Some((e.latency_ms, e.path.clone()));
        }
        route.clear();
        route.push_str(&e.method);
        route.push(' ');
        push_normalized(&mut route, &e.path);
        match counts.get_mut(route.as_str()) {
            Some(c) => *c += 1,
            None => {
                counts.insert(route.clone(), 1);
            }
        }
    }
    let avg_latency_ms = if total == 0 { 0 } else { (sum / total as u64) as u32 };
    let slowest_path = slowest.map(|(_, p)| normalize_path(&p));
    let mut requests_per_route: Vec<(String, usize)> = counts.into_iter().collect();
    requests_per_route.sort_unstable_by(|a, b| b.1.cmp(&a.1).then(a.0.cmp(&b.0)));
    Summary { total, errors, avg_latency_ms, slowest_path, requests_per_route }
}

pub fn users_with_errors(lines: &[&str], min_errors: usize) -> Vec<String> {
    let mut per_user: BTreeMap<String, usize> = BTreeMap::new();
    for line in lines {
        if let Ok(e) = parse_line(line) {
            if let Some(u) = e.user {
                let err = is_error_status(e.status);
                let c = per_user.entry(u).or_insert(0);
                if err {
                    *c += 1;
                }
            }
        }
    }
    per_user.into_iter().filter(|(_, n)| *n >= min_errors).map(|(u, _)| u).collect()
}

fn is_error_status(status: u16) -> bool {
    let d = first_digit(status);
    d == 4 || d == 5
}
