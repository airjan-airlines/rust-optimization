from pathlib import Path

from vopt.crate.agent import _cc_env, cc_settings, cc_write_dirs


def test_cc_env_drops_secrets():
    env = _cc_env({"OPENAI_API_KEY": "x", "GROQ_API_KEY": "y", "GITHUB_TOKEN": "z", "AWS_SECRET_ACCESS_KEY": "w",
                   "ANTHROPIC_API_KEY": "v", "PATH": "/bin", "CARGO_TARGET_DIR": "/t", "VERUS_Z3_PATH": "/z"}, 600)
    assert not any(k in env for k in ("OPENAI_API_KEY", "GROQ_API_KEY", "GITHUB_TOKEN", "AWS_SECRET_ACCESS_KEY", "ANTHROPIC_API_KEY"))
    assert env["PATH"] == "/bin" and env["CARGO_TARGET_DIR"] == "/t" and env["VERUS_Z3_PATH"] == "/z"
    assert env["BASH_MAX_TIMEOUT_MS"] == "600000" and env["CARGO_NET_OFFLINE"] == "true"


def test_cc_settings_sandboxed_and_scoped(tmp_path):
    run = tmp_path / "run"
    (run / "repo").mkdir(parents=True)
    dirs = cc_write_dirs(run / "repo")
    assert dirs[0] == run.resolve()
    s = cc_settings(dirs, 900)
    sb = s["sandbox"]
    assert sb["enabled"] and not sb["allowUnsandboxedCommands"] and sb["network"]["allowedDomains"] == []
    perms = s["permissions"]
    assert perms["defaultMode"] == "dontAsk"
    assert "Edit" not in perms["allow"] and "Write" not in perms["allow"]  # only scoped Edit(...) rules
    assert all(a.startswith("Edit(//") for a in perms["allow"] if a.startswith("Edit"))
    assert {"WebFetch", "WebSearch"} <= set(perms["deny"])
    assert any(d.endswith("/.env)") for d in perms["deny"])


def test_load_dotenv_tolerates_denied_file(tmp_path, monkeypatch):
    from vopt.cli import load_dotenv
    p = tmp_path / ".env"
    p.write_text("VOPT_TEST_X=1\n")
    p.chmod(0)
    monkeypatch.delenv("VOPT_TEST_X", raising=False)
    load_dotenv(p)  # must not raise (sandboxed agents cannot read .env)
    load_dotenv(tmp_path / "missing.env")


def test_bound_agent_cannot_read_candidates():
    from vopt.crate.agent import cc_settings
    from vopt.crate.bounds import bound_deny_read
    deny = cc_settings([], 60, bound_deny_read())["permissions"]["deny"]
    for frag in ("/crate-runs/**/cand/**", "/crate-runs/**/*dump*", "/crate-runs/**/*.traj.json", "/runs/**", "/.git/**"):
        assert any(r.startswith("Read(//") and r.endswith(frag + ")") for r in deny), frag
