"""vopt: optimize Rust code with an LLM and prove each change equivalent with Verus.

The core never prints: everything it does is reported as events (see `vopt.events`)
through a callback. The CLI renders them; saved runs (runs/<id>.jsonl) replay in the web UI.
"""
__version__ = "0.1.0"
