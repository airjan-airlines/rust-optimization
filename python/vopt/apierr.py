"""Classify model-API failures: fatal (no retry helps) vs transient (resend)."""
from __future__ import annotations

import re


def _status(e: BaseException):
    return getattr(e, "status_code", None) or getattr(e, "status", None)


def is_fatal_api_error(e: BaseException) -> bool:
    """Account-level failures (no credits, invalid or expired key, no access)."""
    s = _status(e)
    if s in (401, 403):
        return True
    if getattr(e, "code", None) == "insufficient_quota":
        return True
    return bool(re.search(r"no credits remaining|insufficient_quota|exceeded your current quota|incorrect api key|invalid api key|api key has expired", str(e), re.I))


def is_transient_api_error(e: BaseException) -> bool:
    """Failures of the connection or the service, not of the model's answer."""
    if is_fatal_api_error(e):
        return False
    s = _status(e)
    if s in (408, 409, 429) or (isinstance(s, int) and s >= 500):
        return True
    name = type(e).__name__
    if name in ("APIConnectionError", "APITimeoutError", "ConnectionError", "RemoteProtocolError", "ReadTimeout"):
        return True
    return bool(re.search(r"^terminated$|connection error|socket hang up|network|ECONNRESET|ETIMEDOUT|fetch failed|stream (ended|closed)", str(e), re.I))
