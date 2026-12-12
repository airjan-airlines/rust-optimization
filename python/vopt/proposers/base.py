from __future__ import annotations

import threading
from dataclasses import dataclass, field
from typing import Callable, Optional


@dataclass
class ProposeContext:
    attempt: int
    reference: str
    entries: list
    frozen_types: str
    best: dict  # {code, bench, attempt}
    history: list
    stop: threading.Event
    on_thinking: Callable[[str], None]
    prover: str = "verus"
    verus: Optional[dict] = None  # {vref, proved, testedOnly, specs}
    repair: Optional[dict] = None  # {code, detail, violations?, compile?, round, maxRounds}


@dataclass
class LiftContext:
    reference: str
    entries: list
    frozen_types: str
    round: int
    max_rounds: int
    stop: threading.Event
    on_thinking: Callable[[str], None]
    previous: Optional[dict] = None


class Proposer:
    name = "base"
    model = "none"
    can_repair = False
    can_lift = False
    usage: dict = {}

    def propose(self, ctx: ProposeContext) -> dict:
        raise NotImplementedError

    def lift(self, ctx: LiftContext) -> dict:
        raise NotImplementedError


class UnavailableProposer(Proposer):
    def __init__(self, name: str, model: str, err: Exception):
        self.name, self.model, self._err = name, model, err

    def propose(self, ctx: ProposeContext) -> dict:
        raise self._err
