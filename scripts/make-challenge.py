#!/usr/bin/env python3
"""Assemble the independent statement module from the seven pinned proof modules."""
from pathlib import Path
import argparse
import json
import re

ROOT = Path(__file__).resolve().parents[1]
MODULES = ROOT / "ChessPerfectPlay/StrategyTransfer"
parser = argparse.ArgumentParser()
parser.add_argument("--check", action="store_true")
args = parser.parse_args()


def source(module):
    return (MODULES / (module + ".lean")).read_text()


def definition(module, name):
    text = source(module)
    start = re.search(
        r"^(?:noncomputable )?(?:structure|inductive|def) " + re.escape(name) + r"\b",
        text, re.M,
    )
    assert start, (module, name)
    # All continuation lines are indented in these seven modules, except
    # empty lines within the definition.
    lines = text[start.start():].splitlines()
    end = next(i for i in range(1, len(lines)) if lines[i] and not lines[i][0].isspace())
    return "\n".join(lines[:end]).rstrip()


def theorem(module, name, description):
    match = re.search(
        r"^theorem " + re.escape(name) + r"\b[\s\S]*?(?= :=(?: by|\n))",
        source(module), re.M,
    )
    assert match, (module, name)
    return "/-- " + description + " -/\n" + match.group() + " := by\n  sorry"


targets = []


def claim(module, name, description, namespace=""):
    targets.append("StrategyTransfer." + namespace + name)
    return theorem(module, name, description)


pieces = [
    "module\n\npublic import Mathlib\n\n@[expose] public section",
    """/-!
# Local strategy-transfer certificates for games with draws

A legal arena is a turn-labelled directed state graph with disjoint terminal
winning labels. Unlabelled dead ends and infinite play are draws. A forced
win is the least reachability predicate. Nonloss means the other player
cannot force a win. The certificate can advance one coordinate at a time
and update its internal mode after the opponent responds; progress is
required only on coordinates whose threshold is victory.

A cap is a bound on a natural-valued descent rank over related states.
It measures delays in this certificate calculus. No bound on certificate
description length, computation time, or the cost of finding a certificate
is assumed. The model allows infinite state spaces and infinite branching.
-/""",
    "namespace StrategyTransfer\nuniverse u v w i j",
    "/-- Two-player directed arena with winning labels only at sinks. -/\n" +
    definition("Kernel", "Arena"),
    "variable {X : Type u} {Y : Type v} {M : Type w}",
    "/-- Inductive forced victory. An opposing turn must have a legal move. -/\n" +
    definition("Kernel", "Force"),
    "/-- No opposing forced victory. -/\n" + definition("Kernel", "Safe"),
    "/-- Victory when k is true, nonloss when k is false. -/\n" +
    definition("Kernel", "Goal"),
    "/-- A sink meets the indicated threshold. -/\n" + definition("Kernel", "TerminalGoal"),
    "/-- Existential choice for the beneficiary, universal coverage for the opponent. -/\n" +
    definition("Kernel", "Advance"),
    "/-- Local invariant with a preserving friendly move whenever one is required. -/\n" +
    definition("Kernel", "ControlledInvariant"),
    "section Safety\nvariable {G : Arena X} {c : Bool} {x : X}",
    claim("Kernel", "safe_iff_controlledInvariant",
          "Nonloss is equivalent to belonging to a controlled invariant."),
    "end Safety",
    "/-- One terminal discharge or one locally covered advance. Only a strict move costs rank. -/\n" +
    definition("Kernel", "TransferCertificate"),
    "section Soundness\nvariable {A : Arena X} {B : Arena Y} {a b : Bool}\n"
    "variable {R : M → X → Y → Prop} {rank : M → X → Y → Nat}",
    claim("Kernel", "goal_or_goal",
          "Soundness for all four pairs of victory and nonloss thresholds."),
    "end Soundness",
    "/-- Winning within d individual moves under every opposing response. -/\n" +
    definition("Time", "Within"),
    "/-- Capped certificate with the residual rank itself as mode. -/\n" +
    definition("Pace", "Capped"),
    "section TimeBounds\nvariable {A : Arena X} {B : Arena Y} {a b k l : Bool} {x : X} {y : Y}\n"
    "variable {t n : ℕ} {R : M → X → Y → Prop} {r : M → X → Y → ℕ} {m : M}",
    claim("Time", "TransferCertificate.time",
          "A bounded opposing win on the weak board gives the stated strict deadline."),
    claim("Pace", "TransferCertificate.strict_time",
          "A strict/strict certificate yields one of two wins within its current rank."),
    claim("Pace", "capped_iff",
          "Exact mixed-cap characterization, assuming every opposing win at y has a finite deadline."),
    claim("Pace", "strict_capped_iff",
          "Exact strict-cap characterization by the two actual winning deadlines."),
    "end TimeBounds",
    "section Composition\nvariable {Z : Type w} {M' : Type i} {N : Type j}",
    "/-- Remember both original modes and the hidden middle state. -/\n" +
    definition("Composition", "composeRelation").replace("R : M →", "R : M' →").replace("(M ×", "(M' ×"),
    "/-- Combined residual rank; the right component may refill up to n. -/\n" +
    definition("Composition", "composeRank").replace("r : M →", "r : M' →").replace("(M ×", "(M' ×"),
    "variable {A : Arena X} {B : Arena Y} {C : Arena Z} {a b c k l : Bool}\n"
    "variable {R : M' → X → Y → Prop} {S : N → Y → Z → Prop}\n"
    "variable {r : M' → X → Y → Nat} {q : N → Y → Z → Nat} {n : Nat}",
    claim("Composition", "TransferCertificate.comp",
          "Hide a common arena whose two demands are complementary, with the explicit combined rank."),
    "end Composition",
    "section CapComposition\nvariable {Z : Type w}\n"
    "variable {A : Arena X} {B : Arena Y} {C : Arena Z} {a b c k l : Bool} "
    "{x : X} {y : Y} {z : Z}\nvariable {m n : Nat}",
    claim("Sharp", "Capped.comp",
          "The composed cap is m times max(1,n) plus n."),
    "end CapComposition",
    "section ArbitraryMemory\nvariable {A : Arena X} {B : Arena Y} {a b k l : Bool} "
    "{x : X} {y : Y} {n : ℕ}",
    claim("Sharp", "TransferCertificate.capped",
          "Any certificate with a uniform bound normalizes to the capped residual-mode form."),
    "end ArbitraryMemory",
    claim("Publication", "sharp_countdown",
          "Deterministic alternating countdowns attain the universal bound for every pair of caps."),
    "section Opening\nvariable {A : Arena X} {B : Arena Y} {a b k l : Bool} {x s t : X} {y : Y}\n"
    "variable {R : M → X → Y → Prop} {r : M → X → Y → ℕ} {i : M}",
    claim("Steal", "TransferCertificate.transfers",
          "A certificate for the dual input threshold or the output threshold proves the implication."),
    "/-- Role-exchanging map preserving moves in both local directions and terminal outcomes. -/\n" +
    definition("Steal", "Exchange"),
    "variable {J : X → Y}",
    claim("Steal", "steal_cert",
          "A legal opening and role-swapped comparison imply the opener's chosen threshold."),
    claim("Steal", "strict_fork_time",
          "Two legal openings linked by a strict certificate give a bounded first-player win."),
    "end Opening",
    "/-- Local rule for aligned states, with a strictly descending unmatched target repair. -/\n" +
    definition("Repair", "Repair"),
    "namespace Repair",
    "/-- Aligned mode or a pending move on one board. -/\n" + definition("Repair", "Mode"),
    "/-- Relational invariant recording the pending move. -/\n" + definition("Repair", "expanded"),
    "/-- Residual used by the implemented two-step repair rule. -/\n" + definition("Repair", "rank"),
    "variable {A : Arena X} {B : Arena Y} {a b : Bool} {R : X → Y → Prop}\n"
    "variable {height : Y → ℕ} {x : X} {y : Y}",
    claim("Repair", "compile",
          "Compile the repair rule into a certificate for either threshold.",
          namespace="Repair."),
    claim("Repair", "lift",
          "The repair rule preserves the source beneficiary's victory or nonloss.",
          namespace="Repair."),
    claim("Repair", "cap", "An interruption-height bound yields cap 2*n+2.",
          namespace="Repair."),
    "end Repair\nend StrategyTransfer",
]

challenge = "\n\n".join(pieces) + "\n"
config = {
    "challenge_module": "Challenge",
    "solution_module": "Solution",
    "theorem_names": targets,
    "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
}
encoded = json.dumps(config, indent=2) + "\n"
if args.check:
    assert (ROOT / "Challenge.lean").read_text() == challenge
    assert (ROOT / "comparator.json").read_text() == encoded
else:
    (ROOT / "Challenge.lean").write_text(challenge)
    (ROOT / "comparator.json").write_text(encoded)
print(f"{len(targets)} exact targets; {len(challenge.splitlines())} lines; {len(challenge.encode())} bytes")
