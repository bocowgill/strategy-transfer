# Local strategy-transfer certificates for games with draws

**Bo Cowgill**

Lean formalization prepared using Codex.

**Working paper in preparation.** See the [research note](research-note.md)
for the mathematical statements, proof ideas and examples.

## Main results

A two-player game may have cycles, infinitely many states and infinitely
many legal moves. A win requires reaching the player's winning terminal
against every opposing choice. Infinite play and unlabelled terminal
positions are draws.

A local certificate compares two such games. At each related pair of
states it selects one board to advance, choosing a legal move for its
designated player and covering every legal reply of the adversary.
An advance is allowed to change the certificate's internal mode. Progress
towards victory uses a natural-valued rank. A nonloss objective can advance
without decreasing that rank.

The formalization establishes the following.

- **Soundness for all four threshold pairs.** Each board may demand either
  victory or nonloss. At least one of the two single-board demands holds.
- **Exact deadline characterization.** A strict/strict cap of $n$ is
  equivalent to one board being winnable within $n$ moves. A mixed
  certificate of cap $n$ characterizes a deadline transformation
  $t\mapsto n(t+1)$ when the potential opposing victory on the weak
  board has a finite deadline.
- **Sharp composition.** Two certificates with caps $m,n$ and
  complementary demands on the common middle game compose with cap

  $$m\max(1,n)+n.$$

  This is the best universal bound in the stated calculus. Deterministic
  alternating countdowns attain it for every pair $m,n$, including zero.
- **First-player advantage with draws.** An opening and a role-exchanging
  comparison, or a pair of legal opening choices, can establish a first-player
  victory under the specified ranked certificate conditions.
- **Local repairs.** A relation allowing a hostile move to be answered by
  a descending-height repair compiles into certificates preserving victory
  and nonloss.

The cap bounds the certificate's residual progress rank. In particular, the
sharp result concerns this rank and forced-win deadlines, with unrestricted
certificate memory. The games and their legal-move relations do not have to
be given by an effective finite encoding. These theorems leave the value of
ordinary chess open.

## Formal statements

[Challenge.lean](Challenge.lean) defines the full arena semantics and states
sixteen theorems. [Solution.lean](Solution.lean) imports their checked proofs.
Names in the table use the prefix `StrategyTransfer.`.

| Declarations | Content |
| --- | --- |
| `safe_iff_controlledInvariant`, `goal_or_goal` | Single-game nonloss and two-game soundness |
| `TransferCertificate.transfers`, `steal_cert`, `strict_fork_time` | Threshold implications and opening advantage |
| `TransferCertificate.time`, `TransferCertificate.strict_time` | Explicit residual and uniform move deadlines |
| `capped_iff`, `strict_capped_iff`, `TransferCertificate.capped` | Exact cap characterization and arbitrary-memory normalization |
| `TransferCertificate.comp`, `Capped.comp`, `sharp_countdown` | Hiding composition and sharp universal bound |
| `Repair.compile`, `Repair.lift`, `Repair.cap` | Repair rule and rank bound |

## Verification

The project pins Lean 4.35.0 and the corresponding Mathlib revision
`56a005855ea17e0b0958f73ec801ae140b0a1679`.

```bash
lake exe cache get
lake --wfail build Solution
lake build Challenge
lake env lean -DwarningAsError=true scripts/Audit.lean
lake env lean -DwarningAsError=true scripts/Fixtures.lean
python3 -B scripts/check-fidelity.py
bash scripts/verify-comparator.sh
```

The Challenge deliberately omits proofs only for its sixteen theorem
declarations. The Solution and controls have complete proofs. Comparator
checks the precise statements and their defining dependencies.
The [verification report](verification/REPORT.md) and
[source provenance](source-provenance.json) bind the proof evidence.

The [controls](scripts/Fixtures.lean) include an alternating draw-only
cycle and an infinitely branching game with a forced win but no uniform
finite winning deadline. They make two essential hypotheses concrete.

## Related mathematics

Alternating refinement, progress measures, local game comparison and
composition by hiding have important antecedents. The exact asymmetric
rank composition bound and its attainment, together with the mixed-cap
characterization, are the focal claims for publication. The
[novelty audit](novelty-audit.md) compares the results with primary sources.

Licensed under [Apache-2.0](LICENSE).
