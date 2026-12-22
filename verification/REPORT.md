# Standalone local verification

**PASS for all sixteen declared mathematical targets.**

The standalone package includes eight proof modules: seven pinned W008
modules and one direct presentation corollary. The source is pinned to
Lean 4.35.0 and Mathlib commit
`56a005855ea17e0b0958f73ec801ae140b0a1679`. The final full project build
was run after moving the previous project build directory aside, using
the pinned dependency cache.

## Local gates

| Gate | Result | Evidence |
| --- | --- | --- |
| Toolchain and dependency pinning | PASS. All nine tracked dependency sources are clean and match the exact revisions. | [Environment](environment.txt) |
| `lake --wfail build Solution` | PASS, 9056 jobs, all eight proof modules and complete Solution. | [Clean build](clean-build.txt) |
| `lake build Challenge` | PASS with exactly 16 intentional theorem-placeholder warnings. 285 lines and 12,043 bytes. | [Build](challenge-final-build.txt) |
| Complete proof-body axiom audit | PASS, 211 constants including 122 theorem constants, only standard Lean axioms. | [Axioms](axioms.txt), [audit script](../scripts/Audit.lean) |
| Semantic controls | PASS. Draw-only cycle, forced win without uniform finite deadline, failure of mixed completeness without its hypothesis, and sharp cap of 9 for inputs 2 and 3. | [Fixture output](fixtures.txt), [controls](../scripts/Fixtures.lean) |
| Exact Challenge/Solution comparison | PASS for all sixteen targets and their dependent definitions. Lean, con-ron (2187 declarations) and NanoDa accepted. | [Comparator](comparator-final.txt), [config](../comparator.json) |
| Source fidelity | PASS, seven inherited modules match their permitted port and one presentation corollary is hash-bound. | [Fidelity](fidelity.txt), [provenance](../source-provenance.json) |
| Metadata and classification | PASS schema v0.4, five arXiv and six MSC2020 codes, sixteen target records with exact axiom dependencies. | [Metadata](metadata-schema.txt), [YAML](../formalization.yaml) |
| Original and standalone integrity | PASS for all 184 W008 manifest entries, original proof module hashes, standalone inventory and links. | [Integrity](integrity.txt), [proof hashes](verified-proof.sha256), [package hashes](final-package.sha256) |
| Statement and literature self-assessment | Completed at the precise claim scope, with prior work and priority limitations. | [Semantic audit](semantic-audit.md), [novelty audit](../novelty-audit.md) |

The complete proof-body audit uses `import all` on each of the eight
proof modules, enumerating the declarations and checking their transitive
axiom dependencies. Four targets have a smaller dependency set than the
standard triplet. In particular TransferCertificate.capped is axiom-free,
TransferCertificate.comp and Capped.comp use propext alone, and Repair.cap
uses propext and Quot.sound. Each target's exact axiom list is in the audit.

The local Comparator exported Challenge and Solution separately and
accepted the exact target definitions and proofs using the trusted-source
option `--inadvisably-no-sandbox`. At the time of that local preparation,
the official hosted preflight still awaited execution. Subsequent hosted
evidence is recorded in the review and publication section below.
Export hashes from the final local run:

| Export | SHA-256 |
| --- | --- |
| Challenge | `4cc7d1be50b49fc3d46c01a2fd5d5e4f3f494bc6f09d313cba5719b6c53d2fe3` |
| Solution | `8be816a66205ed645f9f21b59f41dbd152290fead7f3d5d30acc2a5e11375a06` |

Earlier diagnostics and their fixes are recorded in
[PREPARATION.md](PREPARATION.md). The final source files and allowed
port transformations check programs are included.

## Reproduction

From the standalone root, verify the file inventories and run the build,
control and axiom checks:

```bash
shasum -a 256 -c verification/verified-proof.sha256
shasum -a 256 -c verification/final-package.sha256
lake exe cache get
lake --wfail build Solution
lake build Challenge
lake env lean -DwarningAsError=true scripts/Audit.lean
lake env lean -DwarningAsError=true scripts/Fixtures.lean
python3 -B scripts/check-fidelity.py
bash scripts/verify-comparator.sh
```

The Comparator wrapper defaults to its sandboxed mode. The
`--local-exports` option reproduces the trusted macOS check above. The
metadata script accepts a local copy of the formalization v0.4 schema
and the two pinned Palomar classification vocabularies. For the original
W008 source comparison run
`python3 -B scripts/check-fidelity.py --original PATH_TO_W008_WORKTREE`.

## Review and publication boundary

The previous capture-game-classes submission contained the seven inherited
proof modules as supporting material. Its eleven compared statements
are disjoint from the sixteen here. The metadata explicitly declares this
related formalization and the original W008 provenance.

The metadata status is author-reviewed. Bo Cowgill confirmed review of
this standalone result and his responsibility as author and maintainer.
The statement and semantic scope, proof assembly and prior work were
audited locally. The literature check found important direct
precedents for alternating simulation, progress measures and hiding through
middle games. No exact matching semantic cap law and universal sharp
witness theorem were located for these definitions. Priority remains
undetermined.

Palomar's recently checked minimum is v4.35.0-rc2; the pinned stable
toolchain complies, though it is outside the guaranteed rendering window
beginning with v4.37.0. The 285-line, 12,043-byte Challenge fits the
preferred 300-line and 32 KiB review surface and the hard limits.
The initial local preparation preceded GitHub publication and Palomar
intake. The subsequent author-reviewed documentation revision at commit
`8960e27967d71fa02220ed91f2242eebdbee4a4d` passed its
[full hosted preflight](https://github.com/bocowgill/strategy-transfer/actions/runs/51086467684)
and [Palomar mechanical verification](https://github.com/PalomarRegistry/PalomarSubmission/actions/runs/51088180529)
for all sixteen targets. The present documentation clarifications preserve
the verified proof files. The [submission instructions](../SUBMIT.md)
identify the live policy and the exact-commit preflight required for each
subsequent intake.
