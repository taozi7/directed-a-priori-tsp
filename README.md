# The adaptivity gap of directed a priori TSP

For independent vertex activations, the worst-case adaptivity gap of directed a priori TSP is
$\Theta((n/\log n)^{1/3})$. The lower bound already holds for equal activation probabilities. The upper bound allows different probabilities at every vertex.

The Lean 4 proof of `Gap.adaptivity_gap` is in [Gap/Extraction.lean](Gap/Extraction.lean). The [Chinese verification report / 中文验证报告](verification-report.md) describes the model and its correspondence with the manuscript.

## What to check

Let $L(n)=\lfloor\log_2 n\rfloor$, and let $G_{\rm eq}(n)$ and $G(n)$ be the suprema of the a priori to expected adaptive cost ratio for equal and arbitrary probabilities, respectively. The model excludes zero denominators when taking ratios. For every sufficiently large $n$, the statement is

$$
c n\le L(n)G_{\rm eq}(n)^3\le L(n)G(n)^3\le C n
$$

for fixed positive real constants. `Gap.finite_bounds` gives explicit constants for $n\ge 2^{819200}$. The separate supplement [AllSizes.lean](AllSizes.lean) proves the same inequalities with the same constants for **every** $n\ge 2$ in `Review.all_sizes`. The Lean statements use cubes and the integer binary logarithm. Section 1 of the report explains the conversion to big-Theta notation with a natural logarithm.

| Start here | What it contains |
|---|---|
| [Route](Gap/Route.lean) and [Model](Gap/Model.lean) | Directed triangle inequality, cyclic costs, Bernoulli expectation, fixed and adaptive optima |
| [Supremum](Gap/Supremum.lean) and [Relabel](Gap/Relabel.lean) | The actual least upper bounds and equality of the ratio sets under finite relabeling |
| [Grid](Gap/Grid.lean) and [Lower](Gap/Lower.lean) | Equal-probability construction and all-order lower bound |
| [Reduction](Gap/Reduction.lean) | Uniform upper bound from the local batch statement |
| [Good](Gap/Good.lean), [Encoding](Gap/Encoding.lean), [LocalCase](Gap/LocalCase.lean) | Common good event, coding of sample-dependent networks, stable-cell alternative |
| [ServeRegion](Gap/ServeRegion.lean) and [Combine](Gap/Combine.lean) | Restoration, exclusive customer ownership, chronological assembly |
| [Extraction](Gap/Extraction.lean) | Proof of the batch statement, unconditional upper bound, and the main theorems |

## Reproduce

Use Git, Bash and a standard Lean installation with Elan. The project pins Lean 4.19.0 and mathlib revision `c44e0c8ee63ca166450922a373c7409c5d26b00b`. From the directory containing this file, run

```sh
bash verify.sh
```

The initial build needs network access to obtain the pinned toolchain and dependencies unless they are already installed. To use mathlib's optional binary cache, run `lake exe cache get` before the script. Without this cache the imported dependencies can be compiled from source. No update of the dependency versions is required.

The script runs the following commands in order. You can also run them separately.

```sh
lake build Gap
lake env lean Audit.lean
lake env lean --run Replay.lean
lake env lean verification/CheckReferences.lean
lake env lean AllSizes.lean
```

1. Lake elaborates the proof files and builds the umbrella module.
2. The audit prints the theorem types and their axiom dependencies. It verifies coverage of the Lean sources and rejects any axiom dependency outside `propext`, `Classical.choice` and `Quot.sound`. This checks the transitive dependencies of project declarations, including private declarations, with internal unsafe compiler artifacts excluded from the roots.
3. Replay imports the external libraries, checks that no project module is already present in the starting environment, then invokes Lean's kernel replay on the project's safe declarations. Compiler implementations that are unsafe or partial are counted separately. This uses the same Lean kernel, and does not independently rebuild all of mathlib.
4. [CheckReferences.lean](verification/CheckReferences.lean) resolves 183 declaration names used in the manuscript.
5. Lean checks the supplement and prints the type and axiom dependencies of `Review.all_sizes`. This separate check is outside the 70 modules counted by the audit and replay.

### Recorded checks

The [original build log](verification.log) and [Windows reproduction log](verification/windows-replay.log) both report 3,272 audited declarations and 3,246 declarations replayed by the kernel. The Windows run also checked the references and the supplement. The 79 checksums mentioned in that log refer to the original source archive.

Run `sha256sum -c SHA256SUMS` from the repository root to verify this checkout, including the supplement and the verification files.

## Inspect the theorem

To inspect the definitions interactively, create a file next to `Gap.lean` and run it with `lake env lean` or open it in a Lean editor.

```lean
import Gap
#print Gap.Model.P
#print Gap.Model.B
#print Gap.Supremum.ratios
#print Gap.Supremum.equalRatios
#check Gap.adaptivity_gap
#check Gap.finite_bounds
#check Gap.upper_all
#print axioms Gap.adaptivity_gap
```
