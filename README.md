# Introenumerability in the enumeration degrees

**Main result.** There is an infinite introenumerable set $A$ such that no set in its enumeration degree is uniformly introenumerable.

[Read the proof](introenumerability-separation.pdf) · [Guided proof](introenumerability-guided-proof.pdf) · [Lean theorem](Research/Separation.lean)

## Reading guide

Start with [*An introenumerable degree with no uniformly introenumerable representative*](introenumerability-separation.pdf). This self-contained paper explains why each step of the construction is needed. Pages 6–7 prove the transfer lemma, which copies new points from an auxiliary condition while preserving earlier decisions. Pages 8–9 show how a single chain of conditions meets every requirement.

- The [guided proof](introenumerability-guided-proof.pdf) develops the argument step by step. Page 9 illustrates two visits to the same requirement with an intervening extension.
- Pages 1–4 of the [research paper](paper/separation.pdf) give a concise proof. The remaining pages cover finite decompositions, fixed points and the scope of the formalization.
- The [companion paper](paper/subsets.pdf) studies uniformly introreducible subsets in the same Turing degree. It uses a different witness and is independent of the separation.

## The argument

A fixed computable table on pairs defines an enumeration operator $\Theta$. For every infinite $X\subseteq A$, either $\Theta(X)=A$ or adjoining any one missing member $m\in A\setminus\Theta(X)$ gives $\Theta(X\cup\{m\})=A$. Thus one natural number suffices to account for the choice of recovery program.

To rule out every uniformly introenumerable representative, the construction meets a requirement for each pair of enumeration operators $W,J$. If $W(A)$ is infinite, some infinite $Y\subseteq W(A)$ satisfies $J(Y)\ne A$.

## Lean formalization

The formalization proves the degree separation, one-parameter recovery and the fixed-point results on page 8 of the research paper. It constructs the computable table and uses classical choice to obtain the chain of conditions. The finite-decomposition strengthening on pages 5–7 and the companion paper have written proofs only.

The main theorems in [Research/Separation.lean](Research/Separation.lean) belong to the namespace `EnumerationResearch`.

- `separation_with_one_parameter`
- `introenumerable_no_uniform_image`
- `introenumerable_degree_without_uniform_representative`

| Part of the proof | Lean source |
| --- | --- |
| Operators, reducibility and recovery | [EnumerationOperators](Research/EnumerationOperators.lean), [Introenumerability](Research/Introenumerability.lean) |
| Computably enumerable rules and composition | [EnumerationPresentation](Research/EnumerationPresentation.lean), [Composition](Research/Composition.lean) |
| Conditions and the computable table | [SeparationBase](Research/SeparationBase.lean), [SeparationTables](Research/SeparationTables.lean) |
| Transfer lemma on pages 6–7 of the [proof](introenumerability-separation.pdf) | [SeparationCopy](Research/SeparationCopy.lean), theorem `Separation.Shared.reset` |
| Requirements and scheduling | [SeparationRequirements](Research/SeparationRequirements.lean), [SeparationSchedule](Research/SeparationSchedule.lean) |
| Diagonalization and recovery at the limit | [SeparationDiagonal](Research/SeparationDiagonal.lean), [SeparationLimit](Research/SeparationLimit.lean) |
| Third iterate and almost disjoint family of proper fixed points | [SeparationClosure](Research/SeparationClosure.lean) |

### Check the proof

With Lean and Lake available through elan, run the following commands from the project root on a Unix-like system. The first two commands download the dependencies and their precompiled cache.

```sh
lake update
lake exe cache get
bash verify.sh
```

[verify.sh](verify.sh) checks all 17 modules in a temporary directory with warnings treated as errors. It then checks the aggregate imports and the [standalone proof](IntroenumerableDegree.lean) with `--trust=0`. The standalone check excludes the local build directory from the import path.

To reuse an existing Mathlib checkout, the script checks that it matches [lakefile.lean](lakefile.lean). Set `LEAN_BIN` and `LAKE_BIN` if the executables are outside the usual search path.

```sh
MATHLIB_DIR=/absolute/path/to/mathlib4 bash verify.sh
```

For a standalone check, run the following command from a matching Mathlib checkout. The file combines all local modules in import order and imports only `Mathlib.Computability.Halting`, `Mathlib.Data.Countable.Basic` and `Mathlib.Data.Set.Finite`.

```sh
lake env lean --trust=0 -DwarningAsError=true /path/to/IntroenumerableDegree.lean
```

The final `#check` displays the degree theorem. The final `#print axioms` reports only `propext`, `Classical.choice` and `Quot.sound`.

## Typesetting

The [guided proof source](guided-proof-source/) and the [two research papers](paper/) include their LaTeX sources and figures. Run pdfLaTeX twice on each source in its own directory to resolve cross-references. The Python scripts in those directories regenerate the figures with ReportLab.
