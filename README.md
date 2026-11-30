# Lattice-Probability

[![CI](https://github.com/nitromannitol/Lattice-Probability/actions/workflows/build.yml/badge.svg)](https://github.com/nitromannitol/Lattice-Probability/actions/workflows/build.yml)
[![Comparator audit](https://github.com/nitromannitol/Lattice-Probability/actions/workflows/comparator.yml/badge.svg)](https://github.com/nitromannitol/Lattice-Probability/actions/workflows/comparator.yml)

A Lean 4 library of lattice probability, built on [mathlib](https://github.com/leanprover-community/mathlib4).
It covers random walks on `ℤᵈ` and on graphs, electrical networks, the Gaussian free field, sandpiles,
ergodic theory, percolation, Brownian motion, plane topology, Liouville quantum gravity and mated-CRT maps.
It is the shared base of the Lean formalizations of Ahmed Bou-Rabee's papers: a result that several of them
need is proved here once, and each formalization imports it.

The library has 10007 modules and builds with Lean `v4.35.0-rc2`. It has no `sorry` and adds no axiom.
Two results of the literature are stated without proof, in [`LatticeProb/External/`](LatticeProb/External/):
the Schauder estimate (Gilbarg–Trudinger, Theorem 6.6, `GilbargTrudingerSchauderEstimate`) and boundary regularity
(Theorem 6.19, `GilbargTrudingerBoundaryRegularity`). No theorem of the library uses them
(see [What is assumed](#what-is-assumed)).

## What the library contains

Each top folder of `LatticeProb/` holds one topic. The module counts are those of the folder, without its umbrella module.

| Folder | What it holds | Modules |
| --- | --- | ---: |
| `Prob` | Brownian paths and exit times, couplings, the Skorokhod construction, the Bernstein, Freedman and Efron–Stein inequalities, the Kingman and Birkhoff-type ergodic theorems, the Hewitt–Savage zero-one law, the Berry–Esseen theorem, determinantal processes | 1767 |
| `LQG` | Liouville quantum gravity: the whole-plane Gaussian free field, Gaussian multiplicative chaos, quantum cones, mated-CRT maps, harmonic balls, the LQG metric, the quantum zipper | 5377 |
| `Walk` | simple random walk on `ℤᵈ`: Gaussian heat kernel bounds, Green functions, the planar potential kernel; the reflected walk in random cell environments and its invariance principle | 1102 |
| `Topology` | plane topology: the Schoenflies parametrization of Jordan domains, polygonal sets, unicoherence, Janiszewski's theorem, Cannon's planar topology, curve spaces and curve length | 556 |
| `Analysis` | analysis and partial differential equations: elliptic estimates (Gilbarg–Trudinger), Schauder estimates, Sobolev norms, polynomials | 530 |
| `Percolation` | Bernoulli and critical percolation: the Harris–FKG and BK inequalities, Russo's formula, Kesten's theorem, sharpness of the phase transition | 190 |
| `Graph` | graphs and the one-step average of the walk on them, the Nash inequality, the Carne–Varopoulos bound, spanning trees and the all-minors matrix-tree theorem, cycle popping, loop erasure | 99 |
| `Lattice` | the geometry of `ℤᵈ`: Euclidean radius and sums over lattice points, and the separation lemma for simple closed curves in `ℤ²` | 75 |
| `MeasureTheory` | measurable representatives and almost-everywhere lemmas | 73 |
| `Gauss` | the whole-plane Gaussian free field, circle averages, Cameron–Martin shifts | 64 |
| `Network` | electrical networks: energy, the Dirichlet principle, Rayleigh monotonicity, Thomson's bound, the Nash-Williams bound, the killed Green function, killed heat kernels, the discrete Gaussian free field | 60 |
| `Sandpile` | the classical integer sandpile under parallel toppling, the least action principle, wave decompositions, radius bounds | 28 |
| `LinearAlgebra` | determinants and minors | 26 |
| `Parking` | the particle-hole and particle-driven processes (parking) | 22 |
| `Combinatorics` | finite sets, orders and equivalence relations, and loop erasure | 10 |
| `Meta` | the axiom reports | 8 |
| `External` | the six Gilbarg–Trudinger statements; two are stated without proof | 2 |

Each folder has an umbrella module that imports all of its modules, such as `LatticeProb.Walk` for `LatticeProb/Walk/`.
The root module `LatticeProb` imports every umbrella except `LatticeProb.Meta`. The 17 umbrellas and `LatticeProb.V435`
make up the other 18 of the 10007 modules.

[`LatticeProb/Meta/AxiomsAudit.lean`](LatticeProb/Meta/AxiomsAudit.lean) names the principal theorems and prints their axioms.
The `alignment` section of [`formalization.yaml`](formalization.yaml) matches the theorems that formalize a cited
result with their sources. Each principal theorem cites its source in its docstring.

## Which formalizations use it

Twenty-six formalization repositories require the library, each at a pinned commit. The public ones are
[`Centrally-Excited-Random-Walk`](https://github.com/nitromannitol/Centrally-Excited-Random-Walk),
[`critical-long-range-conductance`](https://github.com/nitromannitol/critical-long-range-conductance),
[`Divisible-Sandpile-Percolation`](https://github.com/nitromannitol/Divisible-Sandpile-Percolation),
[`Divisible-Sandpile-RWRS`](https://github.com/nitromannitol/Divisible-Sandpile-RWRS),
[`Dynamic-Dimensional-Reduction`](https://github.com/nitromannitol/Dynamic-Dimensional-Reduction),
[`einstein-relation-lean`](https://github.com/nitromannitol/einstein-relation-lean),
[`Exploding-Sandpiles`](https://github.com/nitromannitol/Exploding-Sandpiles),
[`finite-avalanche`](https://github.com/nitromannitol/finite-avalanche),
[`Harmonic-Balls-LQG`](https://github.com/nitromannitol/Harmonic-Balls-LQG),
[`IDLA-Cylinder-GFF`](https://github.com/nitromannitol/IDLA-Cylinder-GFF),
[`IDLA-Mated-CRT`](https://github.com/nitromannitol/IDLA-Mated-CRT),
[`Manhattan-Transience`](https://github.com/nitromannitol/Manhattan-Transience),
[`ORRW-Lower-Bound`](https://github.com/nitromannitol/ORRW-Lower-Bound),
[`Parking-Sharpness`](https://github.com/nitromannitol/Parking-Sharpness),
[`Percolation-Cluster-Homogenization`](https://github.com/nitromannitol/Percolation-Cluster-Homogenization),
[`Percolation-Rigidity`](https://github.com/nitromannitol/Percolation-Rigidity),
[`Random-Abelian-Sandpile`](https://github.com/nitromannitol/Random-Abelian-Sandpile),
[`rotor-23`](https://github.com/nitromannitol/rotor-23) and
[`Unique-Continuation-Planar`](https://github.com/nitromannitol/Unique-Continuation-Planar).

## How to depend on it

Require the library at a fixed commit in your `lakefile.lean`, and use the same Mathlib pin
(`065356127b1dc0016f66b7283ce0ce2c4055aa55`):

```lean
require «lattice-probability» from git
  "https://github.com/nitromannitol/Lattice-Probability.git" @ "<commit>"
```

Import the modules you need; each can be imported alone, or import an umbrella such as `LatticeProb.LQG`.
The comparator modules of `LatticeProbAudit/` are not a default target, so a dependent repository does not build them.

When you move your pin to a newer commit, module paths may have changed. [`MIGRATION.md`](MIGRATION.md) lists every
renamed module as `old module -> new module`. The module moves it lists did not change declaration names or namespaces.
Its section "Declaration changes" lists the declarations whose names, arguments or statements changed. After the bump,
run this in your own checkout to rewrite your `import` lines from the module list:

```bash
python3 .lake/packages/lattice-probability/tools/move_modules.py dependent \
  .lake/packages/lattice-probability/MIGRATION.md
```

The library is built with Lean `v4.35.0-rc2`. The commits that the formalizations pin, on the earlier
Lean `v4.32.0` line or on the branch `idla/phase2`, are ancestors of `main`, with one exception.
Percolation-Cluster-Homogenization and Percolation-Rigidity pin the commit of the tag
`percolation-rigidity-2026-11-03`, which the tag keeps reachable.

## Cited results

The propositions listed below have proofs in the library. A formalization that cites one
can also carry it as a named hypothesis. The six Gilbarg–Trudinger propositions are in
[`LatticeProb/External/`](LatticeProb/External/).

| Proposition | Source | Proof |
| --- | --- | --- |
| `GaussianLogSobolev` | Gross, 1975; Bakry–Émery, 1985 | `LatticeProb.gaussianLogSobolev_holds` |
| `GaussianHerbstBound` | Herbst, 1975; Gross, 1975 | `LatticeProb.gaussianHerbstBound_all` |
| `PolygonalUnicoherence` | Newman, *Elements of the Topology of Plane Sets of Points*, Chapter VI | `LatticeProb.polygonalUnicoherence` |
| `PolygonalJaniszewski` | Newman, Chapter V, Theorem 9.3 | `LatticeProb.polygonalJaniszewski` |
| `FeyDenBoerRedigCubicalCluster` | Fey–den Boer–Redig, Theorem 4.1, [arXiv:math/0702450v2](https://arxiv.org/abs/math/0702450v2) | `LatticeProb.External.feyDenBoerRedigCubicalCluster_holds` |
| `FeyLevinePeresRadius` | Fey–Levine–Peres, Theorem 1.1, [arXiv:0901.3805v2](https://arxiv.org/abs/0901.3805v2) | `LatticeProb.External.feyLevinePeresRadius_holds` |
| `LevinePeresShellBound` | Levine–Peres, Theorem 4.1, [arXiv:0704.0688](https://arxiv.org/abs/0704.0688) | `LatticeProb.External.levinePeresShellBound_holds` |
| `FeyMeesterRedigLeastAction` | Fey–Meester–Redig, Theorem 2.8 | `LatticeProb.External.feyMeesterRedigLeastAction_holds` |
| `PotentialKernelAsymptotics` | Lawler–Limic, Theorems 4.3.1 and 4.4.4 | `LatticeProb.External.potentialKernelAsymptotics_holds` |
| `CarneVaropoulos` | Lyons–Peres, Theorem 13.4 | `LatticeProb.External.carneVaropoulos_holds` |
| `GreenNorms` | Bou-Rabee–Panagiotis, Section 3.1 | `LatticeProb.External.greenNorms_holds` |
| `BallGreenBounds` | the ball-killed Green estimates in dimension four | `LatticeProb.External.ballGreenBounds_holds` |
| `RellichKondrachovNegSobolev` | the Rellich–Kondrachov embedding in negative Sobolev order | `LatticeProb.Sobolev.rellichKondrachovNegSobolev_holds` |
| `WholePlaneLQGGraphDimension` | Ding–Gwynne, Theorem 1.4 and (1.8), [arXiv:1807.01072v3](https://arxiv.org/abs/1807.01072v3) | `LatticeProb.LQG.wholePlaneLQGGraphDimension_holds` |
| `GilbargTrudingerSupEstimate` | Gilbarg–Trudinger, Theorem 3.7 | `LatticeProb.External.gilbargTrudingerSupEstimate_holds` |
| `GilbargTrudingerHolderExtension` | Gilbarg–Trudinger, Lemma 6.37 | `LatticeProb.Elliptic.HolderExtension.gilbargTrudingerHolderExtension_holds` |
| `GilbargTrudingerWeakHomogeneousUniqueness` | Gilbarg–Trudinger, Corollary 8.2 | `LatticeProb.External.gilbargTrudingerWeakHomogeneousUniqueness_holds` |
| `GilbargTrudingerZeroBoundaryApproximation` | Gilbarg–Trudinger, Section 7.5 | `LatticeProb.External.gilbargTrudingerZeroBoundaryApproximation_holds` |

Some theorems state a proved proposition as a hypothesis. For example,
`LatticeProb.gaussian_lipschitz_concentration` takes `GaussianHerbstBound n`, and
`LatticeProb.gaussian_lipschitz_concentration_unconditional` does not.

## What is assumed

Two propositions are stated without proof. No theorem of the library uses them.
[`critical-long-range-conductance`](https://github.com/nitromannitol/critical-long-range-conductance) takes them as hypotheses.

- **Boundary regularity.** A classical solution of the Dirichlet problem for `a₀Δ − μ` with zero boundary values
  on a `C^{2,σ}` domain has a finite `C^{2,σ}` norm. Source: Gilbarg–Trudinger, Theorem 6.19.
  Lean: `LatticeProb.External.GilbargTrudingerBoundaryRegularity`.
- **Schauder estimate.** That `C^{2,σ}` norm is bounded by a constant times the sum of the sup norm of the solution
  and the Hölder norm of the datum, uniformly in the coefficients. Source: Gilbarg–Trudinger, Theorem 6.6.
  Lean: `LatticeProb.External.GilbargTrudingerSchauderEstimate`.

## Checking the proofs

- **No `sorry`.** The library has none. Each of the five comparator challenges under
  [`LatticeProbAudit/`](LatticeProbAudit/) contains one intentional `sorry` at the statement, which
  the matching solution proves.
- **Standard axioms only.** `python3 tools/check_axioms.py` runs `#print axioms` on every
  declaration of the library, generated and private ones included. It fails on `sorryAx` and on any
  axiom other than `propext`, `Classical.choice` and `Quot.sound`.
- **No warnings.** `python3 tools/check_warnings.py` builds every module of the library and requires
  that the build emits no error, no warning and no `sorry`.
- **Independent check of the statements.** Five principal theorems are restated in
  [`LatticeProbAudit/`](LatticeProbAudit/) using mathlib alone: Kingman's subadditive ergodic
  theorem, the discrete Gaussian free field, the binomial local central limit theorem, the
  one-dimensional Berry–Esseen theorem and the normal comparison inequality. None of them rests on
  a cited result. [leanprover/comparator](https://github.com/leanprover/comparator) checks each
  solution against its challenge with the Lean kernel and the independent nanoda kernel; see
  [`LatticeProbAudit/README.md`](LatticeProbAudit/README.md). The recorded runs in
  [`LatticeProbAudit/COMPARATOR_RUNS.md`](LatticeProbAudit/COMPARATOR_RUNS.md) cover three of the
  five pairs.
- **Continuous integration.** **CI** runs on every push to `main` and on every pull request to it, and can
  be started by hand. It builds the library and runs `python3 tools/verify.py`: the tests of the tools, the
  workflow and hygiene checks, the warning check and the axiom check. **Comparator audit** runs after each
  successful CI run on `main`, and can be started by hand. It runs the same checks and the five comparator
  pairs. The workflow **Cache seed**, started by hand, builds the library in steps to refill the CI cache.

No check can confirm that a docstring states its cited source faithfully; that needs a reader.

## Building

Install [elan](https://github.com/leanprover/elan). The toolchain is pinned in
[`lean-toolchain`](lean-toolchain) (`leanprover/lean4:v4.35.0-rc2`), and Lake fetches Mathlib at the
revision pinned in [`lake-manifest.json`](lake-manifest.json).

```bash
lake exe cache get   # the first time: fetch the Mathlib build cache
lake build           # the default target LatticeProbV435: the folders LQG, Network/MeshOnly, Prob/BrownianBalls, Walk/Reflected and Walk/ReflectedGMS, the module Gauss/GaussianLQG, and the modules they import
lake build LatticeProb                       # every module of the library
lake build LatticeProb.Meta.AxiomsAudit      # print the axioms of the principal theorems
lake build LatticeProbAudit                  # the comparator challenges and solutions
bash LatticeProbAudit/check_standalone.sh --vocabulary   # the definitions shared by a challenge and its solution agree
python3 tools/verify.py                      # all the checks, as the continuous integration runs them
```

`python3 tools/check_names.py FILE` checks that every `LatticeProb.*` name mentioned in a text file
exists. [`CONTRIBUTING.md`](CONTRIBUTING.md) has further notes on building and on contributing.

### Running the comparators

To run the comparator on one pair, build `LatticeProbAudit` and then, from the repository root,

```bash
COMPARATOR_LANDRUN=<landrun> COMPARATOR_LEAN4EXPORT=<lean4export> COMPARATOR_NANODA=<nanoda_bin> \
  lake env <comparator>/.lake/build/bin/comparator LatticeProbAudit/Kingman/comparator.json
```

The revisions of the comparator, `lean4export`, `landrun` and `nanoda` are pinned in
[`.github/workflows/comparator.yml`](.github/workflows/comparator.yml) and recorded in
[`LatticeProbAudit/COMPARATOR_RUNS.md`](LatticeProbAudit/COMPARATOR_RUNS.md).

## Repository layout

```text
LatticeProb.lean         the root module
LatticeProb/             the library, about 1.6 million lines of Lean in 10007 modules, in the 17 folders above
LatticeProbAudit/        the Mathlib-only comparator pairs
MIGRATION.md             the old and new path of every renamed module
formalization.yaml       the record of the tooling, the sources and the cited results
CONTRIBUTING.md          notes for contributors
tools/                   the checkers described under Checking the proofs and Building, and the
                         scripts that move modules (see MIGRATION.md)
.github/workflows/       CI, Comparator audit and Cache seed
NOTICE, licenses/        the third-party notices and retained licenses
```

## How this was built

The Lean code was written with AI assistance, using models from Anthropic (Claude) and DeepSeek,
under the direction of Ahmed Bou-Rabee. Every proof is checked by the Lean kernel. The models,
tooling, cost and review status are recorded in [`formalization.yaml`](formalization.yaml), following
the [mathlib-initiative](https://github.com/mathlib-initiative/formalization.yaml) standard.

## Authors, citation, acknowledgements

The Lean development is by **Ahmed Bou-Rabee**.  To cite it, use
[`CITATION.cff`](CITATION.cff).

This library is built on [Lean 4](https://lean-lang.org) and
[Mathlib](https://github.com/leanprover-community/mathlib4).  Three modules
of `LatticeProb/Prob/` are adapted from the percolation library of
[`anthropics/formal-math`](https://github.com/anthropics/formal-math), the
modules of `LatticeProb/Lattice/Planar/` from
[`rotor-23`](https://github.com/nitromannitol/rotor-23), sixteen continuum
modules from
[`Parking-Sharpness`](https://github.com/nitromannitol/Parking-Sharpness), and
`LatticeProb/Prob/MeasurableSelection/AnalyticUniversalMeasurable.lean` from
[`subdiffusive-process`](https://github.com/nitromannitol/subdiffusive-process);
[`NOTICE`](NOTICE) lists the files and the commits.

The modules of the folders `LatticeProb/LQG/Metric/`, `LatticeProb/LQG/MatedCRT/`, `LatticeProb/LQG/QuantumZipper/`,
`LatticeProb/LQG/Dimension/`, `LatticeProb/LQG/HigherDim/`, `LatticeProb/LQG/Supercritical/`,
`LatticeProb/Walk/ReflectedGMS/`, `LatticeProb/Walk/Reflected/`, `LatticeProb/Prob/BrownianBalls/`,
`LatticeProb/Network/MeshOnly/` and `LatticeProb/Gauss/GaussianLQG.lean` are copied from Leonardo Bonanno's
[`lean-formalizations`](https://github.com/leobon12/lean-formalizations), at commit `31e7483` and, for
the modules added later, at commit `fdb5cad` (same Lean sources). This code is copied source, not a
dependency. Every copied file names its source module and commit in its header and lists any edit
made for the port. [`NOTICE`](NOTICE) lists the modules of those folders that are original to this
library, and the modules of `LatticeProb/LQG/MatedCRT/Planar/Topology/Jordan/`, which are
that repository's port of R. Kirov's [`jordan_pick`](https://github.com/rkirov/jordan_pick).

The directories `LatticeProb/Percolation/Critical/`, `LatticeProb/Percolation/CriticalZ3/`,
`LatticeProb/Graph/SpanningForest/`, `LatticeProb/Topology/Cannon/`, `LatticeProb/Prob/Ising/`,
`LatticeProb/Analysis/BiholderTransport/` and `LatticeProb/Analysis/PDE/` are copied from the Lean
library of OpenAI's [`math`](https://github.com/openai/math) repository, at commit `4eaee875`, under
the Apache License 2.0 (text in [`licenses/OpenAI-math-Apache-2.0.txt`](licenses/OpenAI-math-Apache-2.0.txt)).
Declaration names, statements and proofs are unchanged. Every copied file names its source file and
commit in its header, and gives its module path in place of the source module `OAI.<path>`.

113 modules outside those folders, among them those on curve spaces and curve length, optional
stopping, finite Dirichlet problems, couplings, Gaussian concentration and comparison, and Brownian
motion, are adapted from Leonardo Bonanno's `lean-formalizations`; they are listed below.

<details>
<summary>The modules adapted from Leonardo Bonanno's <code>lean-formalizations</code></summary>

- `LatticeProb/Topology/StoppedKnotsAndSegments/CurveSpace.lean`
- `LatticeProb/Prob/BrownianExcursions/BoundedStopping.lean`
- `LatticeProb/Network/Dirichlet.lean`
- `LatticeProb/Network/FiniteCalculus.lean`
- `LatticeProb/Prob/SupportedLaw.lean`
- `LatticeProb/Prob/LevyProkhorovDistance/LevyProkhorovMaps.lean`
- `LatticeProb/Prob/WalkBrownianCoupling/DependentKernelMap.lean`
- `LatticeProb/Prob/TotalVariationAndPhaseConvergence/SubcouplingCompletion.lean`
- `LatticeProb/Prob/TotalVariationAndPhaseConvergence/MatchedCellCoupling.lean`
- `LatticeProb/Prob/TotalVariationAndPhaseConvergence/FinitePartitionCoupling.lean`
- `LatticeProb/Prob/TotalVariationAndPhaseConvergence/FinitePartitionCouplingKernel.lean`
- `LatticeProb/Prob/GaussianComparisonInequalities/CameronMartin.lean`
- `LatticeProb/Prob/GaussianComparisonInequalities/GaussProductRotation.lean`
- `LatticeProb/Prob/GaussianComparisonInequalities/GaussSteinIBP.lean`
- `LatticeProb/Prob/GaussianComparisonInequalities/GaussSmoothBdd.lean`
- `LatticeProb/Prob/GaussianComparisonInequalities/GaussSmoothMGF.lean`
- `LatticeProb/Prob/GaussianComparisonInequalities/GaussMollify.lean`
- `LatticeProb/Prob/BrownianExitEstimates/BrownianOpenExit.lean`
- `LatticeProb/Prob/BrownianExitEstimates/BrownianOpenExitStopping.lean`
- `LatticeProb/Prob/BrownianExitEstimates/BrownianOpenExitFinite.lean`
- `LatticeProb/Analysis/HarmonicFunctions/HarmonicBridge.lean`
- `LatticeProb/Prob/GaussianComparisonInequalities/GaussLipConcentration.lean`
- `LatticeProb/Prob/BrownianPathLaws/BrownianMomentsCore.lean`
- `LatticeProb/Analysis/HessianAndViscosityEstimates/HessianTaylorRemainder.lean`
- `LatticeProb/Prob/BrownianExcursions/DyadicExitApprox.lean`
- `LatticeProb/Prob/BrownianExitEstimates/BrownianPathSpace.lean`
- `LatticeProb/Prob/BrownianPathLaws/BrownianIncrementMoments.lean`
- `LatticeProb/Prob/BrownianPathLaws/BrownianWeakMarkovPath.lean`
- `LatticeProb/Prob/BrownianPathLaws/BrownianFiniteStopping.lean`
- `LatticeProb/Prob/BrownianPathLaws/BrownianHessianTaylor.lean`
- `LatticeProb/Prob/BrownianPathLaws/BrownianPredictableTaylor.lean`
- `LatticeProb/Prob/BrownianExitEstimates/BrownianStoppedSum.lean`
- `LatticeProb/Prob/BrownianExitEstimates/BrownianStoppedLimit.lean`
- `LatticeProb/Prob/BrownianExitEstimates/BrownianPathHarmonicExit.lean`
- `LatticeProb/Prob/QuantilesAndStieltjesMeasures/Quantile.lean`
- `LatticeProb/Prob/BernsteinMomentBounds/BinomialTail.lean`
- `LatticeProb/Prob/WeakConvergenceAndTightness/SkorokhodPartition.lean`
- `LatticeProb/Prob/WeakConvergenceAndTightness/SkorokhodMix.lean`
- `LatticeProb/Prob/HittingAndExitTimes/TrivialSigma.lean`
- `LatticeProb/Prob/QuantilesAndStieltjesMeasures/QuantileMap.lean`
- `LatticeProb/Prob/QuantilesAndStieltjesMeasures/QuantileLimit.lean`
- `LatticeProb/Prob/MarkovAndConditionalLaws/BinomialDomination.lean`
- `LatticeProb/Prob/WeakConvergenceAndTightness/SkorokhodSpace.lean`
- `LatticeProb/Prob/HittingAndExitTimes/TrivialSigmaJoin.lean`
- `LatticeProb/Prob/GaussianComparisonInequalities/GaussPittCore.lean`
- `LatticeProb/Prob/GaussianComparisonInequalities/GaussPittVector.lean`
- `LatticeProb/Prob/GaussianComparisonInequalities/GaussAssociationSets.lean`
- `LatticeProb/Prob/BrownianPathLaws/BrownianAbsMoments.lean`
- `LatticeProb/Prob/WeakConvergenceAndTightness/SkorokhodLaw.lean`
- `LatticeProb/Prob/BrownianPathLaws/BrownianGermZeroOne.lean`
- `LatticeProb/Prob/BrownianPathLaws/BrownianAbsMomentsFubini.lean`
- `LatticeProb/Prob/GaussianComparisonInequalities/GaussPittSmooth.lean`
- `LatticeProb/Topology/Length/CurveLength.lean`
- `LatticeProb/Prob/GaussianComparisonInequalities/GaussBorellFinite.lean`
- `LatticeProb/Prob/GaussianComparisonInequalities/GaussKahaneStein.lean`
- `LatticeProb/Prob/GaussianComparisonInequalities/GaussKahaneCore.lean`
- `LatticeProb/Topology/PolishContinuousMap.lean`
- `LatticeProb/Prob/BrownianPathLaws/BrownianTailZeroOne.lean`
- `LatticeProb/Prob/GaussianComparisonInequalities/GaussPittLipschitz.lean`
- `LatticeProb/Prob/GaussianComparisonInequalities/GaussBorellVector.lean`
- `LatticeProb/Prob/GaussianComparisonInequalities/GaussKahaneBound.lean`
- `LatticeProb/Topology/Length/LengthSpace.lean`
- `LatticeProb/Prob/WeakConvergenceAndTightness/Skorokhod.lean`
- `LatticeProb/Prob/GaussianComparisonInequalities/GaussKahaneInterp.lean`
- `LatticeProb/Prob/GaussianComparisonInequalities/GaussSupTailBorell.lean`
- `LatticeProb/Topology/Length/CurveNatural.lean`
- `LatticeProb/Topology/Length/Midpoint.lean`
- `LatticeProb/Topology/Length/Internal.lean`
- `LatticeProb/Prob/GaussianComparisonInequalities/GaussAssociationEvents.lean`
- `LatticeProb/Prob/GaussianComparisonInequalities/GaussBorellSeq.lean`
- `LatticeProb/Prob/GaussianComparisonInequalities/GaussKahaneVector.lean`
- `LatticeProb/Topology/Length/LengthGeodesic.lean`
- `LatticeProb/Topology/Length/Menger.lean`
- `LatticeProb/Prob/GaussianComparisonInequalities/GaussAssociationFun.lean`
- `LatticeProb/Prob/GaussianComparisonInequalities/GaussKahaneRpow.lean`
- `LatticeProb/Topology/Length/Geodesic.lean`
- `LatticeProb/Topology/Length/LengthLimit.lean`
- `LatticeProb/Prob/MarkovAndConditionalLaws/CondIndepEv.lean`
- `LatticeProb/Analysis/PowerAndExponentialBounds/ReciprocalPowerDecay.lean`
- `LatticeProb/Analysis/MatrixHeat.lean`
- `LatticeProb/Network/Conductance.lean`
- `LatticeProb/Analysis/Polynomial/Degree.lean`
- `LatticeProb/Prob/MomentInequalities/EfronSteinSigma.lean`
- `LatticeProb/Network/HeatGenerator.lean`
- `LatticeProb/Network/DirichletForm.lean`
- `LatticeProb/Analysis/Polynomial/Laplacian.lean`
- `LatticeProb/Prob/GaussianComparisonInequalities/GaussKahane2Const.lean`
- `LatticeProb/Network/HeatUniformization.lean`
- `LatticeProb/Network/KilledHeat.lean`
- `LatticeProb/Network/DirichletSpace.lean`
- `LatticeProb/Network/WeightedGradient.lean`
- `LatticeProb/Network/AnchoredEnergy.lean`
- `LatticeProb/Analysis/Polynomial/BallVanishing.lean`
- `LatticeProb/Analysis/Polynomial/Analytic.lean`
- `LatticeProb/Prob/MarkovAndConditionalLaws/CondIndepDetermined.lean`
- `LatticeProb/Network/ConductanceHarmonic.lean`
- `LatticeProb/Network/EnergyENN.lean`
- `LatticeProb/Network/HeatPositivity.lean`
- `LatticeProb/Network/DirichletSpaceComplete.lean`
- `LatticeProb/Network/AnchoredTraceMinimizer.lean`
- `LatticeProb/Topology/Length/SetDist.lean`
- `LatticeProb/Prob/GaussianComparisonInequalities/GaussSupTailField.lean`
- `LatticeProb/Network/ConductanceBridge.lean`
- `LatticeProb/Analysis/Polynomial/BoundaryApproximation.lean`
- `LatticeProb/Analysis/Polynomial/Dirichlet.lean`
- `LatticeProb/Prob/MarkovAndConditionalLaws/AEDetermined.lean`
- `LatticeProb/Prob/MarkovAndConditionalLaws/CondIndepEvJoin.lean`
- `LatticeProb/Network/HeatKernel.lean`
- `LatticeProb/Network/AnchoredMinimizer.lean`
- `LatticeProb/Topology/Length/InternalOps.lean`
- `LatticeProb/Prob/MomentInequalities/EfronSteinSigmaResample.lean`
- `LatticeProb/Prob/MarkovAndConditionalLaws/CondCopies.lean`
- `LatticeProb/Topology/Length/InternalLimit.lean`

</details>

[`NOTICE`](NOTICE) also records the modules adapted from Ahmed Bou-Rabee's
[`finite-avalanche`](https://github.com/nitromannitol/finite-avalanche), from Álvaro Begué's
[`schoenflies-lean`](https://github.com/alonamaloh/schoenflies-lean) and from Scott Armstrong's
finite-avalanches formalization, with their sources. One module adapts a proof of Mathlib, whose
copyright attribution it keeps.

The comparator audit in
[`LatticeProbAudit/`](LatticeProbAudit/) is set up for
[`leanprover/comparator`](https://github.com/leanprover/comparator).

## License

The Lean code in this repository is licensed under the **Apache License 2.0**
(see [`LICENSE`](LICENSE) and [`NOTICE`](NOTICE)).
