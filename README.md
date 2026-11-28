# Lattice-Probability

[![CI](https://github.com/nitromannitol/Lattice-Probability/actions/workflows/build.yml/badge.svg)](https://github.com/nitromannitol/Lattice-Probability/actions/workflows/build.yml)
[![Comparator audit](https://github.com/nitromannitol/Lattice-Probability/actions/workflows/comparator.yml/badge.svg)](https://github.com/nitromannitol/Lattice-Probability/actions/workflows/comparator.yml)

A Lean 4 library of discrete probability and lattice potential theory, built on
[mathlib](https://github.com/leanprover-community/mathlib4). It is the shared base of the Lean
formalizations of Ahmed Bou-Rabee's papers: a result that several of them need is proved here
once, and each formalization imports it.

This is a library, not the formalization of one paper. Its theorems are standard results of
probability and potential theory, and each principal theorem cites its source in its docstring.
The library has no `sorry` and uses only the standard axioms. A few theorems take a result from
the literature as an explicit hypothesis; they are listed under [What is assumed](#what-is-assumed).

## What the library contains

- **Random walk on `ℤᵈ`** (`LatticeProb/Walk/`). Simple and lazy random walk: Gaussian bounds on the
  transition probabilities, Green functions and their gradients, the potential kernel, local
  central limit theorems, hitting probabilities, exit times and the range. For example,
  `LatticeProb.LocalCLT.exists_abs_srwHeat_add_succ_sub_le` is the local central limit theorem on
  `ℤᵈ` (Lawler–Limic, Theorem 2.1.3), and `LatticeProb.simpleRandomWalkRecurrent` is Pólya's
  theorem in dimension two.
- **Random walk on graphs** (`LatticeProb/Graph/`). The walk on a locally finite graph: the Nash
  inequality and on-diagonal bounds, the Carne–Varopoulos bound
  (`LatticeProb.Graph.walkLaw_eval_le_carneVaropoulos`), exit times, and the divisible sandpile
  with the random-walk representation of its odometer.
- **Electrical networks and the Gaussian free field** (`LatticeProb/Network/`). Energy, the
  Dirichlet and Thomson principles, Rayleigh monotonicity, the Nash-Williams bound, the killed
  Green function, escape probabilities, the maximum principle and a Caccioppoli inequality. The
  discrete Gaussian free field with zero boundary values on a finite set is
  `LatticeProb.Network.gff`; its covariance is the killed Green function.
- **The abelian sandpile** (`LatticeProb/Sandpile/`). The integer sandpile on `ℤᵈ` under parallel
  toppling, the Diaconis–Fulton wave decomposition, recurrence, and the least action principle of
  Fey, Meester and Redig (`LatticeProb.Sandpile.le_of_isLegalToppling`).
- **Ergodic theory** (`LatticeProb/Prob/`). The maximal and Birkhoff ergodic theorems, Kingman's
  subadditive ergodic theorem (`LatticeProb.ae_tendsto_div`), the mean multiparameter subadditive
  theorem of Akcoglu and Krengel along cubes, the ergodic decomposition, and the Hewitt–Savage and
  other zero-one laws.
- **Correlation inequalities and percolation** (`LatticeProb/Prob/`, `LatticeProb/Prob/Percolation/`).
  The Harris, FKG and van den Berg–Kesten inequalities, Russo's formula
  (`LatticeProb.Percolation.fpr_piv`), and Bernoulli bond percolation on `ℤ²`.
- **Concentration and normal approximation** (`LatticeProb/Prob/`). The Bernstein, McDiarmid,
  Freedman, Fuk–Nagaev, von Bahr–Esseen, Efron–Stein, Paley–Zygmund, Ottaviani, Doob and Pinsker
  inequalities, and Gaussian concentration for Lipschitz functions. The one-dimensional
  Berry–Esseen theorem for independent summands is `LatticeProb.berryEsseen_oneDim`; McLeish's
  martingale central limit theorem, a normal comparison inequality and convex order are also
  here.
- **Gaussian processes and Brownian motion** (`LatticeProb/Gauss/`, `LatticeProb/Prob/`). The
  Kolmogorov–Chentsov theorem, Brownian motion on `ℝᵈ` (`LatticeProb.exists_isBrownian`) and its
  strong Markov property, exit times and exit positions, the isonormal process and white noise.
- **Scaling limits and couplings** (`LatticeProb/Prob/Scaling/`, `LatticeProb/Prob/`). The
  model-independent steps of a discrete-to-continuum limit: running maxima, the Cramér–Wold device,
  Slutsky's lemma, the Skorokhod representation, and couplings that bound the Lévy–Prokhorov
  distance.
- **Analysis** (`LatticeProb/Analysis/`). Negative-order Sobolev norms and the Rellich–Kondrachov
  compact embedding (`LatticeProb.Sobolev.rellichKondrachovNegSobolev_holds`), dissipative-skew
  generators and their resolvents, and smooth maxima. Regular variation, with Potter's bounds
  (`LatticeProb.potter_bounds`) and Karamata's theorem, is in `LatticeProb/Prob/`.
- **Plane topology** (`LatticeProb/Lattice/Planar/`, `LatticeProb/Topology/`). The Jordan
  separation lemma on the square lattice (`LatticeProb.Lattice.Planar.separation`), polygonal
  curves in the plane, curve spaces and curve length.
- **Spanning forests and determinantal laws** (`LatticeProb/Graph/`, `LatticeProb/Combinatorics/`,
  `LatticeProb/Prob/DPP/`, `LatticeProb/LinearAlgebra/`). An all-minors matrix-tree theorem, loop
  erasure and cycle popping, and the monotone coupling of the determinantal laws of nested
  projections (`LatticeProb.DPP.nested_projection_domination`).
- **Continuum objects** (the top-level files of `LatticeProb/`). The particle-hole process on
  `ℤᵈ`, and the white noise, heat kernels and optimal stopping values shared with Parking-Sharpness.

[`LatticeProb/Meta/AxiomsAudit.lean`](LatticeProb/Meta/AxiomsAudit.lean) names the principal
theorems and prints their axioms. The `alignment` section of [`formalization.yaml`](formalization.yaml)
matches the theorems that formalize a cited result with their sources.

The library contains about 187,000 lines of Lean in 957 modules (`LatticeProb.lean` and
`LatticeProb/`), on top of mathlib.

## Which formalizations use it

The following public formalization repositories require the library, each at a pinned commit:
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
(`81a5d257c8e410db227a6665ed08f64fea08e997` on `main`):

```lean
require «lattice-probability» from git
  "https://github.com/nitromannitol/Lattice-Probability.git" @ "<commit>"
```

`import LatticeProb` pulls in the whole library; each module can also be imported alone. The
comparator modules of `LatticeProbAudit/` are not a default target, so a dependent repository does
not build them.

The branch `main` is built with Lean `v4.32.0`. The formalizations built with Lean `v4.35.0-rc2`
pin commits of the branch `idla/phase2`. Percolation-Cluster-Homogenization and Percolation-Rigidity
pin the commit of the tag `percolation-rigidity-2026-11-03`.

## What is assumed

No result is assumed globally: the library adds no axiom. A theorem that rests on a result it does
not prove takes that result as an explicit hypothesis, a `Prop` named in its statement. The cited
results stated in [`LatticeProb/External/`](LatticeProb/External/) and not proved are:

- **The Gaussian logarithmic Sobolev inequality** (Gross, 1975; Bakry and Émery, 1985),
  `LatticeProb.GaussianLogSobolev n`. For the standard Gaussian law on `ℝⁿ` and a positive density
  `h` whose logarithm is `C`-Lipschitz, the entropy `∫ h log h` is at most `C²/2`. Its Herbst
  consequence is proved for every `n` (`LatticeProb.gaussianHerbstBound_all`). So Gaussian
  concentration, `LatticeProb.gaussian_lipschitz_concentration_unconditional`, uses no cited input.
- **Unicoherence for polygonal sets** (Newman, *Elements of the Topology of Plane Sets of Points*,
  Chapter VI), `LatticeProb.PolygonalUnicoherence`. The frontier of a bounded component of the
  complement of a compact connected finite union of segments in the plane is connected.
- **Janiszewski's theorem for polygonal sets** (Newman, Chapter V, Theorem 9.3),
  `LatticeProb.PolygonalJaniszewski`. If two compact finite unions of segments meet in at most one
  point and neither separates a point `p` from infinity, their union does not separate `p` from
  infinity. No theorem of the library uses this or the previous statement.
- **Cubical toppling clusters** (Fey-den Boer and Redig, Theorem 4.1, lower-radius part,
  [arXiv:math/0702450v2](https://arxiv.org/abs/math/0702450v2)),
  `LatticeProb.External.FeyDenBoerRedigCubicalCluster`. For `d ≥ 2`, on the background `2d − 2`
  with `N ≥ 2` extra chips at the origin, the toppled set is a cube of radius at least
  `((N + 2d − 2)^{1/d} − 3)/2`.
- **The radius bound of Fey, Levine and Peres** (Theorem 1.1,
  [arXiv:0901.3805v2](https://arxiv.org/abs/0901.3805v2)), `LatticeProb.External.FeyLevinePeresRadius`.
  For `d ≤ h ≤ 2d − 2` and `ε > 0`, the sites that topple from `h + n δ₀` eventually lie in the
  cube of radius `((d + ε)/(2d − 1 − h)) (n/ω_d)^{1/d}`. The theorems of
  [`LatticeProb/Sandpile/RadiusConsequences.lean`](LatticeProb/Sandpile/RadiusConsequences.lean)
  take this and the previous statement as hypotheses.

The other propositions of `LatticeProb/External/` are stated for the formalizations that cite
them, and are proved:

| Proposition | Source | Proof |
| --- | --- | --- |
| `PotentialKernelAsymptotics` | Lawler–Limic, Theorems 4.3.1 and 4.4.4 | `LatticeProb.External.potentialKernelAsymptotics_holds` |
| `FeyMeesterRedigLeastAction` | Fey–Meester–Redig, Theorem 2.8 | `LatticeProb.External.feyMeesterRedigLeastAction_holds` |
| `CarneVaropoulos` | Lyons–Peres, Theorem 13.4 | `LatticeProb.External.carneVaropoulos_holds` |
| `GreenNorms` | Bou-Rabee–Panagiotis, Section 3.1 | `LatticeProb.External.greenNorms_holds` |
| `BallGreenBounds` | the ball-killed Green estimates in dimension four | `LatticeProb.External.ballGreenBounds_holds` |
| `RellichKondrachovNegSobolev` | the Rellich–Kondrachov embedding in negative Sobolev order | `LatticeProb.Sobolev.rellichKondrachovNegSobolev_holds` |

Some modules also prove theorems whose hypotheses are intermediate statements that the library
does not prove. Examples are in `LatticeProb/Prob/AkcogluKrengelAE/` (the pointwise
multiparameter ergodic theorem), in the modules on the Gaussian log-Sobolev inequality in every
dimension, and in those on Raič's multivariate Berry–Esseen theorem. Each such hypothesis is a
named `Prop` in the statement, so a formalization that uses one of these theorems carries it as a
hypothesis.

## Checking the proofs

- **No `sorry`.** The library has none. Each of the five comparator challenges under
  [`LatticeProbAudit/`](LatticeProbAudit/) contains one intentional `sorry` at the statement, which
  the matching solution proves.
- **Standard axioms only.** `python3 tools/check_axioms.py` runs `#print axioms` on every
  declaration of the library, generated and private ones included. It fails on `sorryAx` and on any
  axiom other than `propext`, `Classical.choice` and `Quot.sound`.
- **No warnings.** `python3 tools/check_warnings.py` requires that the build of `LatticeProb`
  emits no error, no warning and no `sorry`.
- **Independent check of the statements.** Five principal theorems are restated in
  [`LatticeProbAudit/`](LatticeProbAudit/) using mathlib alone: Kingman's subadditive ergodic
  theorem, the discrete Gaussian free field, the binomial local central limit theorem, the
  one-dimensional Berry–Esseen theorem and the normal comparison inequality. None of them rests on
  a cited result. [leanprover/comparator](https://github.com/leanprover/comparator) checks each
  solution against its challenge with the Lean kernel and the independent nanoda kernel; see
  [`LatticeProbAudit/README.md`](LatticeProbAudit/README.md).
- **Continuous integration.** Both workflows are started manually. **CI** runs
  `python3 tools/verify.py`: the tests of the tools, the workflow and hygiene checks, the warning
  check and the axiom check. **Comparator audit** runs the same checks and the five comparator
  pairs.

The checks do not establish that a docstring's citation renders the cited source faithfully; that
is a reading.

## Building

Install [elan](https://github.com/leanprover/elan). The toolchain is pinned in
[`lean-toolchain`](lean-toolchain) (`leanprover/lean4:v4.32.0`), and Lake fetches Mathlib at the
revision pinned in [`lake-manifest.json`](lake-manifest.json).

```bash
lake exe cache get   # the first time: fetch the Mathlib build cache
lake build           # compile the library
lake build LatticeProb.Meta.AxiomsAudit      # print the axioms of the principal theorems
lake build LatticeProbAudit                  # the comparator challenges and solutions
bash LatticeProbAudit/check_standalone.sh --vocabulary   # the GFF vocabulary block, Challenge vs SolutionBasic
```

To run the comparator on one pair, build `LatticeProbAudit` and then, from the repository root,

```bash
COMPARATOR_LANDRUN=<landrun> COMPARATOR_LEAN4EXPORT=<lean4export> COMPARATOR_NANODA=<nanoda_bin> \
  lake env <comparator>/.lake/build/bin/comparator LatticeProbAudit/Kingman/comparator.json
```

The revisions of the comparator, `lean4export`, `landrun` and `nanoda` are pinned in
[`.github/workflows/comparator.yml`](.github/workflows/comparator.yml) and recorded in
[`LatticeProbAudit/COMPARATOR_RUNS.md`](LatticeProbAudit/COMPARATOR_RUNS.md).

| Command | What it checks |
|---|---|
| `python3 tools/check_axioms.py` | `#print axioms` on every declaration of the library; fails on `sorryAx` or an axiom other than `propext`, `Classical.choice`, `Quot.sound` |
| `python3 tools/check_warnings.py` | the build of `LatticeProb` emits no error, no warning and no `sorry` |
| `python3 tools/check_names.py FILE` | every `LatticeProb.*` name mentioned in a text file exists |
| `python3 tools/verify.py` | the tests of the tools, the workflow, hygiene and comparator configuration checks, `check_warnings` and `check_axioms`, as the continuous integration does |

## Repository layout

```text
LatticeProb.lean         the root module (imports the whole library)
LatticeProb/
  Walk/                  random walk on ℤ^d
  Graph/                 random walk on locally finite graphs; spanning forests
  Network/               electrical networks and the Gaussian free field
  Sandpile/              the abelian sandpile on ℤ^d
  Prob/                  ergodic theory, inequalities, Brownian motion, percolation, scaling limits
  Gauss/                 Gaussian measures, the isonormal process, white noise
  Analysis/              Sobolev norms, generators and semigroups, smooth maxima
  Lattice/, Topology/    lattice geometry and plane topology
  Combinatorics/, LinearAlgebra/, Euclidean/, Order/, Data/, Support/
                         supporting results
  External/              the cited results stated as propositions
  Meta/                  the axiom reports
LatticeProbAudit/        the Mathlib-only comparator pairs
tools/                   the checkers listed under Building
NOTICE, licenses/        the third-party notices and retained licenses
```

## How this was built

The Lean code was written with AI assistance, using models from Anthropic (Claude) and
DeepSeek, under the direction of the author. Every proof is checked by the Lean kernel. The
models, tooling, cost and review status are disclosed in [`formalization.yaml`](formalization.yaml),
following the [mathlib-initiative](https://github.com/mathlib-initiative/formalization.yaml)
standard.

## Authors, citation, acknowledgements

The Lean development is by **Ahmed Bou-Rabee**.  To cite it, use
[`CITATION.cff`](CITATION.cff).

This library is built on [Lean 4](https://lean-lang.org) and
[Mathlib](https://github.com/leanprover-community/mathlib4).  Three modules
of `LatticeProb/Prob/` are adapted from the percolation library of
[`anthropics/formal-math`](https://github.com/anthropics/formal-math), the
modules of `LatticeProb/Lattice/Planar/` from
[`rotor-23`](https://github.com/nitromannitol/rotor-23), and sixteen continuum
modules from
[`Parking-Sharpness`](https://github.com/nitromannitol/Parking-Sharpness);
[`NOTICE`](NOTICE) lists the files and the commits.  113 modules, among them those on curve spaces and curve length, optional stopping,
finite Dirichlet problems, couplings, Gaussian concentration and comparison, and Brownian
motion, are adapted from Leonardo Bonanno's
[`lean-formalizations`](https://github.com/leobon12/lean-formalizations); they are listed below.

<details>
<summary>The modules adapted from Leonardo Bonanno's <code>lean-formalizations</code></summary>

- `LatticeProb/Topology/CurveSpace.lean`
- `LatticeProb/Prob/BoundedStopping.lean`
- `LatticeProb/Network/Dirichlet.lean`
- `LatticeProb/Network/FiniteCalculus.lean`
- `LatticeProb/Prob/SupportedLaw.lean`
- `LatticeProb/Prob/LevyProkhorovMaps.lean`
- `LatticeProb/Prob/DependentKernelMap.lean`
- `LatticeProb/Prob/SubcouplingCompletion.lean`
- `LatticeProb/Prob/MatchedCellCoupling.lean`
- `LatticeProb/Prob/FinitePartitionCoupling.lean`
- `LatticeProb/Prob/FinitePartitionCouplingKernel.lean`
- `LatticeProb/Prob/CameronMartin.lean`
- `LatticeProb/Prob/GaussProductRotation.lean`
- `LatticeProb/Prob/GaussSteinIBP.lean`
- `LatticeProb/Prob/GaussSmoothBdd.lean`
- `LatticeProb/Prob/GaussSmoothMGF.lean`
- `LatticeProb/Prob/GaussMollify.lean`
- `LatticeProb/Prob/BrownianOpenExit.lean`
- `LatticeProb/Prob/BrownianOpenExitStopping.lean`
- `LatticeProb/Prob/BrownianOpenExitFinite.lean`
- `LatticeProb/Analysis/HarmonicBridge.lean`
- `LatticeProb/Prob/GaussLipConcentration.lean`
- `LatticeProb/Prob/BrownianMomentsCore.lean`
- `LatticeProb/Analysis/HessianTaylorRemainder.lean`
- `LatticeProb/Prob/DyadicExitApprox.lean`
- `LatticeProb/Prob/BrownianPathSpace.lean`
- `LatticeProb/Prob/BrownianIncrementMoments.lean`
- `LatticeProb/Prob/BrownianWeakMarkovPath.lean`
- `LatticeProb/Prob/BrownianFiniteStopping.lean`
- `LatticeProb/Prob/BrownianHessianTaylor.lean`
- `LatticeProb/Prob/BrownianPredictableTaylor.lean`
- `LatticeProb/Prob/BrownianStoppedSum.lean`
- `LatticeProb/Prob/BrownianStoppedLimit.lean`
- `LatticeProb/Prob/BrownianPathHarmonicExit.lean`
- `LatticeProb/Prob/Quantile.lean`
- `LatticeProb/Prob/BinomialTail.lean`
- `LatticeProb/Prob/SkorokhodPartition.lean`
- `LatticeProb/Prob/SkorokhodMix.lean`
- `LatticeProb/Prob/TrivialSigma.lean`
- `LatticeProb/Prob/QuantileMap.lean`
- `LatticeProb/Prob/QuantileLimit.lean`
- `LatticeProb/Prob/BinomialDomination.lean`
- `LatticeProb/Prob/SkorokhodSpace.lean`
- `LatticeProb/Prob/TrivialSigmaJoin.lean`
- `LatticeProb/Prob/GaussPittCore.lean`
- `LatticeProb/Prob/GaussPittVector.lean`
- `LatticeProb/Prob/GaussAssociationSets.lean`
- `LatticeProb/Prob/BrownianAbsMoments.lean`
- `LatticeProb/Prob/SkorokhodLaw.lean`
- `LatticeProb/Prob/BrownianGermZeroOne.lean`
- `LatticeProb/Prob/BrownianAbsMomentsFubini.lean`
- `LatticeProb/Prob/GaussPittSmooth.lean`
- `LatticeProb/Topology/Length/CurveLength.lean`
- `LatticeProb/Prob/GaussBorellFinite.lean`
- `LatticeProb/Prob/GaussKahaneStein.lean`
- `LatticeProb/Prob/GaussKahaneCore.lean`
- `LatticeProb/Topology/PolishContinuousMap.lean`
- `LatticeProb/Prob/BrownianTailZeroOne.lean`
- `LatticeProb/Prob/GaussPittLipschitz.lean`
- `LatticeProb/Prob/GaussBorellVector.lean`
- `LatticeProb/Prob/GaussKahaneBound.lean`
- `LatticeProb/Topology/Length/LengthSpace.lean`
- `LatticeProb/Prob/Skorokhod.lean`
- `LatticeProb/Prob/GaussKahaneInterp.lean`
- `LatticeProb/Prob/GaussSupTailBorell.lean`
- `LatticeProb/Topology/Length/CurveNatural.lean`
- `LatticeProb/Topology/Length/Midpoint.lean`
- `LatticeProb/Topology/Length/Internal.lean`
- `LatticeProb/Prob/GaussAssociationEvents.lean`
- `LatticeProb/Prob/GaussBorellSeq.lean`
- `LatticeProb/Prob/GaussKahaneVector.lean`
- `LatticeProb/Topology/Length/LengthGeodesic.lean`
- `LatticeProb/Topology/Length/Menger.lean`
- `LatticeProb/Prob/GaussAssociationFun.lean`
- `LatticeProb/Prob/GaussKahaneRpow.lean`
- `LatticeProb/Topology/Length/Geodesic.lean`
- `LatticeProb/Topology/Length/LengthLimit.lean`
- `LatticeProb/Prob/CondIndepEv.lean`
- `LatticeProb/Analysis/ReciprocalPowerDecay.lean`
- `LatticeProb/Analysis/MatrixHeat.lean`
- `LatticeProb/Network/Conductance.lean`
- `LatticeProb/Analysis/Polynomial/Degree.lean`
- `LatticeProb/Prob/EfronSteinSigma.lean`
- `LatticeProb/Network/HeatGenerator.lean`
- `LatticeProb/Network/DirichletForm.lean`
- `LatticeProb/Analysis/Polynomial/Laplacian.lean`
- `LatticeProb/Prob/GaussKahane2Const.lean`
- `LatticeProb/Network/HeatUniformization.lean`
- `LatticeProb/Network/KilledHeat.lean`
- `LatticeProb/Network/DirichletSpace.lean`
- `LatticeProb/Network/WeightedGradient.lean`
- `LatticeProb/Network/AnchoredEnergy.lean`
- `LatticeProb/Analysis/Polynomial/BallVanishing.lean`
- `LatticeProb/Analysis/Polynomial/Analytic.lean`
- `LatticeProb/Prob/CondIndepDetermined.lean`
- `LatticeProb/Network/ConductanceHarmonic.lean`
- `LatticeProb/Network/EnergyENN.lean`
- `LatticeProb/Network/HeatPositivity.lean`
- `LatticeProb/Network/DirichletSpaceComplete.lean`
- `LatticeProb/Network/AnchoredTraceMinimizer.lean`
- `LatticeProb/Topology/Length/SetDist.lean`
- `LatticeProb/Prob/GaussSupTailField.lean`
- `LatticeProb/Network/ConductanceBridge.lean`
- `LatticeProb/Analysis/Polynomial/BoundaryApproximation.lean`
- `LatticeProb/Analysis/Polynomial/Dirichlet.lean`
- `LatticeProb/Prob/AEDetermined.lean`
- `LatticeProb/Prob/CondIndepEvJoin.lean`
- `LatticeProb/Network/HeatKernel.lean`
- `LatticeProb/Network/AnchoredMinimizer.lean`
- `LatticeProb/Topology/Length/InternalOps.lean`
- `LatticeProb/Prob/EfronSteinSigmaResample.lean`
- `LatticeProb/Prob/CondCopies.lean`
- `LatticeProb/Topology/Length/InternalLimit.lean`

</details>

[`NOTICE`](NOTICE) also records the modules adapted from Ahmed Bou-Rabee's
[`finite-avalanche`](https://github.com/nitromannitol/finite-avalanche), from Álvaro Begué's
[`schoenflies-lean`](https://github.com/alonamaloh/schoenflies-lean) and from Scott Armstrong's
finite-avalanches formalization, with their sources.

The comparator audit in
[`LatticeProbAudit/`](LatticeProbAudit/) is set up for
[`leanprover/comparator`](https://github.com/leanprover/comparator).

## License

The Lean code in this repository is licensed under the **Apache License 2.0**
(see [`LICENSE`](LICENSE) and [`NOTICE`](NOTICE)).
