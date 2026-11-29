# Lattice-Probability

[![CI](https://github.com/nitromannitol/Lattice-Probability/actions/workflows/build.yml/badge.svg)](https://github.com/nitromannitol/Lattice-Probability/actions/workflows/build.yml)
[![Comparator audit](https://github.com/nitromannitol/Lattice-Probability/actions/workflows/comparator.yml/badge.svg)](https://github.com/nitromannitol/Lattice-Probability/actions/workflows/comparator.yml)

A Lean 4 library of discrete probability and lattice potential theory, built on
[mathlib](https://github.com/leanprover-community/mathlib4). It covers random walks on `ℤᵈ` and on
graphs, electrical networks, the Gaussian free field, the sandpile, ergodic theory, percolation,
Brownian motion, plane topology and Liouville quantum gravity. It is the shared base of the Lean
formalizations of Ahmed Bou-Rabee's papers: a result that several of them need is proved here once,
and each formalization imports it.

The library has 10007 modules, builds with Lean `v4.35.0-rc2`, has no `sorry` and adds no axiom.
Its theorems are standard results, and each principal theorem cites its source in its docstring.
The library states nineteen results of the literature as propositions. Seventeen of them are proved.
The other two are stated without proof, and no theorem of the library uses them (see [Scope](#scope)).

## What the library contains

- **Random walk on `ℤᵈ` and on graphs.** Simple and lazy random walk: Gaussian bounds on the
  transition probabilities, Green functions and their gradients, the potential kernel, hitting
  probabilities, exit times and the range. `LatticeProb.LocalCLT.exists_abs_srwHeat_add_succ_sub_le`
  is the local central limit theorem on `ℤᵈ` (Lawler–Limic, Theorem 2.1.3), and
  `LatticeProb.simpleRandomWalkRecurrent` is Pólya's theorem in dimension two. On a locally finite
  graph the library proves the Nash inequality and the Carne–Varopoulos bound
  (`LatticeProb.Graph.walkLaw_eval_le_carneVaropoulos`).
- **Electrical networks and the Gaussian free field.** Energy, the Dirichlet and Thomson principles,
  Rayleigh monotonicity, the Nash-Williams bound, the killed Green function, escape probabilities
  and a Caccioppoli inequality. The discrete Gaussian free field with zero boundary values on a
  finite set is `LatticeProb.Network.gff`; its covariance is the killed Green function.
- **The sandpile.** The integer sandpile on `ℤᵈ` under parallel toppling, the Diaconis–Fulton wave
  decomposition, recurrence, the least action principle of Fey, Meester and Redig
  (`LatticeProb.Sandpile.le_of_isLegalToppling`), and the divisible sandpile with the random-walk
  representation of its odometer.
- **Ergodic theory.** The maximal and Birkhoff ergodic theorems, Kingman's subadditive ergodic
  theorem (`LatticeProb.ae_tendsto_div`), the multiparameter subadditive theorem of Akcoglu and
  Krengel, the ergodic decomposition, and the Hewitt–Savage and other zero-one laws.
- **Percolation.** The Harris, FKG and van den Berg–Kesten inequalities, Russo's formula
  (`LatticeProb.Percolation.fpr_piv`), Bernoulli percolation on `ℤᵈ` with Kesten's theorem and
  sharpness of the phase transition, the Russo–Seymour–Welsh and Duminil-Copin arguments in the
  plane, the Peierls argument, and critical percolation on `ℤ³`.
- **Concentration and normal approximation.** The Bernstein, McDiarmid, Freedman, Fuk–Nagaev, von
  Bahr–Esseen, Efron–Stein, Paley–Zygmund, Ottaviani, Doob and Pinsker inequalities, and Gaussian
  concentration for Lipschitz functions. The one-dimensional Berry–Esseen theorem for independent
  summands is `LatticeProb.berryEsseen_oneDim`. McLeish's martingale central limit theorem, a
  normal comparison inequality and convex order are also here.
- **Gaussian processes and Brownian motion.** The Kolmogorov–Chentsov theorem, Brownian motion on `ℝᵈ`
  (`LatticeProb.exists_isBrownian`) and its strong Markov property, exit times and exit positions,
  the isonormal process, white noise and the Cameron–Martin theorem.
- **Scaling limits and couplings.** The model-independent steps of a discrete-to-continuum limit:
  running maxima, the Cramér–Wold device, Slutsky's lemma, the Skorokhod representation, and
  couplings that bound the Lévy–Prokhorov distance. Regular variation, with Potter's bounds
  (`LatticeProb.potter_bounds`) and Karamata's theorem, is also here.
- **Analysis.** Negative-order Sobolev norms and the Rellich–Kondrachov compact embedding
  (`LatticeProb.Sobolev.rellichKondrachovNegSobolev_holds`), Gilbarg–Trudinger estimates for the
  Dirichlet problem, and dissipative-skew generators and their resolvents.
- **Plane topology.** The Jordan separation lemma on the square lattice
  (`LatticeProb.Lattice.Planar.separation`), the Jordan curve and Schoenflies theorems, polygonal
  sets, unicoherence and Janiszewski's theorem, Cannon's planar topology, curve spaces and
  curve length.
- **Spanning forests and determinantal laws.** An all-minors matrix-tree theorem, loop erasure and
  cycle popping, uniform spanning trees, and the monotone coupling of the determinantal laws of
  nested projections (`LatticeProb.DPP.nested_projection_domination`).
- **Liouville quantum gravity.** The Gaussian free field in the plane, Gaussian multiplicative
  chaos and the area measure, quantum cones, mated-CRT maps and harmonic balls, the Liouville
  first passage percolation metric, and Sheffield's quantum zipper.
- **Reflected random walk in random environments.** The reflected walk on random planar cell
  configurations and its invariance principle (Gwynne–Miller–Sheffield; Gwynne–Sung).
- **Continuum objects.** The particle-hole process on `ℤᵈ`, and the white noise, heat kernels and
  optimal stopping values shared with Parking-Sharpness.

[`LatticeProb/Meta/AxiomsAudit.lean`](LatticeProb/Meta/AxiomsAudit.lean) names the principal theorems
and prints their axioms. The `alignment` section of [`formalization.yaml`](formalization.yaml) matches
the theorems that formalize a cited result with their sources.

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

Import the modules you need; each can be imported alone. Each top folder has an umbrella module
that imports all of its modules, such as `LatticeProb.Walk` for `LatticeProb/Walk/`. The root module
`LatticeProb` imports every umbrella except `LatticeProb.Meta`. The comparator modules of
`LatticeProbAudit/` are not a default target, so a dependent repository does not build them.

The library is built with Lean `v4.35.0-rc2`. The commits that the formalizations pin, on the earlier
Lean `v4.32.0` line or on the branch `idla/phase2`, are ancestors of `main`, with one exception.
Percolation-Cluster-Homogenization and Percolation-Rigidity pin the commit of the tag
`percolation-rigidity-2026-11-03`, which the tag keeps reachable.

## Scope

The library states nineteen results of the literature as propositions, so that a formalization
that cites one can carry it as a hypothesis. Thirteen are stated next to their proofs, and the six
Gilbarg–Trudinger propositions in [`LatticeProb/External/`](LatticeProb/External/). Seventeen are
proved in the library with no hypothesis:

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
| `GilbargTrudingerSupEstimate` | Gilbarg–Trudinger, Theorem 3.7 | `LatticeProb.External.gilbargTrudingerSupEstimate_holds` |
| `GilbargTrudingerHolderExtension` | Gilbarg–Trudinger, Lemma 6.37 | `LatticeProb.Elliptic.HolderExtension.gilbargTrudingerHolderExtension_holds` |
| `GilbargTrudingerWeakHomogeneousUniqueness` | Gilbarg–Trudinger, Corollary 8.2 | `LatticeProb.External.gilbargTrudingerWeakHomogeneousUniqueness_holds` |
| `GilbargTrudingerZeroBoundaryApproximation` | Gilbarg–Trudinger, Section 7.5 | `LatticeProb.External.gilbargTrudingerZeroBoundaryApproximation_holds` |

Two are stated without proof: `GilbargTrudingerBoundaryRegularity` (Gilbarg–Trudinger,
Theorem 6.19) and `GilbargTrudingerSchauderEstimate` (Theorem 6.6). No theorem of the library
uses them.
[`critical-long-range-conductance`](https://github.com/nitromannitol/critical-long-range-conductance)
takes them as hypotheses.

Some theorems still state a proved proposition as a hypothesis. For example,
`LatticeProb.gaussian_lipschitz_concentration` takes `GaussianHerbstBound n`, and
`LatticeProb.gaussian_lipschitz_concentration_unconditional` does not.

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
- **Continuous integration.** Both workflows are started manually. **CI** runs
  `python3 tools/verify.py`: the tests of the tools, the workflow and hygiene checks, the warning
  check and the axiom check. **Comparator audit** runs the same checks and the five comparator
  pairs.

No check can confirm that a docstring states its cited source faithfully; that needs a reader.

## Building

Install [elan](https://github.com/leanprover/elan). The toolchain is pinned in
[`lean-toolchain`](lean-toolchain) (`leanprover/lean4:v4.35.0-rc2`), and Lake fetches Mathlib at the
revision pinned in [`lake-manifest.json`](lake-manifest.json).

```bash
lake exe cache get   # the first time: fetch the Mathlib build cache
lake build           # the default target LatticeProbV435: the Liouville quantum gravity part and the modules it imports
lake build LatticeProb                       # every module of the library
lake build LatticeProb.Meta.AxiomsAudit      # print the axioms of the principal theorems
lake build LatticeProbAudit                  # the comparator challenges and solutions
bash LatticeProbAudit/check_standalone.sh --vocabulary   # the definitions shared by a challenge and its solution agree
python3 tools/verify.py                      # all the checks, as the continuous integration runs them
```

`python3 tools/check_names.py FILE` checks that every `LatticeProb.*` name mentioned in a text file
exists.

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
LatticeProb/             the library, about 1.6 million lines of Lean in 10007 modules
  External/              the Gilbarg–Trudinger results stated as propositions
  Meta/                  the axiom reports
LatticeProbAudit/        the Mathlib-only comparator pairs
tools/                   the checkers described under Checking the proofs and Building, and the
                         scripts that move modules (see MIGRATION.md)
.github/workflows/       the two manual workflows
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
`LatticeProb/Prob/AnalyticUniversalMeasurable.lean` from
[`subdiffusive-process`](https://github.com/nitromannitol/subdiffusive-process);
[`NOTICE`](NOTICE) lists the files and the commits.

The modules of the folders `LatticeProb/LQG/Metric/`, `LatticeProb/LQG/MatedCRT/`, `LatticeProb/LQG/QuantumZipper/`,
`LatticeProb/LQG/Dimension/`, `LatticeProb/LQG/HigherDim/`, `LatticeProb/LQG/Supercritical/`,
`LatticeProb/Walk/ReflectedGMS/`, `LatticeProb/Walk/Reflected/`, `LatticeProb/Prob/BrownianBalls/`,
`LatticeProb/Network/MeshOnly/` and `LatticeProb/Gauss/GaussianLQG.lean` (until the reorganization recorded in
[`MIGRATION.md`](MIGRATION.md) they formed `LatticeProb/Bonanno/`) are copied from Leonardo Bonanno's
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
finite-avalanches formalization, with their sources. One module adapts a proof of Mathlib, whose
copyright attribution it keeps.

The comparator audit in
[`LatticeProbAudit/`](LatticeProbAudit/) is set up for
[`leanprover/comparator`](https://github.com/leanprover/comparator).

## License

The Lean code in this repository is licensed under the **Apache License 2.0**
(see [`LICENSE`](LICENSE) and [`NOTICE`](NOTICE)).
