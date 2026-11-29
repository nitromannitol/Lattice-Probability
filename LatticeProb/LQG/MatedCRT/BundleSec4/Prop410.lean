/- Adapted from Leonardo Bonanno's lean-formalizations (https://github.com/leobon12/lean-formalizations),
   source module MatedCRTHarmonic.BundleSec4.Prop410 at commit fdb5cad; only the module paths of local imports are changed.
   Declarations, examples and checks that the copied results do not use are omitted.
   Imports of copied modules that this file does not need are replaced by their own imports. -/
import LatticeProb.LQG.MatedCRT.BundleSec4.Density
import LatticeProb.LQG.MatedCRT.BundleSec4.Prop210Source
import LatticeProb.LQG.MatedCRT.Lemma38Source.OneScale
import LatticeProb.LQG.MatedCRT.MesoModel.FinalAssembly
import LatticeProb.LQG.MatedCRT.GMS4.Prop210
import LatticeProb.LQG.MatedCRT.GMSLemma27.CellModel
import LatticeProb.LQG.MatedCRT.CellFamily.ProducersCellCoupling
import LatticeProb.LQG.MatedCRT.GMS4.Prop48
import LatticeProb.LQG.MatedCRT.GMS4.Prop410Rooting
import LatticeProb.LQG.MatedCRT.GMS4.SmallRootMass
import LatticeProb.LQG.MatedCRT.GMSLemma27.Consumers
import LatticeProb.LQG.MatedCRT.CellScaling.L27Bridge
import LatticeProb.LQG.MatedCRT.MesoModel.RecAdmissible
import LatticeProb.LQG.MatedCRT.GMS3.Theorem14
import LatticeProb.LQG.MatedCRT.CellFamily.Interfaces
import Mathlib
import LatticeProb.LQG.MatedCRT.Frozen.MatedCRTGraph
import LatticeProb.LQG.MatedCRT.Frozen.MatedCRTLrCoord
import LatticeProb.LQG.MatedCRT.Frozen.IsCorrelatedBM2
import LatticeProb.LQG.MatedCRT.Frozen.MatedCRTLrCov
import LatticeProb.LQG.MatedCRT.Frozen.MatedCRTTwoSidedMin
import LatticeProb.LQG.MatedCRT.Frozen.CellularEmbedding
import LatticeProb.LQG.MatedCRT.Frozen.MesoscopicControlWith
import LatticeProb.LQG.MatedCRT.MatedCRT.BrownianLaw
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Process.FiniteDimensionalLaws
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import LatticeProb.LQG.MatedCRT.Frozen.Recurrent
import LatticeProb.LQG.MatedCRT.Frozen.MatedCRTPath2
import LatticeProb.LQG.MatedCRT.Frozen.MatedCRTEdge
import LatticeProb.LQG.MatedCRT.Frozen.MatedCRTIsLocallyFinite
import LatticeProb.LQG.MatedCRT.Frozen.IsCellCoupling
import LatticeProb.LQG.MatedCRT.MatedCRT.LocalFiniteness
import LatticeProb.LQG.MatedCRT.Frozen.Adj
import LatticeProb.LQG.MatedCRT.Frozen.LFMultigraph
import LatticeProb.LQG.MatedCRT.Frozen.State
import LatticeProb.LQG.MatedCRT.Frozen.StateMeasurableSpace
import LatticeProb.LQG.MatedCRT.Frozen.HitTime
import LatticeProb.LQG.MatedCRT.Frozen.WalkLaw
import LatticeProb.LQG.MatedCRT.Frozen.VertexPath
import LatticeProb.LQG.MatedCRT.Frozen.Dart
import LatticeProb.LQG.MatedCRT.Frozen.IsConnectedSet
import LatticeProb.LQG.MatedCRT.HarmonicInfinity.Mesoscopic
import LatticeProb.LQG.MatedCRT.Implementation.MatedCRTGraphConnected
import LatticeProb.LQG.MatedCRT.Harmonic.Harm
import LatticeProb.LQG.MatedCRT.Harmonic.Graph
import Mathlib.Probability.Kernel.IonescuTulcea.Traj
import Mathlib.Probability.Kernel.Composition.Lemmas
import Mathlib.MeasureTheory.OuterMeasure.Basic
import LatticeProb.LQG.MatedCRT.Markov.Chain
import LatticeProb.LQG.MatedCRT.GoodScales.Bound
import LatticeProb.LQG.MatedCRT.CellularFacts.Basic
import LatticeProb.LQG.MatedCRT.Frozen.AnnularEvent
import LatticeProb.LQG.MatedCRT.Frozen.VerticesMeeting

/-!
# [18] Proposition 2.10 from Proposition 4.10 and (4.20), on MTC's family

[18] : "Proposition 2.10 is an immediate consequence of Proposition 4.10 and
(4.20)." Here, for the bundle model:

* `prop210Source_of_prop410Source`: `Prop410Source P η` (Proposition 4.10 for the bundle's γ-cone curve `η`, geometric
  `u_*^ε`) implies `Prop210Source` for MTC's dyadic family, through the concrete (4.20)
  (`BundleSec4.ae_uDens_le_two_uStar`), G4's deterministic transfer `GMS4.prop210Bound_of_localized_integral_ae`
  (threshold `2A`, tolerance `2ε^α`), and the dyadic absorption `2ε^α ≤ ε^{α/2}` for small meshes (probability `≤ 1`
  otherwise; rate constant `Cfail + 2`);
* `prop410Source_congr_ae`: the statement only depends on the a.e. class of the curve;
* `exists_cellModel_of_matingOfTrees_of_prop410Source`, the companion map conclusion: both
  frozen v3 conclusions with `Prop410Source` (at the cone realization's curve of every coupling) as the only remaining
  input.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Metric Filter
open scoped ENNReal NNReal

namespace MatedCRTHarmonic.BundleSec4

open MatedCRTHarmonic

/-- G3's Proposition 2.10 bound is monotone in the tolerance. -/
theorem bundle_prop210Bound_mono_tol {V E : Type*} {G : LFMultigraph V E} {o : V}
    (H : CellularEmbedding G o) {D : Set ℂ} {f : ℂ → ℝ} {A η η' : ℝ} (hη : η ≤ η')
    (h : GMS3.Prop210Bound H D f A η) : GMS3.Prop210Bound H D f A η' :=
  h.trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal hη))

section Coupling

variable {γ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  {X X₀ hIG₀ : Ω → MatedCRT.Field} {B B' B₀ B₀' : ℝ≥0 → Ω → ℝ} {U : Ω → ℝ}
  {ηL η η₀ : Ω → C(ℝ, ℂ)} {bm : Ω → MatedCRT.Path2}

end Coupling

end MatedCRTHarmonic.BundleSec4
