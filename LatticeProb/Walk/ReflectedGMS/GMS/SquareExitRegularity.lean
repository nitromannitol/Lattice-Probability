import LatticeProb.Walk.ReflectedGMS.GMS.ExitPointRegularity
import LatticeProb.Walk.ReflectedGMS.GMS.OriginExitLaw
import LatticeProb.Walk.ReflectedGMS.GMS.OriginParentBlock
import LatticeProb.Walk.ReflectedGMS.GMS.GoodStartTransfer
import LatticeProb.Walk.ReflectedGMS.GMS.Lemma314LexMin
import LatticeProb.Prob.BrownianBalls.BrownianStrongMarkov
import LatticeProb.Prob.HittingAndExitTimes.PlanarBrownianGermZeroOne
import LatticeProb.Topology.BrownianCurveLaws.AnisotropicBrownianCurveSupport

/-!
# Brownian motion exits a box regularly

The probabilistic half of the continuity of the exit point used in the proofs of Theorem 3.10 and
Lemma 3.14 of Gwynne, Miller and Sheffield (arXiv:1807.07515), which the printed proofs use without
proof. We follow the written proof supplied for this gap ("Continuity of the exit point"): a
Brownian motion with positive definite covariance, started anywhere, leaves a bounded open set
`U` at a finite time; if every boundary point `p` of `U` has an exterior open half-space
`{y | ⟪n, y - p⟫ > 0}` (disjoint from `closure U`) for a direction `n` from a countable list, then
right after its exit time the motion visits this half-space at arbitrarily small times, by the
strong Markov property at the exit time and Blumenthal's zero-one law for the one-dimensional
projection of the restarted motion (Mörters–Peres, *Brownian Motion*, Theorems 2.7 and 2.16).
Together with `continuousAt_exitPointFrom_of_frequently`, the exit point is then almost surely
jointly continuous in the starting point and the path. The open parent block `(-1, 2)²` has the
four exterior normals `± e₁, ± e₂`.

## Main results

* `exitPointContinuousAt_of_exteriorNormals`: `ExitPointContinuousAt target U z` for every bounded
  open `U` with exterior normals from a countable list and every start `z`.
* `exitPointContinuousAt_unitOpenParentBlock`: the case of the open parent block `(-1, 2)²`, which
  discharges the hypothesis `hcont` of `lemma3_14_lexMin`.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace ReflectedGMS.GMS

open StatementIngredients

noncomputable section

/-! ### Rational times -/

/-- If a continuous path visits an open set at times arbitrarily close to `τ` after `τ`, then it
does so at the times `τ + q` for rational `q > 0` arbitrarily close to `0`. -/
theorem exists_rat_of_frequently {X : Type*} [TopologicalSpace X] {g : ℝ≥0 → X}
    (hg : Continuous g) {O : Set X} (hO : IsOpen O) {τ : ℝ≥0}
    (h : ∃ᶠ t in 𝓝[>] τ, g t ∈ O) (m : ℕ) :
    ∃ q : ℚ, 0 < q ∧ (q : ℝ) < 1 / ((m : ℝ) + 1) ∧ g (τ + Real.toNNReal q) ∈ O := by
  have hb : τ < τ + Real.toNNReal (1 / ((m : ℝ) + 1)) :=
    lt_add_of_pos_right _ (Real.toNNReal_pos.2 (by positivity))
  obtain ⟨t, htO, ht⟩ := (h.and_eventually (Ioo_mem_nhdsGT hb)).exists
  set G : ℝ → X := fun r => g (Real.toNNReal ((τ : ℝ) + r)) with hG
  have hGc : Continuous G :=
    hg.comp (continuous_real_toNNReal.comp (continuous_const.add continuous_id))
  have hW : IsOpen (G ⁻¹' O ∩ Ioo 0 (1 / ((m : ℝ) + 1))) := (hO.preimage hGc).inter isOpen_Ioo
  have hτt : (τ : ℝ) < t := NNReal.coe_lt_coe.2 ht.1
  have htb : (t : ℝ) < τ + 1 / ((m : ℝ) + 1) := by
    have h2 := NNReal.coe_lt_coe.2 ht.2
    rwa [NNReal.coe_add, Real.coe_toNNReal _ (by positivity)] at h2
  have hmem : (t : ℝ) - τ ∈ G ⁻¹' O ∩ Ioo 0 (1 / ((m : ℝ) + 1)) := by
    refine ⟨?_, by linarith, by linarith⟩
    have hsum : (τ : ℝ) + ((t : ℝ) - τ) = t := by ring
    show g (Real.toNNReal ((τ : ℝ) + ((t : ℝ) - τ))) ∈ O
    rw [hsum, Real.toNNReal_coe]
    exact htO
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hW _ hmem
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show (t : ℝ) - τ - ε < (t : ℝ) - τ + ε by linarith)
  have hq : (q : ℝ) ∈ G ⁻¹' O ∩ Ioo 0 (1 / ((m : ℝ) + 1)) :=
    hball (by rw [Real.ball_eq_Ioo]; exact ⟨hq1, hq2⟩)
  have hq0 : (0 : ℝ) < q := hq.2.1
  refine ⟨q, Rat.cast_pos.1 hq0, hq.2.2, ?_⟩
  have hO' : g (Real.toNNReal ((τ : ℝ) + q)) ∈ O := hq.1
  rwa [Real.toNNReal_add (NNReal.coe_nonneg τ) hq0.le, Real.toNNReal_coe] at hO'

/-! ### Positivity of a fixed projection at small times -/

/-- The complex coordinate `ω t 0 + i ω t 1` of a planar path. -/
def complexCoord (ω : BouRabeeGwynne.BrownianPath 2) (t : ℝ≥0) : ℂ := ⟨ω t 0, ω t 1⟩

theorem complexCoord_eq (ω : BouRabeeGwynne.BrownianPath 2) (t : ℝ≥0) :
    complexCoord ω t = ((ω t 0 : ℝ) : ℂ) + ((ω t 1 : ℝ) : ℂ) * Complex.I := by
  apply Complex.ext <;> simp [complexCoord]

theorem continuous_complexCoord (ω : BouRabeeGwynne.BrownianPath 2) :
    Continuous (complexCoord ω) := by
  have h0 : Continuous fun t => ω t 0 := (PiLp.continuous_apply 2 _ 0).comp ω.continuous
  have h1 : Continuous fun t => ω t 1 := (PiLp.continuous_apply 2 _ 1).comp ω.continuous
  have h : complexCoord ω = fun t => ((ω t 0 : ℝ) : ℂ) + ((ω t 1 : ℝ) : ℂ) * Complex.I :=
    funext (complexCoord_eq ω)
  rw [h]
  exact (Complex.continuous_ofReal.comp h0).add
    ((Complex.continuous_ofReal.comp h1).mul continuous_const)

/-- Under a standard Brownian law on planar paths, the complex coordinate is a planar Brownian
motion. -/
theorem isPlanarBrownian_complexCoord {μ : Measure (BouRabeeGwynne.BrownianPath 2)}
    (hμ : BouRabeeGwynne.IsStandardBrownianLaw μ) :
    LatticeProb.PlanarBrownian.IsPlanarBrownian (fun t ω => complexCoord ω t) μ where
  measurable t := by
    show Measurable fun ω : BouRabeeGwynne.BrownianPath 2 => complexCoord ω t
    have h0c : Continuous fun ω : BouRabeeGwynne.BrownianPath 2 => ω t 0 :=
      (PiLp.continuous_apply 2 _ 0).comp (continuous_eval_const t)
    have h1c : Continuous fun ω : BouRabeeGwynne.BrownianPath 2 => ω t 1 :=
      (PiLp.continuous_apply 2 _ 1).comp (continuous_eval_const t)
    have h0 := h0c.measurable
    have h1 := h1c.measurable
    have h : (fun ω : BouRabeeGwynne.BrownianPath 2 => complexCoord ω t) =
        fun ω => ((ω t 0 : ℝ) : ℂ) + ((ω t 1 : ℝ) : ℂ) * Complex.I :=
      funext fun ω => complexCoord_eq ω t
    rw [h]
    exact (Complex.measurable_ofReal.comp h0).add
      ((Complex.measurable_ofReal.comp h1).mul_const _)
  re := hμ.2.1 0
  im := hμ.2.1 1
  indep := hμ.2.2.indepFun (by decide)

/-- **Positivity in a fixed direction at small times** (Blumenthal's zero-one law): under a
standard Brownian law, for `c ≠ 0`, almost surely `⟪c, ω s⟫ > 0` at times `s > 0` arbitrarily
close to `0`. -/
theorem ae_frequently_pairing_pos {μ : Measure (BouRabeeGwynne.BrownianPath 2)}
    (hμ : BouRabeeGwynne.IsStandardBrownianLaw μ) {c : ℂ} (hc : c ≠ 0) :
    ∀ᵐ ω ∂μ, ∃ᶠ s in 𝓝[>] (0 : ℝ≥0),
      0 < LatticeProb.PlanarBrownian.pairing c (complexCoord ω s) := by
  have : IsProbabilityMeasure μ := hμ.1
  exact LatticeProb.PlanarBrownian.ae_frequently_pos_of_indepFun_planar
    (isPlanarBrownian_complexCoord hμ) aemeasurable_const (indepFun_const_left c _)
    (Eventually.of_forall fun _ => hc)

/-- The paths whose pairing with `c` is positive at rational times arbitrarily close to `0`. -/
def ratPositiveSet (c : ℂ) : Set (BouRabeeGwynne.BrownianPath 2) :=
  ⋂ m : ℕ, ⋃ q : {q : ℚ // 0 < q ∧ (q : ℝ) < 1 / ((m : ℝ) + 1)},
    {η | 0 < LatticeProb.PlanarBrownian.pairing c (complexCoord η (Real.toNNReal q))}

theorem measurableSet_ratPositiveSet (c : ℂ) : MeasurableSet (ratPositiveSet c) := by
  have hC : ∀ t : ℝ≥0, Measurable fun η : BouRabeeGwynne.BrownianPath 2 =>
      LatticeProb.PlanarBrownian.pairing c (complexCoord η t) := by
    intro t
    have h0 : Continuous fun η : BouRabeeGwynne.BrownianPath 2 => η t 0 :=
      (PiLp.continuous_apply 2 _ 0).comp (continuous_eval_const t)
    have h1 : Continuous fun η : BouRabeeGwynne.BrownianPath 2 => η t 1 :=
      (PiLp.continuous_apply 2 _ 1).comp (continuous_eval_const t)
    exact ((continuous_const.mul h0).add (continuous_const.mul h1)).measurable
  exact MeasurableSet.iInter fun m => MeasurableSet.iUnion fun q =>
    measurableSet_lt measurable_const (hC _)

theorem mem_ratPositiveSet_of_frequently {c : ℂ} {η : BouRabeeGwynne.BrownianPath 2}
    (h : ∃ᶠ s in 𝓝[>] (0 : ℝ≥0),
      0 < LatticeProb.PlanarBrownian.pairing c (complexCoord η s)) :
    η ∈ ratPositiveSet c := by
  have hO : IsOpen {w : ℂ | 0 < LatticeProb.PlanarBrownian.pairing c w} := by
    refine isOpen_lt continuous_const ?_
    unfold LatticeProb.PlanarBrownian.pairing
    exact (continuous_const.mul Complex.continuous_re).add
      (continuous_const.mul Complex.continuous_im)
  refine mem_iInter.2 fun m => ?_
  obtain ⟨q, hq0, hqm, hpos⟩ :=
    exists_rat_of_frequently (continuous_complexCoord η) hO (τ := 0) h m
  rw [zero_add] at hpos
  exact mem_iUnion.2 ⟨⟨q, hq0, hqm⟩, hpos⟩

/-- **Strong Markov restart**: under a standard Brownian law, for an almost surely finite stopping
time `τ` of the natural filtration and `c ≠ 0`, almost surely the restarted path
`s ↦ ω (τ + s) - ω τ` has positive pairing with `c` at rational times arbitrarily close to `0`. -/
theorem ae_shift_mem_ratPositiveSet {μ : Measure (BouRabeeGwynne.BrownianPath 2)}
    (hμ : BouRabeeGwynne.IsStandardBrownianLaw μ) {τ : BouRabeeGwynne.BrownianPath 2 → ℝ≥0∞}
    (hτ : IsStoppingTime (BouRabeeGwynne.brownianNaturalFiltration 2) τ)
    (hfin : ∀ᵐ ω ∂μ, τ ω ≠ ∞) {c : ℂ} (hc : c ≠ 0) :
    ∀ᵐ ω ∂μ, BouRabeeGwynne.shiftedBrownianPath (τ ω).toNNReal ω ∈ ratPositiveSet c := by
  have : IsProbabilityMeasure μ := hμ.1
  have hmap := BouRabeeGwynne.standardBrownianLaw_aeFiniteStopping_map_restrict hμ hτ hfin
    (A := univ) MeasurableSet.univ
  rw [Measure.restrict_univ, measure_univ, one_smul] at hmap
  have hm : Measurable fun ω => BouRabeeGwynne.shiftedBrownianPath (τ ω).toNNReal ω :=
    BouRabeeGwynne.measurable_variable_shiftedBrownianPath
      (ENNReal.measurable_toNNReal.comp hτ.measurable')
  have h0 : ∀ᵐ η ∂μ, η ∈ ratPositiveSet c :=
    (ae_frequently_pairing_pos hμ hc).mono fun η hη => mem_ratPositiveSet_of_frequently hη
  rw [← hmap] at h0
  exact ae_of_ae_map hm.aemeasurable h0

/-! ### The linear image of the restarted path -/

/-- The direction `vᵀ A`, as a complex number. -/
def dirC (A : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ) : ℂ :=
  ⟨Matrix.vecMul v A 0, Matrix.vecMul v A 1⟩

theorem dirC_ne_zero (target : AnisotropicBrownianTarget) {v : Fin 2 → ℝ} (hv : v ≠ 0) :
    dirC target.factor v ≠ 0 := by
  intro h
  have h0 : Matrix.vecMul v target.factor 0 = 0 := congrArg Complex.re h
  have h1 : Matrix.vecMul v target.factor 1 = 0 := congrArg Complex.im h
  have hz : Matrix.vecMul v target.factor = 0 := by
    funext i
    fin_cases i
    · exact h0
    · exact h1
  exact (isUnit_iff_ne_zero.mp
    (LatticeProb.UnboundedRayCurveSpace.isUnit_det_brownianFactor target))
    (Matrix.exists_vecMul_eq_zero_iff.mp ⟨v, hv, hz⟩)

/-- The pairing of `vᵀ A` with the restarted path is the pairing of `v` with the increment of the
linear image `A ω` of the path, shifted to start at `z`. -/
theorem pairing_dirC_shiftedBrownianPath (A : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ)
    (z : Plane) (ω : BouRabeeGwynne.BrownianPath 2) (τ s : ℝ≥0) :
    LatticeProb.PlanarBrownian.pairing (dirC A v)
        (complexCoord (BouRabeeGwynne.shiftedBrownianPath τ ω) s) =
      ∑ i, v i * ((z + linearImageBrownianPath A ω (τ + s)) i -
        (z + linearImageBrownianPath A ω τ) i) := by
  simp only [LatticeProb.PlanarBrownian.pairing, dirC, complexCoord,
    BouRabeeGwynne.shiftedBrownianPath, ContinuousMap.coe_mk, PiLp.sub_apply, PiLp.add_apply,
    linearImageBrownianPath_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  ring

/-! ### Regular exit -/

/-- The paths `ω` such that `z + ω` visits the open exterior of `U` at the times `τ + q`, for
rational `q > 0` arbitrarily close to `0`, where `τ` is the exit time of `z + ω` from `U`. -/
def regularExitSet (U : Set Plane) (z : Plane) : Set (BouRabeeGwynne.BrownianPath 2) :=
  ⋂ m : ℕ, ⋃ q : {q : ℚ // 0 < q ∧ (q : ℝ) < 1 / ((m : ℝ) + 1)},
    {ω | z + ω ((BouRabeeGwynne.continuousExitTime U z ω).toNNReal + Real.toNNReal q) ∉
      closure U}

theorem measurableSet_regularExitSet {U : Set Plane} (hU : IsOpen U) (z : Plane) :
    MeasurableSet (regularExitSet U z) := by
  have hT : Measurable fun ω : BouRabeeGwynne.BrownianPath 2 =>
      (BouRabeeGwynne.continuousExitTime U z ω).toNNReal :=
    ENNReal.measurable_toNNReal.comp (BouRabeeGwynne.measurable_continuousExitTime hU z)
  have heval : Measurable (fun q : BouRabeeGwynne.BrownianPath 2 × ℝ≥0 => q.1 q.2) := by
    fun_prop
  have hg : ∀ c : ℝ≥0, Measurable fun ω : BouRabeeGwynne.BrownianPath 2 =>
      z + ω ((BouRabeeGwynne.continuousExitTime U z ω).toNNReal + c) := fun c =>
    measurable_const.add (heval.comp (measurable_id.prodMk (hT.add_const c)))
  exact MeasurableSet.iInter fun m => MeasurableSet.iUnion fun q =>
    hg _ isClosed_closure.measurableSet.compl

theorem frequently_of_mem_regularExitSet {U : Set Plane} {z : Plane}
    {ω : BouRabeeGwynne.BrownianPath 2} (h : ω ∈ regularExitSet U z) :
    ∃ᶠ t in 𝓝[>] (BouRabeeGwynne.continuousExitTime U z ω).toNNReal, z + ω t ∉ closure U := by
  rw [Filter.frequently_iff]
  intro S hS
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hS
  have hu' : (0 : ℝ) < u - (BouRabeeGwynne.continuousExitTime U z ω).toNNReal :=
    sub_pos.2 (NNReal.coe_lt_coe.2 hu)
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hu'
  obtain ⟨⟨q, hq0, hqm⟩, hout⟩ := mem_iUnion.1 (mem_iInter.1 h m)
  refine ⟨_, hsub ⟨lt_add_of_pos_right _ (Real.toNNReal_pos.2 (Rat.cast_pos.2 hq0)), ?_⟩, hout⟩
  rw [← NNReal.coe_lt_coe, NNReal.coe_add, Real.coe_toNNReal _ (Rat.cast_nonneg.2 hq0.le)]
  linarith

/-- **Regular exit of Brownian motion from a set with exterior normals**, and hence almost sure
joint continuity of the exit point (written proof of the continuity of the exit point for
arXiv:1807.07515, Theorem 3.10 and Lemma 3.14). Let `U` be a bounded open set such that every
boundary point `p` has an exterior open half-space `{y | ∑ i, n j i (y i - p i) > 0}`, disjoint
from `closure U`, for a direction `n j ≠ 0` from a countable list. Then for every start `z`,
almost every path of the Brownian motion of `target` is a point of joint continuity of the exit
point `exitPointFrom U`. -/
theorem exitPointContinuousAt_of_exteriorNormals (target : AnisotropicBrownianTarget)
    {U : Set Plane} (hU : IsOpen U) (hUb : Bornology.IsBounded U) {ι : Type*} [Countable ι]
    (n : ι → Fin 2 → ℝ) (hn : ∀ j, n j ≠ 0)
    (hface : ∀ p ∈ frontier U, ∃ j, ∀ y : Plane, 0 < ∑ i, n j i * (y i - p i) → y ∉ closure U)
    (z : Plane) : ExitPointContinuousAt target U z := by
  have hμ := target.isStandard
  have : IsProbabilityMeasure (target.standardLaw : Measure (BouRabeeGwynne.BrownianPath 2)) :=
    hμ.1
  let L : Plane → Plane := fun x => WithLp.toLp 2 (Matrix.mulVec target.factor fun j => x j)
  have hL : Continuous L := by fun_prop
  let U' : Set Plane := (fun x => z + L x) ⁻¹' U
  have hU' : IsOpen U' := hU.preimage (continuous_const.add hL)
  have hexit : ∀ ω : BouRabeeGwynne.BrownianPath 2,
      BouRabeeGwynne.continuousExitTime U z (linearImageBrownianPath target.factor ω) =
        BouRabeeGwynne.continuousExitTime U' 0 ω :=
    fun ω => continuousExitTime_congr fun t => by rw [zero_add]; exact Iff.rfl
  -- the exit time is almost surely finite, since the paths are unbounded
  have hfin : ∀ᵐ ω ∂(target.standardLaw : Measure (BouRabeeGwynne.BrownianPath 2)),
      BouRabeeGwynne.continuousExitTime U' 0 ω ≠ ∞ := by
    have h := LatticeProb.UnboundedRayCurveSpace.ae_unbounded_range_anisotropicBrownian target
    rw [AnisotropicBrownianTarget.pathLaw, anisotropicBrownianLaw,
      ProbabilityMeasure.toMeasure_map] at h
    filter_upwards [ae_of_ae_map (measurable_linearImageBrownianPath target.factor).aemeasurable h]
      with ω hω
    rw [← hexit]
    intro htop
    apply hω
    obtain ⟨R, hR⟩ := hUb.subset_closedBall 0
    refine (Metric.isBounded_closedBall (x := -z) (r := R)).subset ?_
    rintro _ ⟨t, rfl⟩
    have hin : z + linearImageBrownianPath target.factor ω t ∈ U :=
      BouRabeeGwynne.mem_of_lt_continuousExitTime (by rw [htop]; exact ENNReal.coe_lt_top)
    have h2 := hR hin
    rw [mem_closedBall_zero_iff] at h2
    rw [Metric.mem_closedBall, dist_eq_norm, sub_neg_eq_add, add_comm]
    exact h2
  -- strong Markov restart at the exit time, in each of the countably many directions
  have hτ := BouRabeeGwynne.isStoppingTime_continuousExitTime hU' (0 : Plane)
  have hshift : ∀ᵐ ω ∂(target.standardLaw : Measure (BouRabeeGwynne.BrownianPath 2)), ∀ j,
      BouRabeeGwynne.shiftedBrownianPath (BouRabeeGwynne.continuousExitTime U' 0 ω).toNNReal ω ∈
        ratPositiveSet (dirC target.factor (n j)) :=
    ae_all_iff.2 fun j => ae_shift_mem_ratPositiveSet hμ hτ hfin (dirC_ne_zero target (hn j))
  -- the regular exit of the linear image of the path
  have hgood : ∀ᵐ ω ∂(target.standardLaw : Measure (BouRabeeGwynne.BrownianPath 2)),
      linearImageBrownianPath target.factor ω ∈ regularExitSet U z := by
    filter_upwards [hfin, hshift] with ω hω hsh
    have hT : BouRabeeGwynne.continuousExitTime U z
        (linearImageBrownianPath target.factor ω) ≠ ∞ := by
      rw [hexit]; exact hω
    have hpU := BouRabeeGwynne.continuousExitTime_not_mem hU hT
    refine mem_iInter.2 fun m => ?_
    by_cases hp : z + linearImageBrownianPath target.factor ω
        (BouRabeeGwynne.continuousExitTime U z
          (linearImageBrownianPath target.factor ω)).toNNReal ∈ closure U
    · obtain ⟨j, hj⟩ := hface _ (by rw [hU.frontier_eq]; exact ⟨hp, hpU⟩)
      have hs := hsh j
      rw [← hexit] at hs
      obtain ⟨⟨q, hq0, hqm⟩, hpos⟩ := mem_iUnion.1 (mem_iInter.1 hs m)
      have hpos' : 0 < LatticeProb.PlanarBrownian.pairing (dirC target.factor (n j))
          (complexCoord (BouRabeeGwynne.shiftedBrownianPath (BouRabeeGwynne.continuousExitTime U z
            (linearImageBrownianPath target.factor ω)).toNNReal ω) (Real.toNNReal q)) := hpos
      rw [pairing_dirC_shiftedBrownianPath target.factor (n j) z] at hpos'
      exact mem_iUnion.2 ⟨⟨q, hq0, hqm⟩, hj _ hpos'⟩
    · have hev : ∀ᶠ t in 𝓝[>] (BouRabeeGwynne.continuousExitTime U z
          (linearImageBrownianPath target.factor ω)).toNNReal,
          z + linearImageBrownianPath target.factor ω t ∈ (closure U)ᶜ :=
        nhdsWithin_le_nhds ((continuous_const.add
          (linearImageBrownianPath target.factor ω).continuous).continuousAt.preimage_mem_nhds
            (isClosed_closure.isOpen_compl.mem_nhds hp))
      obtain ⟨q, hq0, hqm, hout⟩ := exists_rat_of_frequently
        (continuous_const.add (linearImageBrownianPath target.factor ω).continuous)
        isClosed_closure.isOpen_compl hev.frequently m
      exact mem_iUnion.2 ⟨⟨q, hq0, hqm⟩, hout⟩
  -- transfer to the law of the linear image
  unfold ExitPointContinuousAt
  rw [AnisotropicBrownianTarget.pathLaw, anisotropicBrownianLaw, ProbabilityMeasure.toMeasure_map]
  filter_upwards [(ae_map_iff (measurable_linearImageBrownianPath target.factor).aemeasurable
    (p := fun ω' => ω' ∈ regularExitSet U z) (measurableSet_regularExitSet hU z)).2 hgood]
    with ω' hω'
  exact continuousAt_exitPointFrom_of_frequently hU (frequently_of_mem_regularExitSet hω')

/-! ### The open parent block `(-1, 2)²` -/

open LatticeProb.CellConfigCappedSquare in
theorem planeCoord_apply_zero (w : ℂ) : planeCoord w 0 = w.re := by
  show (Complex.orthonormalBasisOneI.repr w).ofLp 0 = w.re
  rw [Complex.orthonormalBasisOneI_repr_apply]
  rfl

open LatticeProb.CellConfigCappedSquare in
theorem planeCoord_apply_one (w : ℂ) : planeCoord w 1 = w.im := by
  show (Complex.orthonormalBasisOneI.repr w).ofLp 1 = w.im
  rw [Complex.orthonormalBasisOneI_repr_apply]
  rfl

open LatticeProb.CellConfigCappedSquare in
theorem mem_unitOpenParentBlock_iff (x : Plane) :
    x ∈ unitOpenParentBlock ↔ -1 < x 0 ∧ x 0 < 2 ∧ -1 < x 1 ∧ x 1 < 2 := by
  have h0 : x 0 = (planeCoord.symm x).re := by
    rw [← planeCoord_apply_zero, LinearIsometryEquiv.apply_symm_apply]
  have h1 : x 1 = (planeCoord.symm x).im := by
    rw [← planeCoord_apply_one, LinearIsometryEquiv.apply_symm_apply]
  rw [unitOpenParentBlock, openParentBlock, mem_planeCoord_image_iff, mem_ofPred_eq, h0, h1]
  constructor <;> rintro ⟨a, b, c, d⟩ <;>
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem closure_unitOpenParentBlock_subset :
    closure unitOpenParentBlock ⊆ {x : Plane | -1 ≤ x 0 ∧ x 0 ≤ 2 ∧ -1 ≤ x 1 ∧ x 1 ≤ 2} := by
  have c0 : Continuous fun x : Plane => x 0 := PiLp.continuous_apply 2 _ 0
  have c1 : Continuous fun x : Plane => x 1 := PiLp.continuous_apply 2 _ 1
  refine closure_minimal (fun x hx => ?_) ((isClosed_le continuous_const c0).inter
    ((isClosed_le c0 continuous_const).inter
      ((isClosed_le continuous_const c1).inter (isClosed_le c1 continuous_const))))
  obtain ⟨a, b, c, d⟩ := (mem_unitOpenParentBlock_iff x).1 hx
  exact ⟨a.le, b.le, c.le, d.le⟩

/-- The four exterior normals `e₁, -e₁, e₂, -e₂` of the open parent block `(-1, 2)²`. -/
def unitBlockNormal : Fin 4 → Fin 2 → ℝ := ![![1, 0], ![-1, 0], ![0, 1], ![0, -1]]

theorem unitBlockNormal_ne_zero (j : Fin 4) : unitBlockNormal j ≠ 0 := by
  intro h
  fin_cases j
  · have := congrFun h 0; simp [unitBlockNormal] at this
  · have := congrFun h 0; simp [unitBlockNormal] at this
  · have := congrFun h 1; simp [unitBlockNormal] at this
  · have := congrFun h 1; simp [unitBlockNormal] at this

theorem exteriorNormal_unitOpenParentBlock :
    ∀ p ∈ frontier unitOpenParentBlock, ∃ j, ∀ y : Plane,
      0 < ∑ i, unitBlockNormal j i * (y i - p i) → y ∉ closure unitOpenParentBlock := by
  intro p hp
  rw [isOpen_unitOpenParentBlock.frontier_eq] at hp
  have hpU := hp.2
  rw [mem_unitOpenParentBlock_iff] at hpU
  rcases le_or_gt (p 0) (-1) with h0 | h0
  · refine ⟨1, fun y hy hyc => ?_⟩
    have hy' : y 0 < p 0 := by simpa [unitBlockNormal, Fin.sum_univ_two] using hy
    have := (closure_unitOpenParentBlock_subset hyc).1
    linarith
  rcases le_or_gt 2 (p 0) with h0' | h0'
  · refine ⟨0, fun y hy hyc => ?_⟩
    have hy' : p 0 < y 0 := by simpa [unitBlockNormal, Fin.sum_univ_two] using hy
    have := (closure_unitOpenParentBlock_subset hyc).2.1
    linarith
  rcases le_or_gt (p 1) (-1) with h1 | h1
  · refine ⟨3, fun y hy hyc => ?_⟩
    have hy' : y 1 < p 1 := by simpa [unitBlockNormal, Fin.sum_univ_two] using hy
    have := (closure_unitOpenParentBlock_subset hyc).2.2.1
    linarith
  rcases le_or_gt 2 (p 1) with h1' | h1'
  · refine ⟨2, fun y hy hyc => ?_⟩
    have hy' : p 1 < y 1 := by simpa [unitBlockNormal, Fin.sum_univ_two] using hy
    have := (closure_unitOpenParentBlock_subset hyc).2.2.2
    linarith
  exact absurd ⟨h0, h0', h1, h1'⟩ hpU

/-- **Continuity of the Brownian exit point from the open parent block** `(-1, 2)²`, from every
start. -/
theorem exitPointContinuousAt_unitOpenParentBlock (target : AnisotropicBrownianTarget)
    (z : Plane) : ExitPointContinuousAt target unitOpenParentBlock z :=
  exitPointContinuousAt_of_exteriorNormals target isOpen_unitOpenParentBlock
    (isBounded_openParentBlock 0 0 1) unitBlockNormal unitBlockNormal_ne_zero
    exteriorNormal_unitOpenParentBlock z

/-- The hypothesis `hcont` of `lemma3_14_lexMin` holds for every Brownian target. -/
theorem exitPointContinuousAt_unitSquareStarts (target : AnisotropicBrownianTarget) :
    ∀ z ∈ unitSquareStarts, ExitPointContinuousAt target unitOpenParentBlock z :=
  fun z _ => exitPointContinuousAt_unitOpenParentBlock target z

end

end ReflectedGMS.GMS
