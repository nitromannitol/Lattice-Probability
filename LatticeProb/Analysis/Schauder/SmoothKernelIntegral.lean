import LatticeProb.Analysis.HessianAndViscosityEstimates.PoissonBallIntegral

/-!
# Differentiating smooth kernels over compact parameter spaces

A smooth kernel on an open neighborhood of the spatial points and the
compact parameter image can be differentiated under a finite integral.
-/

namespace LatticeProb.Analysis.Schauder

open Set Filter MeasureTheory
open scoped Topology

variable {E V F α : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [TopologicalSpace α] [CompactSpace α] [MeasurableSpace α] [OpensMeasurableSpace α]

omit [FiniteDimensional ℝ E] [CompleteSpace F] in
/-- The spatial derivative of a smooth kernel is smooth in both parameters. -/
theorem contDiffOn_fderiv_kernel {W : Set (E × V)} (hW : IsOpen W)
    {K : E × V → F} (hK : ContDiffOn ℝ (⊤ : ℕ∞) K W) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p : E × V => fderiv ℝ (fun y => K (y, p.2)) p.1) W := by
  intro p hp
  apply ContDiffAt.contDiffWithinAt
  have hswap : ContDiffAt ℝ (⊤ : ℕ∞) (fun q : (E × V) × E => (q.2, q.1.2)) (p, p.1) :=
    contDiffAt_snd.prodMk contDiffAt_fst.snd
  have hk : ContDiffAt ℝ (⊤ : ℕ∞)
      (Function.uncurry fun (q : E × V) (y : E) => K (y, q.2)) (p, p.1) :=
    (hK.contDiffAt (hW.mem_nhds hp)).comp (p, p.1) hswap
  exact hk.fderiv contDiffAt_fst (by simp)

omit [FiniteDimensional ℝ E] in
/-- Spatial derivatives of a smooth kernel are jointly smooth in both parameters. -/
theorem contDiffOn_iteratedFDeriv_kernel {W : Set (E × V)} (hW : IsOpen W)
    {K : E × V → ℝ} (hK : ContDiffOn ℝ (⊤ : ℕ∞) K W) (k : ℕ) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : E × V => iteratedFDeriv ℝ k (fun x => K (x, p.2)) p.1) W := by
  induction k with
  | zero =>
    simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply]
    exact ((continuousMultilinearCurryFin0 ℝ E ℝ).symm : ℝ →L[ℝ] E [×0]→L[ℝ] ℝ).contDiff
      |>.comp_contDiffOn hK
  | succ k ih =>
    simp only [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply]
    exact ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => E) ℝ).symm :
      ((E →L[ℝ] E [×k]→L[ℝ] ℝ) →L[ℝ] E [×(k + 1)]→L[ℝ] ℝ)).contDiff.comp_contDiffOn
        (contDiffOn_fderiv_kernel hW ih)

omit [CompleteSpace F] in
/-- Differentiate a compactly parametrized smooth kernel under the integral. -/
theorem hasFDerivAt_integral_smul_kernel {ν : Measure α} [IsFiniteMeasure ν]
    {W : Set (E × V)} (hW : IsOpen W)
    {K : E × V → F} (hK : ContDiffOn ℝ (⊤ : ℕ∞) K W)
    {U : Set E} (hU : IsOpen U) {ι : α → V} (hι : Continuous ι)
    (hUW : ∀ x ∈ U, ∀ a, (x, ι a) ∈ W)
    {g : α → ℝ} (hg : Continuous g) {x : E} (hx : x ∈ U) :
    HasFDerivAt (fun y => ∫ a, g a • K (y, ι a) ∂ν)
      (∫ a, g a • fderiv ℝ (fun y => K (y, ι a)) x ∂ν) x := by
  let D (p : E × V) := fderiv ℝ (fun y => K (y, p.2)) p.1
  have hDc : ContinuousOn D W := (contDiffOn_fderiv_kernel hW hK).continuousOn
  have hc (y : E) (hy : y ∈ U) : Continuous (fun a => g a • K (y, ι a)) :=
    hg.smul (hK.continuousOn.comp_continuous (continuous_const.prodMk hι) (hUW y hy))
  have hdc (y : E) (hy : y ∈ U) : Continuous (fun a => g a • D (y, ι a)) :=
    hg.smul (hDc.comp_continuous (continuous_const.prodMk hι) (hUW y hy))
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hx)
  let B := Metric.closedBall x (r / 2)
  have hBU : B ⊆ U := (Metric.closedBall_subset_ball (half_lt_self hr)).trans hrU
  obtain ⟨M, hM⟩ := LatticeProb.Ishii.exists_norm_le_of_continuousOn hDc hι
    (isCompact_closedBall x (r / 2)) (fun y hy => hUW y (hBU hy))
  obtain ⟨G, hG⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuousOn
  have hbound : ∀ a y, y ∈ B → ‖g a • D (y, ι a)‖ ≤ G * M :=
    fun a y hy => LatticeProb.Ishii.norm_smul_le_mul_of_le (hG a (mem_univ a)) (hM y hy a)
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (bound := fun _ => G * M)
    (F := fun y a => g a • K (y, ι a)) (F' := fun y a => g a • D (y, ι a))
    (Metric.ball_mem_nhds x (half_pos hr)) ?_ ((hc x hx).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (hdc x hx).aestronglyMeasurable_of_compactSpace ?_ (integrable_const _) ?_
  · have h : ∀ᶠ y in 𝓝 x, y ∈ U := hU.mem_nhds hx
    exact h.mono fun y hy => (hc y hy).aestronglyMeasurable_of_compactSpace
  · exact ae_of_all _ fun a y hy => hbound a y (Metric.ball_subset_closedBall hy)
  · apply ae_of_all
    intro a y hy
    have hyU := hBU (Metric.ball_subset_closedBall hy)
    have hh : ContDiffAt ℝ (⊤ : ℕ∞) (fun z => K (z, ι a)) y :=
      (hK.contDiffAt (hW.mem_nhds (hUW y hyU a))).comp y (contDiffAt_id.prodMk contDiffAt_const)
    exact (hh.differentiableAt (by simp)).hasFDerivAt.const_smul _

/-- Every iterated spatial derivative of a scalar kernel integral is the
integral of the corresponding derivative of the kernel. -/
theorem iteratedFDeriv_integral_smul_kernel {ν : Measure α} [IsFiniteMeasure ν]
    {W : Set (E × V)} (hW : IsOpen W)
    {K : E × V → ℝ} (hK : ContDiffOn ℝ (⊤ : ℕ∞) K W)
    {U : Set E} (hU : IsOpen U) {ι : α → V} (hι : Continuous ι)
    (hUW : ∀ x ∈ U, ∀ a, (x, ι a) ∈ W) {g : α → ℝ} (hg : Continuous g) (k : ℕ)
    {x : E} (hx : x ∈ U) :
    iteratedFDeriv ℝ k (fun y => ∫ a, g a • K (y, ι a) ∂ν) x =
      ∫ a, g a • iteratedFDeriv ℝ k (fun y => K (y, ι a)) x ∂ν := by
  let K' (l : ℕ) (p : E × V) := iteratedFDeriv ℝ l (fun y => K (y, p.2)) p.1
  let u (y : E) := ∫ a, g a • K (y, ι a) ∂ν
  have hs (l : ℕ) : ContDiffOn ℝ (⊤ : ℕ∞) (K' l) W :=
    contDiffOn_iteratedFDeriv_kernel hW hK l
  induction k generalizing x with
  | zero =>
    let C := (continuousMultilinearCurryFin0 ℝ E ℝ).symm
    rw [iteratedFDeriv_zero_eq_comp, Function.comp_apply]
    change C.toLinearIsometry (∫ a, g a • K (x, ι a) ∂ν) = _
    rw [← C.toLinearIsometry.integral_comp_comm (μ := ν) (fun a => g a • K (x, ι a))]
    apply integral_congr_ae
    filter_upwards with a
    simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply, map_smul]
    rfl
  | succ l ih =>
    have he : iteratedFDeriv ℝ l u =ᶠ[𝓝 x] fun y => ∫ a, g a • K' l (y, ι a) ∂ν :=
      (show ∀ᶠ y in 𝓝 x, y ∈ U from hU.mem_nhds hx).mono fun y hy => ih hy
    have hdiff := hasFDerivAt_integral_smul_kernel (ν := ν) hW (hs l) hU hι hUW hg hx
    rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, he.fderiv_eq, hdiff.fderiv]
    let G (a : α) := g a • fderiv ℝ (fun y => K' l (y, ι a)) x
    let H (a : α) := g a • K' (l + 1) (x, ι a)
    have hG : Continuous G := hg.smul
      ((contDiffOn_fderiv_kernel hW (hs l)).continuousOn.comp_continuous
        (continuous_const.prodMk hι) (hUW x hx))
    have hH : Continuous H := hg.smul
      ((hs (l + 1)).continuousOn.comp_continuous (continuous_const.prodMk hι) (hUW x hx))
    apply ContinuousMultilinearMap.ext
    intro m
    change (∫ a, G a ∂ν) (m 0) (Fin.tail m) = (∫ a, H a ∂ν) m
    have hGm : Continuous (fun a => G a (m 0)) :=
      (ContinuousLinearMap.apply ℝ (E [×l]→L[ℝ] ℝ) (m 0)).continuous.comp hG
    rw [ContinuousLinearMap.integral_apply
      (hG.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
      ContinuousMultilinearMap.integral_apply
        (hGm.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
      ContinuousMultilinearMap.integral_apply
        (hH.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    apply integral_congr_ae
    filter_upwards with a
    simp only [G, H, K', iteratedFDeriv_succ_apply_left, smul_apply]

/-- The compactly parametrized integral of a smooth scalar kernel is smooth. -/
theorem contDiffOn_integral_smul_kernel {ν : Measure α} [IsFiniteMeasure ν]
    {W : Set (E × V)} (hW : IsOpen W)
    {K : E × V → ℝ} (hK : ContDiffOn ℝ (⊤ : ℕ∞) K W)
    {U : Set E} (hU : IsOpen U) {ι : α → V} (hι : Continuous ι)
    (hUW : ∀ x ∈ U, ∀ a, (x, ι a) ∈ W) {g : α → ℝ} (hg : Continuous g) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun y => ∫ a, g a • K (y, ι a) ∂ν) U := by
  let u (y : E) := ∫ a, g a • K (y, ι a) ∂ν
  have hD (k : ℕ) : DifferentiableOn ℝ (iteratedFDerivWithin ℝ k u U) U := by
    intro y hy
    let K' (p : E × V) := iteratedFDeriv ℝ k (fun x => K (x, p.2)) p.1
    have hk := contDiffOn_iteratedFDeriv_kernel hW hK k
    have he : iteratedFDerivWithin ℝ k u U =ᶠ[𝓝 y] fun x => ∫ a, g a • K' (x, ι a) ∂ν :=
      (show ∀ᶠ x in 𝓝 y, x ∈ U from hU.mem_nhds hy).mono fun x hx => by
        rw [iteratedFDerivWithin_of_isOpen k hU hx]
        exact iteratedFDeriv_integral_smul_kernel (ν := ν) hW hK hU hι hUW hg k hx
    have han := hasFDerivAt_integral_smul_kernel (ν := ν) hW hk hU hι hUW hg hy
    exact (han.congr_of_eventuallyEq he).differentiableAt.differentiableWithinAt
  exact (contDiffOn_iff_continuousOn_differentiableOn hU.uniqueDiffOn).mpr
    ⟨fun k _ => (hD k).continuousOn, fun k _ => hD k⟩

end LatticeProb.Analysis.Schauder
