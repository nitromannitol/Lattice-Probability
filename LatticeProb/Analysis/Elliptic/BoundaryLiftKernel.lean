import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Scaled boundary lift kernel

A compactly supported profile produces a homogeneous kernel on the positive half-space.
-/

open Filter Set Topology
open scoped ContDiff BigOperators

namespace LatticeProb.Elliptic

/-- A scaled profile for lifting a normal second derivative. -/
noncomputable def boundaryLiftKernel {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (η : V → ℝ) (p : ℝ × V) : ℝ :=
  p.1 ^ (2 - (Module.finrank ℝ V : ℝ)) / 2 * η (p.1⁻¹ • p.2)

/-- The kernel is smooth on the positive half-space. -/
theorem contDiffOn_boundaryLiftKernel {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {η : V → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η) :
    ContDiffOn ℝ (⊤ : ℕ∞) (boundaryLiftKernel η) {p : ℝ × V | 0 < p.1} := by
  have hp : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × V => p.1 ^ (2 - (Module.finrank ℝ V : ℝ)))
      {p | 0 < p.1} := contDiff_fst.contDiffOn.rpow_const_of_ne (fun _ hp => ne_of_gt hp)
  have hi : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × V => p.1⁻¹) {p | 0 < p.1} :=
    contDiff_fst.contDiffOn.inv (fun _ hp => ne_of_gt hp)
  have harg : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × V => p.1⁻¹ • p.2) {p | 0 < p.1} :=
    hi.smul contDiff_snd.contDiffOn
  exact (hp.div_const 2).mul (hη.comp_contDiffOn harg)

/-- Positive isotropic dilation makes the kernel homogeneous of degree `2 - finrank`. -/
theorem boundaryLiftKernel_smul {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (η : V → ℝ) {a : ℝ} (ha : 0 < a) {p : ℝ × V} (hp : 0 < p.1) :
    boundaryLiftKernel η (a • p) =
      a ^ (2 - (Module.finrank ℝ V : ℝ)) * boundaryLiftKernel η p := by
  simp only [boundaryLiftKernel, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  rw [Real.mul_rpow ha.le hp.le]
  simp only [mul_inv_rev, smul_smul, mul_assoc, inv_mul_cancel₀ ha.ne', mul_one]
  ring

private theorem boundaryLiftKernel_eq_zero_of_lt_norm {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {η : V → ℝ}
    (hSupport : tsupport η ⊆ Metric.closedBall (0 : V) 1)
    {p : ℝ × V} (hp : 0 < p.1) (hcone : p.1 < ‖p.2‖) :
    boundaryLiftKernel η p = 0 := by
  have hn : 1 < ‖p.1⁻¹ • p.2‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp), inv_mul_eq_div,
      one_lt_div hp]
    exact hcone
  have hnot : p.1⁻¹ • p.2 ∉ tsupport η := by
    intro h
    have hb := hSupport h
    rw [Metric.mem_closedBall, dist_zero_right] at hb
    linarith
  have he : η (p.1⁻¹ • p.2) = 0 := image_eq_zero_of_notMem_tsupport hnot
  simp [boundaryLiftKernel, he]

/-- Outside the supporting cone every derivative of the kernel vanishes. -/
theorem iteratedFDeriv_boundaryLiftKernel_eq_zero_of_lt_norm {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {η : V → ℝ}
    (hSupport : tsupport η ⊆ Metric.closedBall (0 : V) 1) (k : ℕ)
    {s : ℝ} (hs : 0 < s) {x : V} (hx : s < ‖x‖) :
    iteratedFDeriv ℝ k (boundaryLiftKernel η) (s, x) = 0 := by
  have hopen : IsOpen {p : ℝ × V | 0 < p.1 ∧ p.1 < ‖p.2‖} :=
    (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_fst continuous_snd.norm)
  have heq : boundaryLiftKernel η =ᶠ[𝓝 (s, x)] (fun _ => 0) := by
    filter_upwards [hopen.mem_nhds ⟨hs, hx⟩] with p hp
    exact boundaryLiftKernel_eq_zero_of_lt_norm hSupport hp.1 hp.2
  have h := (heq.iteratedFDeriv ℝ k).self_of_nhds
  simpa only [iteratedFDeriv_fun_zero, Pi.zero_apply] using h


private theorem norm_iteratedFDeriv_boundaryLiftKernel_scale {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {η : V → ℝ}
    (hη : ContDiff ℝ (⊤ : ℕ∞) η) (k : ℕ) {s : ℝ} (hs : 0 < s)
    {p : ℝ × V} (hp : 0 < p.1) :
    ‖iteratedFDeriv ℝ k (boundaryLiftKernel η) p‖ ≤
      s ^ (2 - (Module.finrank ℝ V : ℝ) - (k : ℝ)) *
        ‖iteratedFDeriv ℝ k (boundaryLiftKernel η) (s⁻¹ • p)‖ := by
  let U : Set (ℝ × V) := {q | 0 < q.1}
  let f := boundaryLiftKernel η
  let A : (ℝ × V) →L[ℝ] (ℝ × V) := s⁻¹ • ContinuousLinearMap.id ℝ (ℝ × V)
  let α : ℝ := 2 - (Module.finrank ℝ V : ℝ)
  have hU : IsOpen U := isOpen_lt continuous_const continuous_fst
  have hAU : IsOpen (A ⁻¹' U) := hU.preimage A.continuous
  have hpA : A p ∈ U := by
    change 0 < s⁻¹ * p.1
    positivity
  have hf : ContDiffOn ℝ (⊤ : ℕ∞) f U := contDiffOn_boundaryLiftKernel hη
  have hcomp : ContDiffAt ℝ (k : ℕ∞) (f ∘ A) p :=
    ((hf.comp_continuousLinearMap A).contDiffAt (hAU.mem_nhds hpA)).of_le (by simp)
  have heq : f =ᶠ[𝓝 p] (fun q => (s ^ α) • (f ∘ A) q) := by
    filter_upwards [hU.mem_nhds hp] with q hq
    have h := boundaryLiftKernel_smul η (inv_pos.mpr hs) hq
    change f (s⁻¹ • q) = (s⁻¹) ^ α * f q at h
    rw [Real.inv_rpow hs.le] at h
    have hpos : 0 < s ^ α := Real.rpow_pos_of_pos hs α
    change f q = s ^ α * f (s⁻¹ • q)
    rw [h]
    field_simp
  have hchain := A.iteratedFDerivWithin_comp_right hf hU.uniqueDiffOn hAU.uniqueDiffOn hpA
    (i := k) (by simp)
  rw [iteratedFDerivWithin_of_isOpen k hAU hpA,
    iteratedFDerivWithin_of_isOpen k hU hpA] at hchain
  have hd := (heq.iteratedFDeriv ℝ k).self_of_nhds
  rw [iteratedFDeriv_const_smul_apply' hcomp, hchain] at hd
  have hA : ‖A‖ ≤ s⁻¹ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hs.le)
    intro q
    simp only [A, smul_apply, ContinuousLinearMap.id_apply, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hs.le), le_refl]
  have hnorm := (iteratedFDeriv ℝ k f (A p)).norm_compContinuousLinearMap_le (fun _ => A)
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hnorm
  have hpow : s ^ α * (s⁻¹) ^ k = s ^ (α - (k : ℝ)) := by
    rw [← Real.rpow_natCast, Real.inv_rpow hs.le, ← Real.rpow_neg hs.le,
      ← Real.rpow_add hs]
    congr 1
  calc
    ‖iteratedFDeriv ℝ k f p‖ = s ^ α *
        ‖(iteratedFDeriv ℝ k f (A p)).compContinuousLinearMap (fun _ => A)‖ := by
      rw [hd, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hs.le α)]
    _ ≤ s ^ α * (‖iteratedFDeriv ℝ k f (A p)‖ * ‖A‖ ^ k) :=
      mul_le_mul_of_nonneg_left hnorm (Real.rpow_nonneg hs.le α)
    _ ≤ s ^ α * (‖iteratedFDeriv ℝ k f (A p)‖ * (s⁻¹) ^ k) := by
      gcongr
    _ = s ^ (α - (k : ℝ)) * ‖iteratedFDeriv ℝ k f (A p)‖ := by rw [← hpow]; ring

/-- Every derivative is bounded by the homogeneous power of the positive normal coordinate. -/
theorem exists_norm_iteratedFDeriv_boundaryLiftKernel_le {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {η : V → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hSupport : tsupport η ⊆ Metric.closedBall (0 : V) 1) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (s : ℝ), 0 < s → ∀ x : V,
      ‖iteratedFDeriv ℝ k (boundaryLiftKernel η) (s, x)‖ ≤
        C * s ^ (2 - (Module.finrank ℝ V : ℝ) - (k : ℝ)) := by
  let U : Set (ℝ × V) := {p | 0 < p.1}
  let K : Set (ℝ × V) := (fun z : V => (1, z)) '' Metric.closedBall 0 1
  have hU : IsOpen U := isOpen_lt continuous_const continuous_fst
  have hK : IsCompact K := (isCompact_closedBall (0 : V) 1).image
    (continuous_const.prodMk continuous_id)
  have hKU : K ⊆ U := by
    rintro p ⟨z, hz, rfl⟩
    norm_num [U]
  have hcont := ContinuousOn.continuousOn_iteratedFDeriv (k := k)
    (contDiffOn_boundaryLiftKernel hη) hU (by simp)
  obtain ⟨M, hM⟩ := hK.bddAbove_image ((hcont.mono hKU).norm)
  refine ⟨max M 0, le_max_right _ _, ?_⟩
  intro s hs x
  by_cases hx : ‖x‖ ≤ s
  · have hx' : s⁻¹ • x ∈ Metric.closedBall (0 : V) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hs), inv_mul_eq_div, div_le_one hs]
      exact hx
    have hp : s⁻¹ • (s, x) ∈ K := by
      refine ⟨s⁻¹ • x, hx', ?_⟩
      simp [Prod.smul_mk, smul_eq_mul, hs.ne']
    have hslice : ‖iteratedFDeriv ℝ k (boundaryLiftKernel η) (s⁻¹ • (s, x))‖ ≤ max M 0 :=
      (hM ⟨_, hp, rfl⟩).trans (le_max_left _ _)
    calc
      _ ≤ s ^ (2 - (Module.finrank ℝ V : ℝ) - (k : ℝ)) *
          ‖iteratedFDeriv ℝ k (boundaryLiftKernel η) (s⁻¹ • (s, x))‖ :=
        norm_iteratedFDeriv_boundaryLiftKernel_scale hη k hs hs
      _ ≤ s ^ (2 - (Module.finrank ℝ V : ℝ) - (k : ℝ)) * max M 0 :=
        mul_le_mul_of_nonneg_left hslice (Real.rpow_nonneg hs.le _)
      _ = _ := mul_comm _ _
  · have hzero := iteratedFDeriv_boundaryLiftKernel_eq_zero_of_lt_norm hSupport k hs
      (lt_of_not_ge hx)
    rw [hzero, norm_zero]
    positivity

end LatticeProb.Elliptic
