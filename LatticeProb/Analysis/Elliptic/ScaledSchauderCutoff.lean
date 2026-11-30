import LatticeProb.Analysis.Elliptic.HolderInteriorCutoff
import LatticeProb.Analysis.Elliptic.HolderCompositionConvex
import LatticeProb.Analysis.HessianAndViscosityEstimates.HessianLpScale
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Scaled cutoffs for local Schauder estimates

A fixed smooth profile is translated and dilated to localize at an arbitrary positive scale.
-/

open Set Filter Topology LatticeProb.Euclidean.Lattice
open scoped BigOperators ENNReal

namespace LatticeProb.Elliptic

/-- The fixed profile used at every localization scale. -/
noncomputable def schauderCutoffProfile (d : ℕ) : ContDiffBump (0 : Fin d → ℝ) where
  rIn := 1 / 4
  rOut := 1 / 2
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

/-- Translate and dilate the fixed Schauder cutoff profile. -/
noncomputable def scaledSchauderCutoff {d : ℕ} (p : Fin d → ℝ) (r : ℝ)
    (x : Fin d → ℝ) : ℝ := schauderCutoffProfile d (r⁻¹ • (x - p))

/-- Every scaled profile is smooth. -/
theorem contDiff_scaledSchauderCutoff {d : ℕ} (p : Fin d → ℝ) (r : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (scaledSchauderCutoff p r) := by
  change ContDiff ℝ (⊤ : ℕ∞) (fun x : Fin d → ℝ =>
    schauderCutoffProfile d (r⁻¹ • (x - p)))
  apply (schauderCutoffProfile d).contDiff.comp
  exact (contDiff_const : ContDiff ℝ (⊤ : ℕ∞) (fun _ : Fin d → ℝ => r⁻¹)).smul
    (contDiff_id.sub contDiff_const)

/-- The scaled profile is supported in the prescribed half-radius ball. -/
theorem tsupport_scaledSchauderCutoff_subset {d : ℕ} (p : Fin d → ℝ) {r : ℝ} (hr : 0 < r) :
    tsupport (scaledSchauderCutoff p r) ⊆ Metric.closedBall p (r / 2) := by
  apply closure_minimal _ Metric.isClosed_closedBall
  intro x hx
  have hmem : r⁻¹ • (x - p) ∈ Metric.ball (0 : Fin d → ℝ) (1 / 2) := by
    change r⁻¹ • (x - p) ∈ Metric.ball 0 (schauderCutoffProfile d).rOut
    rw [← (schauderCutoffProfile d).support_eq]
    exact hx
  rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hr), inv_mul_eq_div, div_lt_iff₀ hr] at hmem
  rw [Metric.mem_closedBall, dist_eq_norm]
  linarith

/-- The scaled profile equals one on the quarter-radius ball. -/
theorem scaledSchauderCutoff_eq_one {d : ℕ} (p : Fin d → ℝ) {r : ℝ} (hr : 0 < r)
    {x : Fin d → ℝ} (hx : x ∈ Metric.ball p (r / 4)) :
    scaledSchauderCutoff p r x = 1 := by
  apply (schauderCutoffProfile d).one_of_mem_closedBall
  change r⁻¹ • (x - p) ∈ Metric.closedBall 0 (1 / 4)
  rw [Metric.mem_ball, dist_eq_norm] at hx
  rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hr), inv_mul_eq_div, div_le_iff₀ hr]
  linarith

/-- The scaled profile takes values between zero and one. -/
theorem scaledSchauderCutoff_mem_Icc {d : ℕ} (p : Fin d → ℝ) (r : ℝ) (x : Fin d → ℝ) :
    0 ≤ scaledSchauderCutoff p r x ∧ scaledSchauderCutoff p r x ≤ 1 :=
  ⟨(schauderCutoffProfile d).nonneg, (schauderCutoffProfile d).le_one⟩

/-- All Fréchet derivatives scale by the corresponding power of the inverse radius. -/
theorem iteratedFDeriv_scaledSchauderCutoff {d : ℕ} (p : Fin d → ℝ)
    {r : ℝ} (hr : 0 < r) (k : ℕ) (x : Fin d → ℝ) :
    iteratedFDeriv ℝ k (scaledSchauderCutoff p r) x =
      r⁻¹ ^ k • iteratedFDeriv ℝ k (schauderCutoffProfile d) (r⁻¹ • (x - p)) := by
  have hfun : scaledSchauderCutoff p r =
      fun y => schauderCutoffProfile d (-(r⁻¹ • p) + r⁻¹ • y) := by
    funext y
    change schauderCutoffProfile d (r⁻¹ • (y - p)) =
      schauderCutoffProfile d (-(r⁻¹ • p) + r⁻¹ • y)
    congr 1
    rw [smul_sub]
    abel
  rw [hfun, HessianAdapter.iteratedFDeriv_comp_affine _ _ (inv_ne_zero hr.ne')]
  congr 2
  rw [smul_sub]
  abel

/-- The first coordinate derivatives acquire one inverse-radius factor. -/
theorem partialDeriv_scaledSchauderCutoff {d : ℕ} (p : Fin d → ℝ)
    {r : ℝ} (hr : 0 < r) (i : Fin d) (x : Fin d → ℝ) :
    partialDeriv i (scaledSchauderCutoff p r) x =
      r⁻¹ * partialDeriv i (schauderCutoffProfile d) (r⁻¹ • (x - p)) := by
  have h := congrArg (fun T : (Fin d → ℝ) [×1]→L[ℝ] ℝ => T (fun _ => Pi.single i 1))
    (iteratedFDeriv_scaledSchauderCutoff p hr 1 x)
  simpa only [iteratedFDeriv_one_apply, partialDeriv, pow_one, smul_apply, smul_eq_mul] using h

/-- The second coordinate derivatives acquire two inverse-radius factors. -/
theorem secondPartial_scaledSchauderCutoff {d : ℕ} (p : Fin d → ℝ)
    {r : ℝ} (hr : 0 < r) (i j : Fin d) (x : Fin d → ℝ) :
    secondPartial i j (scaledSchauderCutoff p r) x =
      r⁻¹ ^ 2 * secondPartial i j (schauderCutoffProfile d) (r⁻¹ • (x - p)) := by
  have h := congrArg (fun T : (Fin d → ℝ) [×2]→L[ℝ] ℝ => T ![Pi.single i 1, Pi.single j 1])
    (iteratedFDeriv_scaledSchauderCutoff p hr 2 x)
  simpa only [secondPartial, smul_apply, smul_eq_mul] using h

private theorem holderNorm_le_of_bounded_lipschitz {d : ℕ} {σ M L : ℝ}
    (hσ : 0 ≤ σ) (hσ1 : σ ≤ 1) (hM : 0 ≤ M) (hL : 0 ≤ L)
    {f : (Fin d → ℝ) → ℝ} (hb : ∀ x, |f x| ≤ M)
    (hl : ∀ x y, |f x - f y| ≤ L * radius (x - y)) :
    c0HolderNorm σ Set.univ f ≤ ENNReal.ofReal (L + 3 * M) := by
  have hinc (x y : Fin d → ℝ) :
      |f x - f y| ≤ (L + 2 * M) * radius (x - y) ^ σ := by
    have hr := Real.rpow_nonneg (radius_nonneg (x - y)) σ
    by_cases hd : radius (x - y) ≤ 1
    · have hp := Real.self_le_rpow_of_le_one (radius_nonneg (x - y)) hd hσ1
      calc
        _ ≤ L * radius (x - y) := hl x y
        _ ≤ L * radius (x - y) ^ σ := mul_le_mul_of_nonneg_left hp hL
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hr
    · have hp : 1 ≤ radius (x - y) ^ σ := Real.one_le_rpow (le_of_not_ge hd) hσ
      have hb' : |f x - f y| ≤ 2 * M := by
        calc
          _ ≤ |f x| + |f y| := abs_sub _ _
          _ ≤ _ := by linarith [hb x, hb y]
      calc
        _ ≤ 2 * M := hb'
        _ ≤ (2 * M) * radius (x - y) ^ σ := le_mul_of_one_le_right (by positivity) hp
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hr
  have hs : supNorm Set.univ f ≤ ENNReal.ofReal M :=
    supNorm_le_of_abs_bound (fun x _ => hb x)
  have hh : holderSeminorm σ Set.univ f ≤ ENNReal.ofReal (L + 2 * M) :=
    holderSeminorm_le_of_increment_bound (fun x _ y _ => hinc x y)
  calc
    c0HolderNorm σ Set.univ f ≤ ENNReal.ofReal M + ENNReal.ofReal (L + 2 * M) :=
      add_le_add hs hh
    _ = ENNReal.ofReal (L + 3 * M) := by
      rw [← ENNReal.ofReal_add hM (by positivity : 0 ≤ L + 2 * M)]
      congr 1
      ring

private theorem holderNorm_scaled_jet_le {d : ℕ} {σ : ℝ}
    (hσ : 0 ≤ σ) (hσ1 : σ ≤ 1) {f : (Fin d → ℝ) → ℝ}
    (hf : ContDiff ℝ 1 f) {A : ℝ} (hA : 0 ≤ A)
    (hf0 : ∀ x, |f x| ≤ A) (hf1 : ∀ x, ‖fderiv ℝ f x‖ ≤ A)
    (p : Fin d → ℝ) {q : ℝ} (hq : 1 ≤ q) {m : ℕ} (hm : m ≤ 2) :
    c0HolderNorm σ Set.univ (fun x => q ^ m * f (q • (x - p))) ≤
      ENNReal.ofReal (4 * A * q ^ 3) := by
  have hq0 : 0 ≤ q := le_trans zero_le_one hq
  have hqm : 0 ≤ q ^ m := pow_nonneg hq0 _
  have hb (x : Fin d → ℝ) : |q ^ m * f (q • (x - p))| ≤ q ^ m * A := by
    rw [abs_mul, abs_of_nonneg hqm]
    exact mul_le_mul_of_nonneg_left (hf0 _) hqm
  have hl (x y : Fin d → ℝ) :
      |q ^ m * f (q • (x - p)) - q ^ m * f (q • (y - p))| ≤
        (q ^ m * A * q) * radius (x - y) := by
    have h := convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hf.differentiable (by norm_num) z)
      (fun z _ => hf1 z) (Set.mem_univ (q • (y - p))) (Set.mem_univ (q • (x - p)))
    have hdiff : q • (x - p) - q • (y - p) = q • (x - y) := by
      rw [← smul_sub]
      congr 1
      abel
    rw [Real.norm_eq_abs, hdiff, norm_smul, Real.norm_eq_abs, abs_of_nonneg hq0] at h
    calc
      _ = q ^ m * |f (q • (x - p)) - f (q • (y - p))| := by
        rw [← mul_sub, abs_mul, abs_of_nonneg hqm]
      _ ≤ q ^ m * (A * (q * ‖x - y‖)) := mul_le_mul_of_nonneg_left h hqm
      _ ≤ q ^ m * (A * (q * radius (x - y))) := by
        gcongr
        exact HolderExtension.InteriorCutoff.norm_le_radius (x - y)
      _ = _ := by ring
  have hm0 : 0 ≤ q ^ m * A := mul_nonneg hqm hA
  have hl0 : 0 ≤ q ^ m * A * q := mul_nonneg hm0 hq0
  have hnorm := holderNorm_le_of_bounded_lipschitz hσ hσ1 hm0 hl0 hb hl
  refine hnorm.trans (ENNReal.ofReal_le_ofReal ?_)
  have hpow : q ^ m ≤ q ^ 3 := pow_le_pow_right₀ hq (by omega)
  have hpow' : q ^ (m + 1) ≤ q ^ 3 := pow_le_pow_right₀ hq (by omega)
  calc
    q ^ m * A * q + 3 * (q ^ m * A) = A * q ^ (m + 1) + 3 * (A * q ^ m) := by
      rw [pow_succ]
      ring
    _ ≤ A * q ^ 3 + 3 * (A * q ^ 3) := by gcongr
    _ = 4 * A * q ^ 3 := by ring

private theorem smooth_compact_secondPartial {d : ℕ} {f : (Fin d → ℝ) → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hc : HasCompactSupport f) (i j : Fin d) :
    ContDiff ℝ (⊤ : ℕ∞) (secondPartial i j f) ∧ HasCompactSupport (secondPartial i j f) := by
  have hfder : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (m := 1) (by simp)
  have heq : secondPartial i j f = partialDeriv i (partialDeriv j f) := by
    funext x
    exact HolderExtension.InteriorCutoff.secondPartial_eq_partialDeriv i j
      (hfder.differentiable (by norm_num) x)
  rw [heq]
  have hf1 := HolderExtension.InteriorCutoff.contDiff_partialDeriv j hf
  have hc1 := HolderExtension.InteriorCutoff.hasCompactSupport_partialDeriv j hc
  exact ⟨HolderExtension.InteriorCutoff.contDiff_partialDeriv i hf1,
    HolderExtension.InteriorCutoff.hasCompactSupport_partialDeriv i hc1⟩

private theorem exists_uniform_compact_jet_bounds {d : ℕ} :
    ∃ A : ℝ, 0 ≤ A ∧
      (∀ x, |schauderCutoffProfile d x| ≤ A) ∧
      (∀ x, ‖fderiv ℝ (schauderCutoffProfile d) x‖ ≤ A) ∧
      (∀ i x, |partialDeriv i (schauderCutoffProfile d) x| ≤ A) ∧
      (∀ i x, ‖fderiv ℝ (partialDeriv i (schauderCutoffProfile d)) x‖ ≤ A) ∧
      (∀ i j x, |secondPartial i j (schauderCutoffProfile d) x| ≤ A) ∧
      ∀ i j x, ‖fderiv ℝ (secondPartial i j (schauderCutoffProfile d)) x‖ ≤ A := by
  classical
  let β : (Fin d → ℝ) → ℝ := schauderCutoffProfile d
  let T := Option (Fin d ⊕ (Fin d × Fin d))
  let F : T → (Fin d → ℝ) → ℝ
    | none => β
    | some (Sum.inl i) => partialDeriv i β
    | some (Sum.inr (i, j)) => secondPartial i j β
  have hβ : ContDiff ℝ (⊤ : ℕ∞) β := (schauderCutoffProfile d).contDiff
  have hβc : HasCompactSupport β := (schauderCutoffProfile d).hasCompactSupport
  have hF (t : T) : ContDiff ℝ (⊤ : ℕ∞) (F t) ∧ HasCompactSupport (F t) := by
    cases t with
    | none => exact ⟨hβ, hβc⟩
    | some t =>
      cases t with
      | inl i => exact ⟨HolderExtension.InteriorCutoff.contDiff_partialDeriv i hβ,
          HolderExtension.InteriorCutoff.hasCompactSupport_partialDeriv i hβc⟩
      | inr ij => exact smooth_compact_secondPartial hβ hβc ij.1 ij.2
  have hv (t : T) : ∃ M : ℝ, ∀ x, ‖F t x‖ ≤ M :=
    ((hF t).2.exists_bound_of_continuous (hF t).1.continuous)
  have hd (t : T) : ∃ M : ℝ, ∀ x, ‖fderiv ℝ (F t) x‖ ≤ M :=
    (((hF t).2.fderiv (𝕜 := ℝ)).exists_bound_of_continuous
      (((hF t).1.fderiv_right (m := 1) (by simp)).continuous))
  choose M hM using hv
  choose L hL using hd
  let A : ℝ := ∑ t : T, max (max (M t) (L t)) 0
  have hA : 0 ≤ A := Finset.sum_nonneg fun t _ => le_max_right _ _
  have hAt (t : T) : max (max (M t) (L t)) 0 ≤ A := by
    dsimp [A]
    exact Finset.single_le_sum (f := fun z : T => max (max (M z) (L z)) 0)
      (fun z _ => le_max_right _ _) (Finset.mem_univ t)
  have hval (t : T) (x : Fin d → ℝ) : |F t x| ≤ A := by
    calc
      _ = ‖F t x‖ := (Real.norm_eq_abs _).symm
      _ ≤ M t := hM t x
      _ ≤ max (max (M t) (L t)) 0 := (le_max_left _ _).trans (le_max_left _ _)
      _ ≤ A := hAt t
  have hder (t : T) (x : Fin d → ℝ) : ‖fderiv ℝ (F t) x‖ ≤ A := by
    calc
      _ ≤ L t := hL t x
      _ ≤ max (max (M t) (L t)) 0 := (le_max_right _ _).trans (le_max_left _ _)
      _ ≤ A := hAt t
  exact ⟨A, hA, hval none, hder none,
    fun i => hval (some (Sum.inl i)), fun i => hder (some (Sum.inl i)),
    fun i j => hval (some (Sum.inr (i, j))), fun i j => hder (some (Sum.inr (i, j)))⟩

/-- Smooth cutoffs at all scales with uniform Hölder bounds for their first two jets. -/
theorem exists_scaled_schauder_cutoff (d : ℕ) {σ : ℝ} (hσ : 0 < σ) (hσ' : σ < 1) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (p : Fin d → ℝ) {r : ℝ}, 0 < r → r ≤ 1 →
      ∃ χ : (Fin d → ℝ) → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ ∧
        tsupport χ ⊆ Metric.closedBall p (r / 2) ∧
        (∀ x ∈ Metric.ball p (r / 4), χ x = 1) ∧
        (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧
        c0HolderNorm σ Set.univ χ ≤ ENNReal.ofReal (A * r⁻¹ ^ 3) ∧
        (∀ i, c0HolderNorm σ Set.univ (partialDeriv i χ) ≤ ENNReal.ofReal (A * r⁻¹ ^ 3)) ∧
        ∀ i j, c0HolderNorm σ Set.univ (secondPartial i j χ) ≤ ENNReal.ofReal (A * r⁻¹ ^ 3) := by
  obtain ⟨A, hA, h0, hd0, h1, hd1, h2, hd2⟩ := exists_uniform_compact_jet_bounds (d := d)
  refine ⟨4 * A, by positivity, ?_⟩
  intro p r hr hr1
  have hq : 1 ≤ r⁻¹ := (one_le_inv₀ hr).2 hr1
  let χ := scaledSchauderCutoff p r
  refine ⟨χ, contDiff_scaledSchauderCutoff p r, tsupport_scaledSchauderCutoff_subset p hr,
    (fun x hx => scaledSchauderCutoff_eq_one p hr hx), scaledSchauderCutoff_mem_Icc p r,
    ?_, ?_, ?_⟩
  · change c0HolderNorm σ Set.univ
      (fun x => schauderCutoffProfile d (r⁻¹ • (x - p))) ≤ ENNReal.ofReal (4 * A * r⁻¹ ^ 3)
    simpa only [pow_zero, one_mul] using
      (holderNorm_scaled_jet_le hσ.le hσ'.le
        (((schauderCutoffProfile d).contDiff :
          ContDiff ℝ (⊤ : ℕ∞) (schauderCutoffProfile d)).of_le (by simp)) hA h0 hd0 p hq (m := 0) (by omega))
  · intro i
    have heq : partialDeriv i χ = fun x => r⁻¹ *
        partialDeriv i (schauderCutoffProfile d) (r⁻¹ • (x - p)) :=
      funext (partialDeriv_scaledSchauderCutoff p hr i)
    rw [heq]
    simpa only [pow_one] using
      (holderNorm_scaled_jet_le hσ.le hσ'.le
        ((HolderExtension.InteriorCutoff.contDiff_partialDeriv i
          (schauderCutoffProfile d).contDiff).of_le (by simp)) hA (h1 i) (hd1 i) p hq
        (m := 1) (by omega))
  · intro i j
    have heq : secondPartial i j χ = fun x => r⁻¹ ^ 2 *
        secondPartial i j (schauderCutoffProfile d) (r⁻¹ • (x - p)) :=
      funext (secondPartial_scaledSchauderCutoff p hr i j)
    rw [heq]
    exact holderNorm_scaled_jet_le hσ.le hσ'.le
      ((smooth_compact_secondPartial (schauderCutoffProfile d).contDiff
        (schauderCutoffProfile d).hasCompactSupport i j).1.of_le (by simp)) hA
      (h2 i j) (hd2 i j) p hq (m := 2) (by omega)

end LatticeProb.Elliptic
