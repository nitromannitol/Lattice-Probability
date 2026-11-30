import LatticeProb.Analysis.Elliptic.HolderCompositionConvex

/-!
# Scalar Hölder bounds under restriction and change of variables

Continuity preserves the scalar bounds when passing to the closure.
A Lipschitz change of variables changes the Hölder bound by the
corresponding power of its Euclidean Lipschitz constant.
-/

namespace LatticeProb.Elliptic

open Set LatticeProb.Euclidean.Lattice
open scoped ENNReal NNReal Topology

variable {d : ℕ} {σ : ℝ} {S U : Set (Fin d → ℝ)} {f : (Fin d → ℝ) → ℝ}

private theorem supNorm_congr {S : Set ((Fin d → ℝ))} {f g : (Fin d → ℝ) → ℝ} (h : EqOn f g S) :
    supNorm S f = supNorm S g := by
  unfold supNorm
  exact iSup_congr fun x => iSup_congr fun hx => by rw [h hx]

private theorem holderSeminorm_congr {S : Set ((Fin d → ℝ))} {f g : (Fin d → ℝ) → ℝ}
    (σ : ℝ) (h : EqOn f g S) : holderSeminorm σ S f = holderSeminorm σ S g := by
  unfold holderSeminorm
  exact iSup_congr fun x => iSup_congr fun hx => iSup_congr fun y =>
    iSup_congr fun hy => iSup_congr fun _ => by rw [h hx, h hy]

/-- Equal functions on an open set have the same coordinate Hölder norm there. -/
theorem c2HolderNorm_congr_on_open {S : Set ((Fin d → ℝ))} (hS : IsOpen S)
    {f g : (Fin d → ℝ) → ℝ} (σ : ℝ) (h : EqOn f g S) :
    c2HolderNorm σ S f = c2HolderNorm σ S g := by
  have hn (x : (Fin d → ℝ)) (hx : x ∈ S) : f =ᶠ[𝓝 x] g :=
    Filter.eventually_of_mem (hS.mem_nhds hx) h
  have h1 (i : Fin d) : EqOn (partialDeriv i f) (partialDeriv i g) S := by
    intro x hx
    unfold partialDeriv
    rw [(hn x hx).fderiv_eq]
  have h2 (i j : Fin d) : EqOn (secondPartial i j f) (secondPartial i j g) S := by
    intro x hx
    unfold secondPartial
    rw [((hn x hx).iteratedFDeriv ℝ 2).eq_of_nhds]
  simp only [c2HolderNorm, supNorm_congr h, supNorm_congr (h1 _),
    supNorm_congr (h2 _ _), holderSeminorm_congr σ (h2 _ _)]

/-- A continuous scalar datum has the same Hölder bounds on the closure. -/
theorem c0HolderNorm_closure_le (hσ : 0 ≤ σ) (hf : ContinuousOn f (closure S))
    (hn : c0HolderNorm σ S f < ⊤) :
    c0HolderNorm σ (closure S) f ≤ c0HolderNorm σ S f := by
  let H := (holderSeminorm σ S f).toReal
  have hsup : supNorm S f < ⊤ := lt_of_le_of_lt le_self_add hn
  have hseminorm : holderSeminorm σ S f < ⊤ := lt_of_le_of_lt le_add_self hn
  unfold c0HolderNorm
  apply add_le_add
  · rw [← ENNReal.ofReal_toReal hsup.ne]
    apply supNorm_le_of_abs_bound
    intro x hx
    exact ContinuousWithinAt.closure_le hx ((hf x hx).mono subset_closure).abs
      continuousWithinAt_const fun _ hy => abs_le_supNorm_toReal hsup hy
  · rw [← ENNReal.ofReal_toReal hseminorm.ne]
    apply holderSeminorm_le_of_increment_bound
    have hr : Continuous (fun x : Fin d → ℝ => radius x) := by
      simp_rw [radius_norm]
      exact (EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin d)).symm.continuous.norm
    have hright (z : Fin d → ℝ) : Continuous (fun x => H * radius (x - z) ^ σ) :=
      continuous_const.mul ((Real.continuous_rpow_const hσ).comp (hr.comp (continuous_id.sub continuous_const)))
    have hleft (z : Fin d → ℝ) : Continuous (fun x => H * radius (z - x) ^ σ) :=
      continuous_const.mul ((Real.continuous_rpow_const hσ).comp (hr.comp (continuous_const.sub continuous_id)))
    intro x hx y hy
    apply ContinuousWithinAt.closure_le hy
      ((continuousWithinAt_const.sub ((hf y hy).mono subset_closure)).abs) (hleft x).continuousWithinAt
    intro z hz
    apply ContinuousWithinAt.closure_le hx
      ((((hf x hx).mono subset_closure).sub continuousWithinAt_const).abs) (hright z).continuousWithinAt
    intro v hv
    exact abs_sub_le_holderSeminorm_toReal hn hv hz

/-- The full scalar Hölder norm is bounded under a Lipschitz change of coordinates. -/
theorem c0HolderNorm_comp_le_of_lipschitzOnWith (hσ : 0 ≤ σ)
    (hf : c0HolderNorm σ U f < ⊤) {φ : (Fin d → ℝ) → Fin d → ℝ}
    (hmap : MapsTo φ S U) {K : ℝ≥0} (hφ : LipschitzOnWith K φ S) :
    let Q := (‖(EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin d)).symm.toContinuousLinearMap‖ * K) ^ σ
    c0HolderNorm σ S (f ∘ φ) ≤ ENNReal.ofReal (max 1 Q) * c0HolderNorm σ U f := by
  let Q : ℝ := (‖(EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin d)).symm.toContinuousLinearMap‖ * K) ^ σ
  let H := holderSeminorm σ U f
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hfin : H < ⊤ := lt_of_le_of_lt le_add_self hf
  have hsup : supNorm S (f ∘ φ) ≤ supNorm U f := by
    refine iSup₂_le fun x hx => ?_
    exact le_iSup_of_le (φ x) (le_iSup_of_le (hmap hx) le_rfl)
  have hhold : holderSeminorm σ S (f ∘ φ) ≤ ENNReal.ofReal Q * H := by
    rw [← ENNReal.ofReal_toReal hfin.ne, ← ENNReal.ofReal_mul hQ]
    apply holderSeminorm_le_of_increment_bound
    intro x hx y hy
    have h := abs_sub_comp_le_holderSeminorm_toReal hσ hf hmap hφ hx hy
    dsimp [H] at *
    rw [mul_comm Q]
    exact h
  have hQ₁ : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (max 1 Q) := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (le_max_left _ _)
  have hQ₂ : ENNReal.ofReal Q ≤ ENNReal.ofReal (max 1 Q) :=
    ENNReal.ofReal_le_ofReal (le_max_right _ _)
  change supNorm S (f ∘ φ) + holderSeminorm σ S (f ∘ φ) ≤
    ENNReal.ofReal (max 1 Q) * (supNorm U f + holderSeminorm σ U f)
  rw [mul_add]
  exact add_le_add (hsup.trans (by simpa only [one_mul] using mul_le_mul' hQ₁ (le_refl (supNorm U f))))
    (hhold.trans (mul_le_mul' hQ₂ le_rfl))

end LatticeProb.Elliptic
