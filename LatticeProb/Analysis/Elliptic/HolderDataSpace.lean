import LatticeProb.Analysis.Elliptic.HolderCompositionConvex
import Mathlib.Analysis.Normed.Group.Submodule
import Mathlib.Topology.Algebra.Module.ClosedSubmodule
import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-!
# A Banach realization of scalar Hölder data

A Hölder datum is represented by its values and its difference quotient
on distinct pairs. The relation between the two is closed in a product of
spaces of bounded continuous functions.
-/

namespace LatticeProb.Elliptic

open Set LatticeProb.Euclidean.Lattice
open scoped ENNReal

variable {d : ℕ}

/-- Ordered pairs of distinct points of the domain. -/
abbrev HolderPairs (S : Set (Fin d → ℝ)) := {p : S × S // p.1 ≠ p.2}

/-- The ambient space for the values of a datum and its Hölder quotients. -/
abbrev HolderDataProduct (S : Set (Fin d → ℝ)) :=
  BoundedContinuousFunction S ℝ × BoundedContinuousFunction (HolderPairs S) ℝ

private noncomputable def closedHolderDataSubmodule (σ : ℝ) (S : Set (Fin d → ℝ)) :
    ClosedSubmodule ℝ (HolderDataProduct S) where
  carrier := {f | ∀ p : HolderPairs S,
    f.2 p * radius ((p.1.1 : Fin d → ℝ) - (p.1.2 : Fin d → ℝ)) ^ σ =
      f.1 p.1.1 - f.1 p.1.2}
  zero_mem' := by simp
  add_mem' := by
    intro f g hf hg p
    change (f.2 p + g.2 p) * radius ((p.1.1 : Fin d → ℝ) - (p.1.2 : Fin d → ℝ)) ^ σ =
      (f.1 p.1.1 + g.1 p.1.1) - (f.1 p.1.2 + g.1 p.1.2)
    rw [add_mul, hf p, hg p]
    ring
  smul_mem' := by
    intro c f hf p
    change (c * f.2 p) * radius ((p.1.1 : Fin d → ℝ) - (p.1.2 : Fin d → ℝ)) ^ σ =
      (c * f.1 p.1.1) - (c * f.1 p.1.2)
    rw [mul_assoc, hf p, mul_sub]
  isClosed' := by
    rw [Set.ofPred_forall]
    apply isClosed_iInter
    intro p
    have hquot := (BoundedContinuousFunction.evalCLM ℝ p).continuous.comp
      (continuous_snd : Continuous (Prod.snd : HolderDataProduct S → _))
    have hf (z : S) : Continuous (fun q : HolderDataProduct S => q.1 z) :=
      (BoundedContinuousFunction.evalCLM ℝ z).continuous.comp continuous_fst
    exact isClosed_eq (hquot.mul continuous_const) ((hf p.1.1).sub (hf p.1.2))

/-- Compatible scalar Hölder data with the maximum of the two field norms. -/
noncomputable abbrev holderDataSubmodule (σ : ℝ) (S : Set (Fin d → ℝ)) :
    Submodule ℝ (HolderDataProduct S) :=
  (closedHolderDataSubmodule σ S).toSubmodule

noncomputable instance (σ : ℝ) (S : Set (Fin d → ℝ)) :
    NormedAddCommGroup (holderDataSubmodule σ S) :=
  @Submodule.normedAddCommGroup ℝ (HolderDataProduct S) inferInstance inferInstance
    inferInstance (holderDataSubmodule σ S)

instance (σ : ℝ) (S : Set (Fin d → ℝ)) :
    IsTopologicalAddGroup (holderDataSubmodule σ S) :=
  @Submodule.isTopologicalAddGroup ℝ (HolderDataProduct S) inferInstance inferInstance
    inferInstance inferInstance inferInstance (holderDataSubmodule σ S)

/-- Values alone determine a compatible scalar Hölder representative. -/
theorem holderData_ext {σ : ℝ} {S : Set (Fin d → ℝ)}
    {F G : holderDataSubmodule σ S} (h : ∀ x : S, F.1.1 x = G.1.1 x) : F = G := by
  apply Subtype.ext
  apply Prod.ext
  · exact BoundedContinuousFunction.ext h
  · apply BoundedContinuousFunction.ext
    intro p
    let r := radius ((p.1.1 : Fin d → ℝ) - (p.1.2 : Fin d → ℝ)) ^ σ
    have hr : 0 < r :=
      Real.rpow_pos_of_pos (radius_pos (sub_ne_zero.mpr fun he => p.2 (Subtype.ext he))) _
    have hF : F.1.2 p * r = F.1.1 p.1.1 - F.1.1 p.1.2 := F.2 p
    have hG : G.1.2 p * r = G.1.1 p.1.1 - G.1.1 p.1.2 := G.2 p
    rw [h (p.1.1), h (p.1.2), ← hG] at hF
    exact mul_right_cancel₀ hr.ne' hF

/-- The scalar Hölder data space is complete for its product norm. -/
theorem completeSpace_holderData (σ : ℝ) (S : Set (Fin d → ℝ)) :
    CompleteSpace (holderDataSubmodule σ S) :=
  (closedHolderDataSubmodule σ S).isClosed.completeSpace_coe

/-- The scalar Hölder norm is controlled by the norm of its representative. -/
theorem c0HolderNorm_le_of_holderData {σ : ℝ} {S : Set (Fin d → ℝ)}
    (F : holderDataSubmodule σ S) {f : (Fin d → ℝ) → ℝ} (hF : ∀ x : S, F.1.1 x = f x) :
    c0HolderNorm σ S f ≤ ENNReal.ofReal (2 * ‖F‖) := by
  have hvalue (x : S) : |F.1.1 x| ≤ ‖F‖ :=
    (by simpa only [Real.norm_eq_abs] using BoundedContinuousFunction.norm_coe_le_norm F.1.1 x :
      |F.1.1 x| ≤ ‖F.1.1‖).trans (norm_fst_le F.1)
  have hquot (p : HolderPairs S) : |F.1.2 p| ≤ ‖F‖ :=
    (by simpa only [Real.norm_eq_abs] using BoundedContinuousFunction.norm_coe_le_norm F.1.2 p :
      |F.1.2 p| ≤ ‖F.1.2‖).trans (norm_snd_le F.1)
  unfold c0HolderNorm
  rw [two_mul]
  have hF₀ : (0 : ℝ) ≤ ‖F‖ := norm_nonneg F
  rw [ENNReal.ofReal_add hF₀ hF₀]
  apply add_le_add (supNorm_le_of_abs_bound fun x hx => hF ⟨x, hx⟩ ▸ hvalue ⟨x, hx⟩)
  apply holderSeminorm_le_of_increment_bound
  intro x hx y hy
  by_cases hxy : x = y
  · rw [hxy, sub_self, abs_zero]
    exact mul_nonneg hF₀ (Real.rpow_nonneg (radius_nonneg _) _)
  let p : HolderPairs S := ⟨(⟨x, hx⟩, ⟨y, hy⟩), fun h => hxy (congrArg Subtype.val h)⟩
  have h := F.2 p
  change F.1.2 p * radius (x - y) ^ σ = F.1.1 ⟨x, hx⟩ - F.1.1 ⟨y, hy⟩ at h
  rw [hF, hF] at h
  rw [← h, abs_mul, abs_of_nonneg (Real.rpow_nonneg (radius_nonneg _) _)]
  exact mul_le_mul_of_nonneg_right (hquot p) (Real.rpow_nonneg (radius_nonneg _) _)

/-- A continuous function of finite Hölder norm admits a representative
whose norm is bounded by the scalar Hölder norm. -/
theorem exists_holderData_of_c0HolderNorm_lt_top {σ : ℝ} (hσ : 0 ≤ σ)
    {S : Set (Fin d → ℝ)} {f : (Fin d → ℝ) → ℝ} (hc : ContinuousOn f S)
    (hf : c0HolderNorm σ S f < ⊤) :
    ∃ F : holderDataSubmodule σ S, (∀ x : S, F.1.1 x = f x) ∧
      ‖F‖ ≤ (c0HolderNorm σ S f).toReal := by
  let M := (c0HolderNorm σ S f).toReal
  have hM : 0 ≤ M := ENNReal.toReal_nonneg
  let q (p : HolderPairs S) :=
    (f p.1.1 - f p.1.2) / radius ((p.1.1 : Fin d → ℝ) - (p.1.2 : Fin d → ℝ)) ^ σ
  have hρ (p : HolderPairs S) :
      0 < radius ((p.1.1 : Fin d → ℝ) - (p.1.2 : Fin d → ℝ)) ^ σ :=
    Real.rpow_pos_of_pos (radius_pos (sub_ne_zero.mpr fun h => p.2 (Subtype.ext h))) _
  have hvalue (x : S) : ‖f x‖ ≤ M := by
    rw [Real.norm_eq_abs]
    exact (abs_le_supNorm_toReal (lt_of_le_of_lt le_self_add hf) x.property).trans
      (ENNReal.toReal_mono hf.ne le_self_add)
  have hquot (p : HolderPairs S) : ‖q p‖ ≤ M := by
    dsimp only [q]
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (hρ p)]
    apply (div_le_iff₀ (hρ p)).mpr
    exact (abs_sub_le_holderSeminorm_toReal hf p.1.1.property p.1.2.property).trans
      (mul_le_mul_of_nonneg_right (ENNReal.toReal_mono hf.ne le_add_self) (hρ p).le)
  have hfc : Continuous fun x : S => f x := continuousOn_iff_continuous_domRestrict.mp hc
  have h1 : Continuous fun p : HolderPairs S => p.1.1 := continuous_fst.comp continuous_subtype_val
  have h2 : Continuous fun p : HolderPairs S => p.1.2 := continuous_snd.comp continuous_subtype_val
  have hrc : Continuous (fun x : Fin d → ℝ => radius x) := by
    simp_rw [radius_norm]
    exact (EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin d)).symm.continuous.norm
  have hdiv : Continuous q :=
    ((hfc.comp h1).sub (hfc.comp h2)).div
      ((Real.continuous_rpow_const hσ).comp
        (hrc.comp ((continuous_subtype_val.comp h1).sub (continuous_subtype_val.comp h2))))
      (fun p => (hρ p).ne')
  let P : HolderDataProduct S :=
    (BoundedContinuousFunction.mkOfBound ⟨fun x : S => f x, hfc⟩ (2 * M)
        (BoundedContinuousFunction.dist_le_two_norm' hvalue),
      BoundedContinuousFunction.mkOfBound ⟨q, hdiv⟩ (2 * M)
        (BoundedContinuousFunction.dist_le_two_norm' hquot))
  have hP : P ∈ holderDataSubmodule σ S := by
    intro p
    change q p * _ = f p.1.1 - f p.1.2
    unfold q
    exact div_mul_cancel₀ _ (hρ p).ne'
  refine ⟨⟨P, hP⟩, fun _ => rfl, ?_⟩
  change ‖P‖ ≤ M
  rw [Prod.norm_def, max_le_iff]
  exact ⟨(BoundedContinuousFunction.norm_le hM).mpr hvalue,
    (BoundedContinuousFunction.norm_le hM).mpr hquot⟩

/-- The norm of any compatible representative is bounded by the scalar Hölder norm. -/
theorem norm_holderData_le_c0HolderNorm {σ : ℝ} (hσ : 0 ≤ σ)
    {S : Set (Fin d → ℝ)} {f : (Fin d → ℝ) → ℝ} (F : holderDataSubmodule σ S)
    (hF : ∀ x : S, F.1.1 x = f x) (hf : c0HolderNorm σ S f < ⊤) :
    ‖F‖ ≤ (c0HolderNorm σ S f).toReal := by
  have hc : ContinuousOn f S := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have he : (fun x : S => f x) = (⇑F.1.1 : S → ℝ) := funext fun x => (hF x).symm
    change Continuous (fun x : S => f x)
    rw [he]
    exact F.1.1.continuous
  obtain ⟨G, hG, hGn⟩ := exists_holderData_of_c0HolderNorm_lt_top hσ hc hf
  rw [holderData_ext (fun x => (hF x).trans (hG x).symm)]
  exact hGn

end LatticeProb.Elliptic
