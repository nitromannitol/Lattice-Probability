import LatticeProb.Analysis.Elliptic.CompactHolderData
import LatticeProb.Analysis.Elliptic.HolderCoefficientProduct

/-!
# Hölder bounds for cutoff commutator coefficients

The first- and zeroth-order coefficients introduced by a smooth compact
cutoff are finite sums of products of Hölder data.
-/

namespace LatticeProb.Elliptic

open Set HolderExtension.InteriorCutoff HolderExtension.PatchAssembly
open scoped ENNReal

variable {d : ℕ}
private abbrev E := Fin d → ℝ

/-- The coefficients multiplying first derivatives in the cutoff commutator. -/
noncomputable def cutoffDriftCoefficient (a : Fin d → Fin d → E (d := d) → ℝ)
    (χ : E (d := d) → ℝ) (j : Fin d) : E (d := d) → ℝ :=
  ∑ i, (a i j + a j i) * partialDeriv i χ

/-- The coefficient multiplying the value in the cutoff commutator. -/
noncomputable def cutoffValueCoefficient (a : Fin d → Fin d → E (d := d) → ℝ)
    (b : Fin d → E (d := d) → ℝ) (χ : E (d := d) → ℝ) : E (d := d) → ℝ :=
  (∑ i, ∑ j, a i j * secondPartial i j χ) + ∑ i, b i * partialDeriv i χ

/-- The size of the cutoff commutator is linear in the bounds on its jets. -/
theorem c0HolderNorm_cutoffCoefficients_le {σ : ℝ} {S : Set (E (d := d))}
    (a : Fin d → Fin d → E (d := d) → ℝ) (b : Fin d → E (d := d) → ℝ) (χ : E (d := d) → ℝ)
    {A M : ℝ≥0∞} (ha : ∀ i j, c0HolderNorm σ S (a i j) ≤ A)
    (hb : ∀ i, c0HolderNorm σ S (b i) ≤ A)
    (hχ₁ : ∀ i, c0HolderNorm σ S (partialDeriv i χ) ≤ M)
    (hχ₂ : ∀ i j, c0HolderNorm σ S (secondPartial i j χ) ≤ M) :
    (∀ i, c0HolderNorm σ S (cutoffDriftCoefficient a χ i) ≤ (2 * d) * A * M) ∧
      c0HolderNorm σ S (cutoffValueCoefficient a b χ) ≤ (d * d + d) * A * M := by
  constructor
  · intro j
    unfold cutoffDriftCoefficient
    calc
      _ ≤ ∑ _i : Fin d, (A + A) * M := by
        refine (c0HolderNorm_finsetSum_le Finset.univ _).trans (Finset.sum_le_sum fun i _ => ?_)
        exact (c0HolderNorm_mul_le _ _).trans (mul_le_mul'
          ((c0HolderNorm_add_le _ _).trans (add_le_add (ha i j) (ha j i))) (hχ₁ i))
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
  · unfold cutoffValueCoefficient
    calc
      _ ≤ (∑ _i : Fin d, ∑ _j : Fin d, A * M) + ∑ _i : Fin d, A * M := by
        refine (c0HolderNorm_add_le _ _).trans (add_le_add ?_ ?_)
        · refine (c0HolderNorm_finsetSum_le Finset.univ _).trans (Finset.sum_le_sum fun i _ => ?_)
          refine (c0HolderNorm_finsetSum_le Finset.univ _).trans (Finset.sum_le_sum fun j _ => ?_)
          exact (c0HolderNorm_mul_le _ _).trans (mul_le_mul' (ha i j) (hχ₂ i j))
        · refine (c0HolderNorm_finsetSum_le Finset.univ _).trans (Finset.sum_le_sum fun i _ => ?_)
          exact (c0HolderNorm_mul_le _ _).trans (mul_le_mul' (hb i) (hχ₁ i))
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

/-- Away from the support of a cutoff, all its commutator coefficients vanish. -/
theorem cutoffCoefficients_eq_zero_of_notMem_tsupport
    (a : Fin d → Fin d → E (d := d) → ℝ) (b : Fin d → E (d := d) → ℝ)
    {χ : E (d := d) → ℝ} {x : E (d := d)} (hx : x ∉ tsupport χ) :
    (∀ j, cutoffDriftCoefficient a χ j x = 0) ∧ cutoffValueCoefficient a b χ x = 0 := by
  have h₁ (i : Fin d) : partialDeriv i χ x = 0 :=
    partialDeriv_eq_zero_of_notMem i hx
  have h₂ : iteratedFDeriv ℝ 2 χ x = 0 :=
    image_eq_zero_of_notMem_tsupport fun h => hx (tsupport_iteratedFDeriv_subset 2 h)
  simp [cutoffDriftCoefficient, cutoffValueCoefficient, secondPartial, h₁, h₂, Finset.sum_apply]

/-- A common finite Hölder bound for the coefficients of the cutoff commutator. -/
theorem exists_c0HolderNorm_cutoffCoefficients_le {σ : ℝ} (hσ : 0 < σ) (hσ' : σ < 1)
    {S : Set (E (d := d))} (a : Fin d → Fin d → E (d := d) → ℝ)
    (b : Fin d → E (d := d) → ℝ) (χ : E (d := d) → ℝ)
    (ha : ∀ i j, c0HolderNorm σ S (a i j) < ⊤) (hb : ∀ i, c0HolderNorm σ S (b i) < ⊤)
    (hχ : ContDiff ℝ 3 χ) (hχc : HasCompactSupport χ) :
    ∃ B : ℝ, 0 ≤ B ∧ (∀ j, c0HolderNorm σ S (cutoffDriftCoefficient a χ j) ≤ ENNReal.ofReal B) ∧
      c0HolderNorm σ S (cutoffValueCoefficient a b χ) ≤ ENNReal.ofReal B := by
  have hχn : c2HolderNorm σ S χ < ⊤ :=
    (c2HolderNorm_mono σ (subset_univ _) χ).trans_lt
      (c2HolderNorm_lt_top_of_contDiff_three_compactSupport hσ hσ' hχ hχc)
  have hfirst (i : Fin d) : c0HolderNorm σ S (partialDeriv i χ) < ⊤ := by
    have hf : ContDiff ℝ 1 (partialDeriv i χ) :=
      (hχ.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
    have h := c0HolderNorm_lt_top_of_contDiff_compactSupport hσ hσ' hf
      (hasCompactSupport_partialDeriv i hχc)
    exact (add_le_add (supNorm_mono (subset_univ _) _) (holderSeminorm_mono σ (subset_univ _) _)).trans_lt h
  have hsecond (i j : Fin d) : c0HolderNorm σ S (secondPartial i j χ) < ⊤ :=
    ENNReal.add_lt_top.mpr
      ⟨(secondPartial_supNorm_le_c2HolderNorm i j).trans_lt hχn,
        (secondPartial_holderSeminorm_le_c2HolderNorm i j).trans_lt hχn⟩
  have hR (j : Fin d) : c0HolderNorm σ S (cutoffDriftCoefficient a χ j) < ⊤ := by
    unfold cutoffDriftCoefficient
    refine (c0HolderNorm_finsetSum_le Finset.univ _).trans_lt (ENNReal.sum_lt_top.mpr fun i _ => ?_)
    exact (c0HolderNorm_mul_le _ _).trans_lt
      (ENNReal.mul_lt_top ((c0HolderNorm_add_le _ _).trans_lt
        (ENNReal.add_lt_top.mpr ⟨ha i j, ha j i⟩)) (hfirst i))
  have hC : c0HolderNorm σ S (cutoffValueCoefficient a b χ) < ⊤ := by
    unfold cutoffValueCoefficient
    refine (c0HolderNorm_add_le _ _).trans_lt (ENNReal.add_lt_top.mpr ⟨?_, ?_⟩)
    · refine (c0HolderNorm_finsetSum_le Finset.univ _).trans_lt (ENNReal.sum_lt_top.mpr fun i _ => ?_)
      exact (c0HolderNorm_finsetSum_le Finset.univ _).trans_lt (ENNReal.sum_lt_top.mpr fun j _ =>
        (c0HolderNorm_mul_le _ _).trans_lt (ENNReal.mul_lt_top (ha i j) (hsecond i j)))
    · exact (c0HolderNorm_finsetSum_le Finset.univ _).trans_lt (ENNReal.sum_lt_top.mpr fun i _ =>
        (c0HolderNorm_mul_le _ _).trans_lt (ENNReal.mul_lt_top (hb i) (hfirst i)))
  let C := (c0HolderNorm σ S (cutoffValueCoefficient a b χ)).toReal
  let M := ∑ j, (c0HolderNorm σ S (cutoffDriftCoefficient a χ j)).toReal
  have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  have hC₀ : 0 ≤ C := ENNReal.toReal_nonneg
  refine ⟨M + C, add_nonneg hM hC₀, ?_, ?_⟩
  · intro j
    rw [← ENNReal.ofReal_toReal (hR j).ne]
    apply ENNReal.ofReal_le_ofReal
    refine le_trans (Finset.single_le_sum (f := fun i => (c0HolderNorm σ S (cutoffDriftCoefficient a χ i)).toReal)
      (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ j)) ?_
    exact le_add_of_nonneg_right hC₀
  · rw [← ENNReal.ofReal_toReal hC.ne]
    exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left hM)

end LatticeProb.Elliptic
