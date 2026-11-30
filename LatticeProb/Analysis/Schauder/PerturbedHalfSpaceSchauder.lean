import LatticeProb.Analysis.Elliptic.HalfSpaceCoefficientAbsorption
import LatticeProb.Analysis.Schauder.FrozenHalfSpaceSchauder

/-!
# The half-space estimate with small principal perturbations

The frozen principal estimate and Hölder interpolation control the
operator with nearby principal coefficients and bounded lower-order terms.
-/

namespace LatticeProb.Analysis.Schauder

open Set LatticeProb.Elliptic LatticeProb.Elliptic.HolderExtension
open scoped ENNReal NNReal

variable {d : ℕ}

/-- The allowable leading error is uniform in factors whose norms and
inverse norms are bounded, and independent of the lower-order coefficient bound. -/
theorem exists_c2HolderNorm_halfSpace_le_of_frozen_model {σ : ℝ}
    (hσ : 0 < σ) (hσ' : σ < 1) (K : ℝ≥0)
    (hmodel : ∃ C : ℝ, 0 < C ∧ ∀ (i : Fin d) (u : E d → ℝ),
      ContDiff ℝ 2 u → HasCompactSupport u → (∀ x, x i = 0 → u x = 0) →
      c2HolderNorm σ (halfSpace i) u ≤ ENNReal.ofReal C *
        (supNorm (halfSpace i) u + c0HolderNorm σ (halfSpace i) (laplacian u))) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (i : Fin d) (B : ℝ), 0 ≤ B → ∃ C : ℝ, 0 < C ∧
      ∀ (T : E d ≃L[ℝ] E d), ‖T.toContinuousLinearMap‖ ≤ (K : ℝ) →
      ‖T.symm.toContinuousLinearMap‖ ≤ (K : ℝ) →
      ∀ {u g : E d → ℝ}, ContDiff ℝ 2 u → HasCompactSupport u →
      (∀ x, x i = 0 → u x = 0) → c2HolderNorm σ (halfSpace i) u < ⊤ →
      ∀ (a : Fin d → Fin d → E d → ℝ) (b : Fin d → E d → ℝ) (c : E d → ℝ),
      (∀ j k, c0HolderNorm σ (halfSpace i) (a j k) ≤ ENNReal.ofReal δ) →
      (∀ j, c0HolderNorm σ (halfSpace i) (b j) ≤ ENNReal.ofReal B) →
      c0HolderNorm σ (halfSpace i) c ≤ ENNReal.ofReal B →
      EqOn
        (fun x => ∑ j, ∑ k, (∑ l, T (Pi.single l 1) j * T (Pi.single l 1) k) *
          secondPartial j k u x)
        (g + (∑ j, ∑ k, a j k * secondPartial j k u) +
          ((∑ j, b j * partialDeriv j u) + c * u)) (halfSpace i) →
      c2HolderNorm σ (halfSpace i) u ≤ ENNReal.ofReal C *
        (supNorm (halfSpace i) u + c0HolderNorm σ (halfSpace i) g) := by
  obtain ⟨M, hM, hFroz⟩ := exists_c2HolderNorm_halfSpace_le_of_constant_principal (d := d) hσ.le K hmodel
  let δ := 1 / (4 * M)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  refine ⟨δ, hδ, ?_⟩
  intro i B hB
  obtain ⟨C, hC, habs⟩ := exists_c2HolderNorm_halfSpace_le_of_coefficient_errors i hσ hσ' hM hB
  refine ⟨C, hC, ?_⟩
  intro T hT hT' u g hu huc htrace hn a b c ha hb hc heq
  let S := halfSpace i
  let L (j k : Fin d) := ∑ l, T (Pi.single l 1) j * T (Pi.single l 1) k
  let F (x : E d) := ∑ j, ∑ k, L j k * secondPartial j k u x
  have hFsum : F = ∑ j, ∑ k, (fun _ => L j k) * secondPartial j k u := by
    funext x
    simp only [F, Finset.sum_apply, Pi.mul_apply]
  have hFfinite : c0HolderNorm σ S F < ⊤ := by
    rw [hFsum]
    refine (c0HolderNorm_finsetSum_le Finset.univ _).trans_lt (ENNReal.sum_lt_top.mpr fun j _ => ?_)
    refine (c0HolderNorm_finsetSum_le Finset.univ _).trans_lt (ENNReal.sum_lt_top.mpr fun k _ => ?_)
    refine (c0HolderNorm_mul_le _ _).trans_lt (ENNReal.mul_lt_top ?_ ?_)
    · exact (c0HolderNorm_const_le _).trans_lt ENNReal.ofReal_lt_top
    · exact ENNReal.add_lt_top.mpr
        ⟨(secondPartial_supNorm_le_c2HolderNorm _ _).trans_lt hn,
          (secondPartial_holderSeminorm_le_c2HolderNorm _ _).trans_lt hn⟩
  have hsup : supNorm S u < ⊤ := supNorm_le_c2HolderNorm.trans_lt hn
  exact habs hu.contDiffOn hn a b c ha hb hc
    (hFroz i T hT hT' hu huc htrace hsup hFfinite (fun _ _ => rfl)) heq

end LatticeProb.Analysis.Schauder
