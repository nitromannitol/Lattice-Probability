import LatticeProb.Analysis.Elliptic.FrozenCoefficientAbsorption
import LatticeProb.Analysis.Elliptic.HolderDataBounds
import LatticeProb.Analysis.Elliptic.LinearHolderTransport
import LatticeProb.Analysis.Elliptic.HolderPatchAssembly
import LatticeProb.Analysis.Elliptic.HolderTrace
import LatticeProb.Analysis.Schauder.AlignedCoordinateLaplacian

/-!
# The half-space estimate for a frozen principal matrix

Transport the half-space Laplacian estimate through a linear equivalence
that preserves the half-space. The constants depend on bounds for the
principal factor and its inverse.
-/

namespace LatticeProb.Analysis.Schauder

open Set LatticeProb.Elliptic LatticeProb.Elliptic.HolderExtension
open scoped ENNReal NNReal

variable {d : ℕ}

/-- A half-space Laplacian estimate gives an estimate with uniform constants
for the principal matrices with uniformly bounded invertible factors. -/
theorem exists_c2HolderNorm_halfSpace_le_of_constant_principal {σ : ℝ} (hσ : 0 ≤ σ)
    (K : ℝ≥0)
    (hmodel : ∃ C : ℝ, 0 < C ∧ ∀ (i : Fin d) (v : E d → ℝ),
      ContDiff ℝ 2 v → HasCompactSupport v → (∀ x, x i = 0 → v x = 0) →
      c2HolderNorm σ (halfSpace i) v ≤ ENNReal.ofReal C *
        (supNorm (halfSpace i) v + c0HolderNorm σ (halfSpace i) (laplacian v))) :
    ∃ C : ℝ, 0 < C ∧ ∀ (i : Fin d) (B : E d ≃L[ℝ] E d),
      ‖B.toContinuousLinearMap‖ ≤ (K : ℝ) → ‖B.symm.toContinuousLinearMap‖ ≤ (K : ℝ) →
      ∀ {u f : E d → ℝ}, ContDiff ℝ 2 u → HasCompactSupport u →
      (∀ x, x i = 0 → u x = 0) → supNorm (halfSpace i) u < ⊤ →
      c0HolderNorm σ (halfSpace i) f < ⊤ →
      (∀ x ∈ halfSpace i, f x =
        ∑ j, ∑ k, (∑ l, B (Pi.single l 1) j * B (Pi.single l 1) k) * secondPartial j k u x) →
      c2HolderNorm σ (halfSpace i) u ≤ ENNReal.ofReal C *
        (supNorm (halfSpace i) u + c0HolderNorm σ (halfSpace i) f) := by
  obtain ⟨M, hM, hLap⟩ := hmodel
  let e := EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin d)
  let L := ‖e.toContinuousLinearMap‖ * ‖e.symm.toContinuousLinearMap‖
  have hL : 0 ≤ L := by dsimp [L]; positivity
  let K' : ℝ≥0 := ⟨K * L, mul_nonneg K.coe_nonneg hL⟩
  let Q := max 1 ((‖e.symm.toContinuousLinearMap‖ * K') ^ σ)
  have hQ : 1 ≤ Q := le_max_left _ _
  have hQpos : 0 < Q := zero_lt_one.trans_le hQ
  obtain ⟨A, hA, htransport⟩ := exists_c2HolderNorm_comp_linearEquiv_le (d := d) hσ K'
  refine ⟨A * (M * Q), by positivity, ?_⟩
  intro i B hB hBinv u f hu huc htrace huM hf heq
  obtain ⟨T, b, hb, hsign, hT, hTinv, hΔ⟩ := exists_halfSpace_aligned_coordinateEquiv i B
  have hT' : ‖T.toContinuousLinearMap‖ ≤ (K' : ℝ) :=
    hT.trans (mul_le_mul_of_nonneg_right hB hL)
  have hTinv' : ‖T.symm.toContinuousLinearMap‖ ≤ (K' : ℝ) :=
    hTinv.trans (mul_le_mul_of_nonneg_right hBinv hL)
  let S := halfSpace i
  let v := u ∘ T
  have hv : ContDiff ℝ 2 v := hu.comp T.contDiff
  have hvc : HasCompactSupport v := huc.comp_homeomorph T.toHomeomorph
  have hmap : MapsTo T S S := by
    intro x hx
    change 0 < T x i
    rw [hsign]
    exact mul_pos hb hx
  have hmapinv : MapsTo T.symm S S := by
    intro x hx
    change 0 < T.symm x i
    have h := hsign (T.symm x)
    rw [T.apply_symm_apply] at h
    exact pos_of_mul_pos_right (h ▸ (show 0 < x i from hx)) hb.le
  have htracev (x : E d) (hx : x i = 0) : v x = 0 := by
    apply htrace
    rw [hsign, hx, mul_zero]
  have hsup : supNorm S v ≤ supNorm S u := by
    exact iSup₂_le fun x hx => le_iSup_of_le (T x) (le_iSup_of_le (hmap hx) le_rfl)
  have hlip : LipschitzWith K' T :=
    T.toContinuousLinearMap.lipschitzWith.weaken (by exact_mod_cast hT')
  have hforcing : EqOn (laplacian v) (f ∘ T) S := by
    intro x hx
    change laplacian (u ∘ T) x = f (T x)
    rw [hΔ u hu x, heq _ (hmap hx)]
  have hF : c0HolderNorm σ S (laplacian v) ≤ ENNReal.ofReal Q * c0HolderNorm σ S f := by
    rw [c0HolderNorm_congr hforcing]
    exact c0HolderNorm_comp_le_of_lipschitzOnWith hσ hf hmap hlip.lipschitzOnWith
  have hcoef : (1 : ℝ≥0∞) ≤ ENNReal.ofReal Q := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hQ
  have hvbound : c2HolderNorm σ S v ≤ ENNReal.ofReal (M * Q) *
      (supNorm S u + c0HolderNorm σ S f) := by
    have hsup' : supNorm S v ≤ ENNReal.ofReal Q * supNorm S u :=
      hsup.trans (by simpa only [one_mul] using mul_le_mul' hcoef (le_refl (supNorm S u)))
    refine (hLap i v hv hvc htracev).trans ?_
    rw [ENNReal.ofReal_mul hM.le, mul_assoc, mul_add (ENNReal.ofReal Q)]
    exact mul_le_mul' le_rfl (add_le_add hsup' hF)
  have hvfin : c2HolderNorm σ S v < ⊤ := hvbound.trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.mpr ⟨huM, hf⟩))
  have hround : v ∘ T.symm = u := funext fun x => by
    change u (T (T.symm x)) = u x
    rw [T.apply_symm_apply]
  rw [← hround]
  refine (htransport T.symm hTinv' hmapinv hv hvfin).trans ?_
  rw [ENNReal.ofReal_mul hA.le, mul_assoc, hround]
  exact mul_le_mul' le_rfl hvbound

end LatticeProb.Analysis.Schauder
