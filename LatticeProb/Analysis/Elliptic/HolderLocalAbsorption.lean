import LatticeProb.Analysis.Elliptic.HolderLocalToGlobal
import LatticeProb.Analysis.Elliptic.HolderCoefficientProduct

/-!
# Patching local estimates with small global errors

Fix a finite cover before choosing the local error coefficient. The
local-to-global norm bound then allows the global error to be absorbed.
-/

namespace LatticeProb.Elliptic

open Set Metric
open scoped ENNReal

variable {d : ℕ}

/-- Local norm estimates on fixed neighborhoods with arbitrarily small
global errors imply a global estimate. -/
theorem exists_c2HolderNorm_le_of_local_errors {ι : Type*} {σ : ℝ} (hσ : 0 < σ) (hσ' : σ < 1)
    {U : Set (Fin d → ℝ)} (hcompact : IsCompact (closure U))
    (r : (Fin d → ℝ) → ℝ) (hr : ∀ p ∈ closure U, 0 < r p)
    (u : ι → (Fin d → ℝ) → ℝ) (N : ι → ℝ≥0∞)
    (hfinite : ∀ z, c2HolderNorm σ U (u z) < ⊤)
    (hlocal : ∀ p ∈ closure U, ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ z,
      c2HolderNorm σ (U ∩ ball p (r p)) (u z) ≤
        ENNReal.ofReal C * N z + ENNReal.ofReal ε * c2HolderNorm σ U (u z)) :
    ∃ C : ℝ, 0 < C ∧ ∀ z, c2HolderNorm σ U (u z) ≤ ENNReal.ofReal C * N z := by
  classical
  obtain ⟨s, hs, hcover⟩ := exists_c2HolderNorm_le_of_local_cover hcompact r hr
  obtain ⟨K, hK, hKest⟩ := hcover σ hσ hσ'
  let ε := 1 / (2 * K)
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hKε : K * ε = 1 / 2 := by dsimp [ε]; field_simp
  have hchoice (p : s) := hlocal p (hs p p.property) ε hε
  choose A hA hAest using hchoice
  let B := 1 + ∑ p : s, A p
  have hB : 0 < B := by
    dsimp [B]
    have hsum : 0 ≤ ∑ p : s, A p := Finset.sum_nonneg fun p _ => hA p
    positivity
  have hAB (p : s) : A p ≤ B := by
    have h := Finset.single_le_sum (f := A) (fun q _ => hA q) (Finset.mem_univ p)
    exact h.trans (le_add_of_nonneg_left zero_le_one)
  refine ⟨2 * (K * B), by positivity, ?_⟩
  intro z
  have hpatch (p : Fin d → ℝ) (hp : p ∈ s) :
      c2HolderNorm σ (U ∩ ball p (r p)) (u z) ≤
        ENNReal.ofReal B * N z + ENNReal.ofReal ε * c2HolderNorm σ U (u z) :=
    (hAest ⟨p, hp⟩ z).trans (add_le_add (mul_le_mul' (ENNReal.ofReal_le_ofReal (hAB ⟨p, hp⟩)) le_rfl) le_rfl)
  have h := hKest (u z) _ hpatch
  rw [mul_add, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul hK.le,
    ← ENNReal.ofReal_mul hK.le, hKε] at h
  have habs := le_of_le_add_ofReal_mul_self (hfinite z) (by norm_num) (by norm_num) h
  rw [show 1 / (1 - (1 / 2 : ℝ)) = 2 by norm_num, ← mul_assoc, ← ENNReal.ofReal_mul (by norm_num)] at habs
  exact habs

end LatticeProb.Elliptic
