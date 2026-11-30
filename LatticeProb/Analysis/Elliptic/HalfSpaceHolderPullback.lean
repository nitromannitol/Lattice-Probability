import LatticeProb.Analysis.Elliptic.HolderDataBounds
import LatticeProb.Analysis.Elliptic.HolderPatchAssembly
import LatticeProb.Analysis.Elliptic.HolderReflectionBound

/-!
# Pullback of half-space Hölder norms

Extend a half-space function across its flat face before composing it
with the chart. This bounds the pullback on any open part of the chart
whose image is in the half-space.
-/

namespace LatticeProb.Elliptic.HolderExtension

open Set
open scoped ENNReal NNReal

variable {d : ℕ}

/-- A fixed coordinate map pulls back a half-space Hölder norm with a uniform bound. -/
theorem exists_c2HolderNorm_comp_halfSpace_le {σ : ℝ} (hσ : 0 < σ) (hσ' : σ < 1)
    (i : Fin d) {D : Set (E d)} (hD : IsOpen D) (hDconv : Convex ℝ D)
    {φ : E d → E d} (hφ : ContDiffOn ℝ 2 φ D)
    (hφn : ∀ j, c2HolderNorm σ D (fun x => φ x j) < ⊤)
    {K : ℝ≥0} (hφLip : LipschitzOnWith K φ D) :
    ∃ C : ℝ, 0 < C ∧ ∀ {S : Set (E d)}, IsOpen S → S ⊆ D → MapsTo φ S (halfSpace i) →
      ∀ {v : E d → ℝ}, ContDiffOn ℝ 2 v (halfSpace i) → c2HolderNorm σ (halfSpace i) v < ⊤ →
      c2HolderNorm σ S (v ∘ φ) ≤ ENNReal.ofReal C * c2HolderNorm σ (halfSpace i) v := by
  obtain ⟨A, hA, hcomp⟩ := c2HolderNorm_comp hσ hσ' D univ hD isOpen_univ hDconv convex_univ
    φ hφ (mapsTo_univ _ _) hφn K hφLip
  obtain ⟨B, hB, hrefl⟩ := halfSpace_reflection_bound i hσ hσ'
  refine ⟨A * B, mul_pos hA hB, ?_⟩
  intro S hS hSD hmap v hv hvn
  obtain ⟨w, hw, heq, hform⟩ := halfSpace_reflection_C2 i hσ hσ' v hv hvn
  have hwn := hrefl v w hv hvn hw heq hform
  have hwf := hwn.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hvn)
  have huv : EqOn (v ∘ φ) (w ∘ φ) S := fun x hx => (heq (hmap hx)).symm
  rw [c2HolderNorm_congr_on_open hS σ huv]
  refine (PatchAssembly.c2HolderNorm_mono σ hSD _).trans
    ((hcomp w hw.contDiffOn hwf).2.trans ?_)
  rw [ENNReal.ofReal_mul hA.le, mul_assoc]
  exact mul_le_mul' le_rfl hwn

end LatticeProb.Elliptic.HolderExtension
