/- Adapted from Leonardo Bonanno's lean-formalizations (https://github.com/leobon12/lean-formalizations),
   source module SupercriticalLQGUniqueness.B2.DG20Conc.LaneBLongFamily at commit fdb5cad; only the module paths of local imports are changed. -/
import LatticeProb.LQG.Supercritical.Uniqueness.B2.DG20Conc.PartB.LongPlacement
import LatticeProb.LQG.Metric.Papers.DDDF.S6P26Glue2
import Mathlib.Data.Fintype.EquivFin

 







set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set Metric

namespace SupercriticalLQGUniqueness.B2.DG20Conc

open LQGMetric.DDDF

open Classical in
def partBLongRects (R : ℝ) : Finset (Circle × ℂ) :=
  (partBBoundaryBlocks (partBGridRadius R)).biUnion fun b =>
    Finset.univ.image (S6U.siteJ 0 b)

theorem partB_longRects_card_le {R : ℝ} (hR : 24 ≤ R) :
    ((partBLongRects R).card : ℝ) ≤ 44 * R := by
  classical
  have hcard : (partBLongRects R).card ≤
      ∑ b ∈ partBBoundaryBlocks (partBGridRadius R),
        (Finset.univ.image (S6U.siteJ 0 b)).card := Finset.card_biUnion_le
  have hsum :
      (∑ b ∈ partBBoundaryBlocks (partBGridRadius R),
        (Finset.univ.image (S6U.siteJ 0 b)).card) ≤
        4 * (partBBoundaryBlocks (partBGridRadius R)).card := by
    calc
      _ ≤ ∑ _b ∈ partBBoundaryBlocks (partBGridRadius R), 4 := by
        apply Finset.sum_le_sum
        intro b _
        simpa using (Finset.card_image_le :
          (Finset.univ.image (S6U.siteJ 0 b)).card ≤ (Finset.univ : Finset (Fin 4)).card)
      _ = _ := by simp [mul_comm]
  have hreal : ((partBLongRects R).card : ℝ) ≤
      4 * ((partBBoundaryBlocks (partBGridRadius R)).card : ℝ) := by
    exact_mod_cast hcard.trans hsum
  have hb := partB_boundaryBlocks_card_le_linear hR
  nlinarith

 
noncomputable def partBLongEnumerate (R : ℝ) (k : ℕ) : Circle × ℂ :=
  if hk : k < (partBLongRects R).card then
    ((partBLongRects R).equivFin.symm ⟨k, hk⟩ : Circle × ℂ)
  else (1, 0)

theorem partB_longEnumerate_surj (R : ℝ)
    {j : Circle × ℂ} (hj : j ∈ partBLongRects R) :
    ∃ k ∈ Finset.range (partBLongRects R).card,
      partBLongEnumerate R k = j := by
  classical
  let x : (partBLongRects R) := ⟨j, hj⟩
  let k := (partBLongRects R).equivFin x
  refine ⟨k.val, Finset.mem_range.mpr k.isLt, ?_⟩
  simp [partBLongEnumerate, k.isLt, k, x]

end SupercriticalLQGUniqueness.B2.DG20Conc
