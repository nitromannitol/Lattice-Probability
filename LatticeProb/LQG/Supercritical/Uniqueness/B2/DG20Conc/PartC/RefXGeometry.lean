/- Adapted from Leonardo Bonanno's lean-formalizations (https://github.com/leobon12/lean-formalizations),
   source module SupercriticalLQGUniqueness.B2.DG20Conc.LaneCRefXGeometry at commit fdb5cad; only the module paths of local imports are changed. -/
import LatticeProb.LQG.Supercritical.Uniqueness.B2.DG20Conc.PartC.RefYGeometry

 

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

open Set Metric Complex
open scoped ComplexConjugate
namespace SupercriticalLQGUniqueness.B2.DG20Conc
open LQGMetric LQGMetric.DDDF

def partCRefX (z : ℂ) : ℂ := 1 - conj z

theorem partC_refX_re (z : ℂ) : (partCRefX z).re = 1 - z.re := by
  simp [partCRefX]

theorem partC_refX_im (z : ℂ) : (partCRefX z).im = z.im := by
  simp [partCRefX]

theorem partC_refX_involutive (z : ℂ) : partCRefX (partCRefX z) = z := by
  simp [partCRefX, map_sub]

theorem partC_refX_continuous : Continuous partCRefX :=
  continuous_const.sub continuous_conj

theorem partC_refX_dist (z w : ℂ) :
    dist (partCRefX z) (partCRefX w) = dist z w := by
  simp [partCRefX, dist_eq_norm, ← map_sub, sub_sub_sub_cancel_left]
  rw [norm_sub_rev]

theorem partC_refX_sphere (c : ℂ) (r : ℝ) :
    partCRefX '' sphere c r = sphere (partCRefX c) r := by
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    simpa only [mem_sphere, partC_refX_dist] using hw
  · intro hz
    refine ⟨partCRefX z, ?_, partC_refX_involutive z⟩
    rw [mem_sphere] at hz ⊢
    have heq := partC_refX_dist (partCRefX z) c
    rw [partC_refX_involutive] at heq
    rw [← heq]
    exact hz

theorem partC_refX_square {z : ℂ}
    (hz : z ∈ (rectAB 1 1).toSet) :
    partCRefX z ∈ (rectAB 1 1).toSet := by
  rw [mem_rectAB_toSet] at hz ⊢
  rw [partC_refX_re, partC_refX_im]
  rcases hz with ⟨⟨hx0, hx1⟩, hy⟩
  exact ⟨⟨by linarith, by linarith⟩, hy⟩

theorem partC_refX_left_to_right {z : ℂ}
    (hz : z ∈ (rectAB 1 1).side₁) :
    partCRefX z ∈ (rectAB 1 1).side₂ := by
  rw [mem_rectAB_side₁] at hz
  rw [mem_rectAB_side₂, partC_refX_re, partC_refX_im]
  exact ⟨by linarith [hz.1], hz.2⟩

theorem partC_refX_right_to_left {z : ℂ}
    (hz : z ∈ (rectAB 1 1).side₂) :
    partCRefX z ∈ (rectAB 1 1).side₁ := by
  rw [mem_rectAB_side₂] at hz
  rw [mem_rectAB_side₁, partC_refX_re, partC_refX_im]
  exact ⟨by linarith [hz.1], hz.2⟩

end SupercriticalLQGUniqueness.B2.DG20Conc
