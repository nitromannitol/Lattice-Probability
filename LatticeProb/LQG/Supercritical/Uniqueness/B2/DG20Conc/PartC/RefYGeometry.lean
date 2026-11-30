/- Adapted from Leonardo Bonanno's lean-formalizations (https://github.com/leobon12/lean-formalizations),
   source module SupercriticalLQGUniqueness.B2.DG20Conc.LaneCRefYGeometry at commit fdb5cad; only the module paths of local imports are changed. -/
import LatticeProb.LQG.Supercritical.Uniqueness.B2.DG20Conc.PartC.DisconnectsTransport

 

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

open Set Metric Complex
open scoped ComplexConjugate
namespace SupercriticalLQGUniqueness.B2.DG20Conc
open LQGMetric LQGMetric.DDDF

def partCRefY (z : ℂ) : ℂ := conj z + Complex.I

theorem partC_refY_re (z : ℂ) : (partCRefY z).re = z.re := by
  simp [partCRefY]

theorem partC_refY_im (z : ℂ) : (partCRefY z).im = 1 - z.im := by
  simp [partCRefY]
  ring

theorem partC_refY_involutive (z : ℂ) : partCRefY (partCRefY z) = z := by
  simp [partCRefY, map_add]

theorem partC_refY_continuous : Continuous partCRefY :=
  continuous_conj.add continuous_const

theorem partC_refY_dist (z w : ℂ) :
    dist (partCRefY z) (partCRefY w) = dist z w := by
  simp [partCRefY, dist_eq_norm, ← map_sub]

theorem partC_refY_sphere (c : ℂ) (r : ℝ) :
    partCRefY '' sphere c r = sphere (partCRefY c) r := by
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    simpa only [mem_sphere, partC_refY_dist] using hw
  · intro hz
    refine ⟨partCRefY z, ?_, partC_refY_involutive z⟩
    rw [mem_sphere] at hz ⊢
    have heq := partC_refY_dist (partCRefY z) c
    rw [partC_refY_involutive] at heq
    rw [← heq]
    exact hz

theorem partC_refY_square {z : ℂ}
    (hz : z ∈ (rectAB 1 1).toSet) :
    partCRefY z ∈ (rectAB 1 1).toSet := by
  rw [mem_rectAB_toSet] at hz ⊢
  rw [partC_refY_re, partC_refY_im]
  rcases hz with ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩
  exact ⟨⟨hx0, hx1⟩, ⟨by linarith, by linarith⟩⟩

theorem partC_refY_left {z : ℂ}
    (hz : z ∈ (rectAB 1 1).side₁) :
    partCRefY z ∈ (rectAB 1 1).side₁ := by
  rw [mem_rectAB_side₁] at hz ⊢
  rw [partC_refY_re, partC_refY_im]
  rcases hz with ⟨hx, hy⟩
  rw [mem_Icc] at hy ⊢
  exact ⟨hx, by linarith [hy.2], by linarith [hy.1]⟩

theorem partC_refY_right {z : ℂ}
    (hz : z ∈ (rectAB 1 1).side₂) :
    partCRefY z ∈ (rectAB 1 1).side₂ := by
  rw [mem_rectAB_side₂] at hz ⊢
  rw [partC_refY_re, partC_refY_im]
  rcases hz with ⟨hx, hy⟩
  rw [mem_Icc] at hy ⊢
  exact ⟨hx, by linarith [hy.2], by linarith [hy.1]⟩

end SupercriticalLQGUniqueness.B2.DG20Conc
