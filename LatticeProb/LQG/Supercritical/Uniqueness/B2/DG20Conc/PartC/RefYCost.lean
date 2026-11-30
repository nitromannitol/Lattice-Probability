/- Adapted from Leonardo Bonanno's lean-formalizations (https://github.com/leobon12/lean-formalizations),
   source module SupercriticalLQGUniqueness.B2.DG20Conc.LaneCRefYCost at commit fdb5cad; only the module paths of local imports are changed. -/
import LatticeProb.LQG.Supercritical.Uniqueness.B2.DG20Conc.PartC.RefYGeometry

 

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

namespace SupercriticalLQGUniqueness.B2.DG20Conc
open LQGMetric
open scoped ComplexConjugate

def partCRefYMetric (D : ContMetric) : ContMetric :=
  partCConjMetric (D.affine 1 one_ne_zero Complex.I)

theorem partC_refYMetric_len (D : ContMetric) (ρ : ℝ → ℂ) (a b : ℝ) :
    (partCRefYMetric D).len ρ a b =
      D.len (fun t => partCRefY (ρ t)) a b := by
  rw [partCRefYMetric, partC_conjMetric_len, partC_affineMetric_len]
  congr 1
  funext t
  simp [partCRefY]

theorem partC_refYMetric_len_reflected (D : ContMetric) (ρ : ℝ → ℂ)
    (a b : ℝ) :
    (partCRefYMetric D).len (fun t => partCRefY (ρ t)) a b =
      D.len ρ a b := by
  rw [partC_refYMetric_len]
  have heq : (fun t => partCRefY (partCRefY (ρ t))) = ρ := by
    funext t
    exact partC_refY_involutive (ρ t)
  rw [heq]

end SupercriticalLQGUniqueness.B2.DG20Conc
