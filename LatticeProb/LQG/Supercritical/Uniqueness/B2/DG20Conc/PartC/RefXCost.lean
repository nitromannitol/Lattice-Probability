/- Adapted from Leonardo Bonanno's lean-formalizations (https://github.com/leobon12/lean-formalizations),
   source module SupercriticalLQGUniqueness.B2.DG20Conc.LaneCRefXCost at commit fdb5cad; only the module paths of local imports are changed. -/
import LatticeProb.LQG.Supercritical.Uniqueness.B2.DG20Conc.PartC.RefXGeometry
import LatticeProb.LQG.Supercritical.Uniqueness.B2.DG20Conc.PartC.RefYCost

 

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

namespace SupercriticalLQGUniqueness.B2.DG20Conc
open LQGMetric

def partCRefXMetric (D : ContMetric) : ContMetric :=
  partCConjMetric (D.affine (-1) (by norm_num) 1)

theorem partC_refXMetric_len (D : ContMetric) (ρ : ℝ → ℂ) (a b : ℝ) :
    (partCRefXMetric D).len ρ a b =
      D.len (fun t => partCRefX (ρ t)) a b := by
  rw [partCRefXMetric, partC_conjMetric_len, partC_affineMetric_len]
  congr 1
  funext t
  simp [partCRefX]
  ring

theorem partC_refXMetric_len_reflected (D : ContMetric) (ρ : ℝ → ℂ)
    (a b : ℝ) :
    (partCRefXMetric D).len (fun t => partCRefX (ρ t)) a b =
      D.len ρ a b := by
  rw [partC_refXMetric_len]
  have heq : (fun t => partCRefX (partCRefX (ρ t))) = ρ := by
    funext t
    exact partC_refX_involutive (ρ t)
  rw [heq]

end SupercriticalLQGUniqueness.B2.DG20Conc
