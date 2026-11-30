/- Adapted from Leonardo Bonanno's lean-formalizations (https://github.com/leobon12/lean-formalizations),
   source module SupercriticalLQGUniqueness.B2.DG20Conc.LaneA4RFinal at commit fdb5cad; only the module paths of local imports are changed.
   Declarations, examples and checks that the copied results do not use are omitted. -/
import LatticeProb.LQG.Supercritical.Uniqueness.B2.DG20Conc.PartA4R.Closure
import LatticeProb.LQG.Supercritical.Uniqueness.B2.QPos.QPosClosure
import LatticeProb.LQG.Supercritical.Uniqueness.Frozen.ExistsUnique_isLFPPExponent

 









set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set

namespace SupercriticalLQGUniqueness.B2.DG20Conc

open LQGMetric LQGMetric.DDDF LQGMetric.WhiteNoise

 
theorem partA4ExponentExists_proved : PartA4ExponentExists :=
  fun ξ => (existsUnique_isLFPPExponent ξ).exists

 
theorem partA4_efronFactors_of_partC (hC2 : PartC2StarAt.{0})
    (hInd : PartFineStarIndepCoarse.{0}) :
    ∀ ξ : Ioi (0 : ℝ), ∃ Qψ : PsiParams, PsiSmall Qψ ∧ ∃ p : ℝ, 0 < p ∧ p < 2⁻¹ ∧
      J2Inputs.EfronFactors ξ Qψ p :=
  partA4_efronFactors_of_inputs hC2 hInd partA4ExponentExists_proved
    QPos.dg20ExponentPositive_proved

theorem partA4_dg20QuantileRatio_of_partC (hC2 : PartC2StarAt.{0})
    (hInd : PartFineStarIndepCoarse.{0}) : Iface.DG20QuantileRatio :=
  partA4_dg20QuantileRatio_of_inputs hC2 hInd partA4ExponentExists_proved
    QPos.dg20ExponentPositive_proved

theorem partA4_dg20ExponentRelation_of_partC (hC2 : PartC2StarAt.{0})
    (hInd : PartFineStarIndepCoarse.{0}) : Iface.DG20ExponentRelation :=
  partA4_dg20ExponentRelation_of_inputs hC2 hInd partA4ExponentExists_proved
    QPos.dg20ExponentPositive_proved

theorem partA4_dg20PercEstimate_of_partC (hC2 : PartC2StarAt.{0})
    (hInd : PartFineStarIndepCoarse.{0}) : Iface.DG20PercEstimate' :=
  partA4_dg20PercEstimate_of_inputs hC2 hInd partA4ExponentExists_proved
    QPos.dg20ExponentPositive_proved

end SupercriticalLQGUniqueness.B2.DG20Conc
