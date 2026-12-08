/- Adapted from Leonardo Bonanno's lean-formalizations (https://github.com/leobon12/lean-formalizations),
   source module SupercriticalLQGUniqueness.B2.PfeWeyl.NormalizedLFPP at commit fdb5cad; only the module paths of local imports are changed.
   Declarations, examples and checks that the copied results do not use are omitted.
   Imports of copied modules that this file does not need are replaced by their own imports. -/
module

public import LatticeProb.LQG.Supercritical.Uniqueness.B2.PfeWeyl.LFPPWeyl
public import LatticeProb.LQG.Metric.Metric.WeylScaling
public import LatticeProb.LQG.Metric.Metric.InternalLimitC
public import LatticeProb.LQG.Supercritical.Uniqueness.B2.LscTop.Dilate
public import LatticeProb.LQG.Supercritical.Uniqueness.Frozen.IsLFPPExponent
public import LatticeProb.LQG.Supercritical.Uniqueness.NV1Evidence
public import LatticeProb.LQG.Metric.Field.CircleAvgLaw
public import LatticeProb.LQG.Metric.Field.Measurable
public import LatticeProb.LQG.Metric.Papers.GM.S1.Subseq

@[expose] public section

 




set_option autoImplicit false
noncomputable section

open scoped ENNReal

namespace SupercriticalLQGUniqueness.B2.PfeWeyl

 
def inverseNormalizer (a : Set.Ioi (0 : ℝ)) : Set.Ioi (0 : ℝ) :=
  ⟨(a : ℝ)⁻¹, Set.mem_Ioi.mpr (inv_pos.mpr (Set.mem_Ioi.mp a.property))⟩

 
def normalizedLFPPMetric (ξ : ℝ) (a : Set.Ioi (0 : ℝ))
    (φ : C(ℂ, ℝ)) : LSCMetric :=
  B2.LscTop.smulMetric (inverseNormalizer a) (lfppLSCMetric ξ φ)

@[simp] theorem normalizedLFPPMetric_apply (ξ : ℝ) (a : Set.Ioi (0 : ℝ))
    (φ : C(ℂ, ℝ)) (p : ℂ × ℂ) :
    normalizedLFPPMetric ξ a φ p =
      ENNReal.ofReal ((a : ℝ)⁻¹) * lfppDistance ξ φ p := by
  rw [normalizedLFPPMetric, B2.LscTop.smulMetric_apply,
    lfppLSCMetric_apply]
  rfl

 

theorem normalizedLFPPMetric_toLSCFun (ξ : ℝ) (a : Set.Ioi (0 : ℝ))
    (φ : C(ℂ, ℝ)) (p : ℂ × ℂ) :
    (normalizedLFPPMetric ξ a φ).toLSCFun.1 p = rescaledLFPP ξ a φ p := by
  rw [LSCMetric.toLSCFun_apply, normalizedLFPPMetric_apply]
  rfl

 


end SupercriticalLQGUniqueness.B2.PfeWeyl
