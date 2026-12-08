/- Adapted from Leonardo Bonanno's lean-formalizations (https://github.com/leobon12/lean-formalizations),
   source module SupercriticalLQGUniqueness.Uniqueness.BiLipschitz.OneScale.CanonicalH at commit fdb5cad; only the module paths of local imports are changed.
   Declarations, examples and checks that the copied results do not use are omitted.
   Imports of copied modules that this file does not need are replaced by their own imports. -/
module

public import LatticeProb.LQG.Supercritical.Uniqueness.Uniqueness.Positivity.Witnesses.AX9
public import LatticeProb.LQG.Supercritical.Uniqueness.Uniqueness.Toolkit.CountableBase.Annulus
public import LatticeProb.LQG.Metric.Papers.LM.L3_4M6
public import LatticeProb.LQG.Metric.Metric.WeylScaling
public import LatticeProb.LQG.Supercritical.Uniqueness.Uniqueness.BiLipschitz.Barrier.Barrier
public import LatticeProb.LQG.Supercritical.Uniqueness.Frozen.IsLFPPExponent
public import LatticeProb.LQG.Metric.Field.CircleAvgProc
public import LatticeProb.LQG.Metric.Field.CircleAvgRate
public import LatticeProb.LQG.Metric.Papers.GM.S1.Subseq
public import LatticeProb.LQG.Metric.Meas.LocalEvent
public import LatticeProb.LQG.Metric.Field.StandardBorelRange
public import LatticeProb.LQG.Metric.Papers.DG.S3P18R1
public import LatticeProb.LQG.Metric.Papers.DFGPS.L2_17Core2H
public import LatticeProb.LQG.Metric.Field.GFFInvariance
public import Mathlib.Probability.Distributions.Gaussian.Real

@[expose] public section




 


set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

namespace SupercriticalLQGUniqueness.Uniqueness.BiLipschitz.OneScale

open LQGMetric (DistC IsWholePlaneGFF addConst)
open SupercriticalLQGUniqueness

def standardGaussian : Measure ℝ := gaussianReal 0 1

instance : IsProbabilityMeasure standardGaussian := inferInstanceAs
  (IsProbabilityMeasure (gaussianReal 0 1))

theorem gff_prod_fst {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (h : Ω → DistC) (hh : IsWholePlaneGFF h P) :
    IsWholePlaneGFF (fun p : Ω × ℝ => h p.1) (P.prod ν) := by
  have hY : Measurable (fun p : Ω × ℝ => h p.1) := hh.measurable.comp measurable_fst
  have hlaw : (P.prod ν).map (fun p : Ω × ℝ => h p.1) = P.map h := by
    calc
      (P.prod ν).map (fun p : Ω × ℝ => h p.1) =
          ((P.prod ν).map Prod.fst).map h :=
        (Measure.map_map hh.measurable measurable_fst).symm
      _ = P.map h := by rw [Measure.map_fst_prod, measure_univ, one_smul]
  exact LQGMetric.DFGPS.L217.isWholePlaneGFF_of_map_eq hY hh hlaw

def gaussianShift {Ω : Type} (h : Ω → DistC) : Ω × ℝ → DistC :=
  fun p => addConst (h p.1) p.2

theorem gff_gaussianShift {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (h : Ω → DistC) (hh : IsWholePlaneGFF h P) :
    IsWholePlaneGFF (gaussianShift h) (P.prod standardGaussian) := by
  exact (gff_prod_fst P standardGaussian h hh).addConst measurable_snd

 
theorem canonical_gaussianShift_isGFFPlusCont {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (h : Ω → DistC) (hh : IsWholePlaneGFF h P) :
    LQGMetric.IsGFFPlusCont (id : DistC → DistC)
      ((P.prod standardGaussian).map (gaussianShift h)) := by
  exact LQGMetric.GM.Tight.isGFFPlusCont_of_wp
    (LQGMetric.GM.isWholePlaneGFF_id_map (gff_gaussianShift P h hh))

 
end SupercriticalLQGUniqueness.Uniqueness.BiLipschitz.OneScale
