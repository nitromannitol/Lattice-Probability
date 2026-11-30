/- Adapted from Leonardo Bonanno's lean-formalizations (https://github.com/leobon12/lean-formalizations),
   source module SupercriticalLQGUniqueness.B2.DG20Conc.LaneCAnnuli at commit fdb5cad; only the module paths of local imports are changed.
   Declarations, examples and checks that the copied results do not use are omitted. -/
import LatticeProb.LQG.Supercritical.Uniqueness.B2.DG20Conc.PartA.Inputs

 









set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set Metric

namespace SupercriticalLQGUniqueness.B2.DG20Conc

open LQGMetric.DDDF

 
def partCUnitBlock : Set ℂ := (rectAB 1 1).toSet

 
def partCUnitNeighborhood : Set ℂ := thickening 1 partCUnitBlock

 
def partCPrimeCross : Set ℂ := closure (partCUnitNeighborhood \ partCUnitBlock)

 
def partCPrimeAround : Set ℂ := partCUnitNeighborhood \ partCUnitBlock

 
def partCPrimeInner : Set ℂ := frontier partCUnitBlock
def partCPrimeOuter : Set ℂ := frontier partCUnitNeighborhood

 
def partCInnerCluster : Set ℂ := Icc (-1 : ℝ) 2 ×ℂ Icc (-1 : ℝ) 2

 
def partCOuterCluster : Set ℂ := Icc (-2 : ℝ) 3 ×ℂ Icc (-2 : ℝ) 3

 
def partCDoublePrimeCross : Set ℂ :=
  partCOuterCluster \ interior partCInnerCluster

 
def partCDoublePrimeAround : Set ℂ :=
  interior partCOuterCluster \ partCInnerCluster

 
def partCDoublePrimeInner : Set ℂ := frontier partCInnerCluster
def partCDoublePrimeOuter : Set ℂ := frontier partCOuterCluster

 
def partCUnitUcross : Bool → Set ℂ
  | false => partCPrimeCross
  | true => partCDoublePrimeCross

def partCUnitUaround : Bool → Set ℂ
  | false => partCPrimeAround
  | true => partCDoublePrimeAround

def partCUnitInner : Bool → Set ℂ
  | false => partCPrimeInner
  | true => partCDoublePrimeInner

def partCUnitOuter : Bool → Set ℂ
  | false => partCPrimeOuter
  | true => partCDoublePrimeOuter

 
theorem partC_unit_around_subset_cross (i : Bool) :
    partCUnitUaround i ⊆ partCUnitUcross i := by
  cases i
  · intro x hx
    exact subset_closure hx
  · intro x hx
    exact ⟨interior_subset hx.1, fun hi => hx.2 (interior_subset hi)⟩

 
end SupercriticalLQGUniqueness.B2.DG20Conc
