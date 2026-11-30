/- Adapted from Leonardo Bonanno's lean-formalizations (https://github.com/leobon12/lean-formalizations),
   source module SupercriticalLQGUniqueness.B2.DG20Conc.LaneCUnitGeometry at commit fdb5cad; only the module paths of local imports are changed. -/
import LatticeProb.LQG.Supercritical.Uniqueness.B2.DG20Conc.PartCPrime.Family
import LatticeProb.LQG.Supercritical.Uniqueness.B2.DG20Conc.PartCDoublePrime.Upper
import LatticeProb.LQG.Supercritical.Uniqueness.B2.DG20Conc.PartC.ShortFamily
import LatticeProb.LQG.Supercritical.Uniqueness.B2.DG20Conc.PartC.RepairedInputs

 

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace SupercriticalLQGUniqueness.B2.DG20Conc

open LQGMetric LQGMetric.LFPP LQGMetric.DDDF
open PartCRepairedInputs

theorem partC_prime_rect_annulus_cover :
    RectAnnulusCoverAt partCPrimeCross partCPrimeAround
      partCPrimeInner partCPrimeOuter 3 3 12996 := by
  obtain ⟨Js,us,cs,hsCard,hshort⟩ := partC_unit_short_family
  let Jl : Finset ℕ := Finset.range 36
  let ul : ℕ → Circle := fun j => if h : j < 36 then
    partCPrimeFamilyU ⟨j,h⟩ else 1
  let cl : ℕ → ℂ := fun j => if h : j < 36 then
    partCPrimeFamilyC ⟨j,h⟩ else 0
  refine ⟨Js,Jl,us,ul,cs,cl,hsCard,?_,?_⟩
  · norm_num [Jl]
  · intro ξ f hf a b
    constructor
    · exact hshort false ξ f a
    · intro hlarge
      obtain ⟨j,hj⟩ := partC_prime_long_family_imp hf
        (by norm_num : (36 : ℝ) ≤ 12996) hlarge
      exact ⟨j.val, Finset.mem_range.mpr j.isLt,
        by simpa [ul,cl,j.isLt] using hj⟩

theorem partC_double_prime_rect_annulus_cover :
    RectAnnulusCoverAt partCDoublePrimeCross partCDoublePrimeAround
      partCDoublePrimeInner partCDoublePrimeOuter 3 0 12996 := by
  obtain ⟨Js,us,cs,hsCard,hshort⟩ := partC_unit_short_family
  let Jl : Finset ℕ := Finset.range 12
  let ul : ℕ → Circle := fun j => if h : j < 12 then
    partCTwelveMotionU ⟨j,h⟩ else 1
  let cl : ℕ → ℂ := fun j => if h : j < 12 then
    partCTwelveMotionC ⟨j,h⟩ else 0
  refine ⟨Js,Jl,us,ul,cs,cl,hsCard,?_,?_⟩
  · norm_num [Jl]
  · intro ξ f hf a b
    constructor
    · exact hshort true ξ f a
    · intro hlarge
      obtain ⟨j,hj⟩ := partC_double_prime_long_mrect_imp hf
        (by norm_num : (12 : ℝ) ≤ 12996) hlarge
      exact ⟨j.val, Finset.mem_range.mpr j.isLt,
        by simpa [ul,cl,j.isLt] using hj⟩

theorem partC_unit_block_geometry :
    UnitBlockGeometry partCUnitUcross partCUnitUaround
      partCUnitInner partCUnitOuter := by
  refine ⟨12996, by norm_num, ?_⟩
  intro i
  cases i
  · simpa [partCUnitUcross, partCUnitUaround,
      partCUnitInner, partCUnitOuter] using partC_prime_rect_annulus_cover
  · simpa [partCUnitUcross, partCUnitUaround,
      partCUnitInner, partCUnitOuter] using partC_double_prime_rect_annulus_cover

end SupercriticalLQGUniqueness.B2.DG20Conc
