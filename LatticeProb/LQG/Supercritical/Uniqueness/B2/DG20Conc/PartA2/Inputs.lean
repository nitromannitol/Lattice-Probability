/- Adapted from Leonardo Bonanno's lean-formalizations (https://github.com/leobon12/lean-formalizations),
   source module SupercriticalLQGUniqueness.B2.DG20Conc.LaneA2Inputs at commit fdb5cad; only the module paths of local imports are changed. -/
import LatticeProb.LQG.Supercritical.Uniqueness.B2.DG20Conc.PartC.RepairedInputs

 





set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace SupercriticalLQGUniqueness.B2.DG20Conc.PartBInputs

 


def C1UnitBlockGeometry : Prop :=
  PartCRepairedInputs.UnitBlockGeometry
    partCUnitUcross partCUnitUaround partCUnitInner partCUnitOuter

end SupercriticalLQGUniqueness.B2.DG20Conc.PartBInputs
