import LatticeProb.Walk.GraphClocks.LineConnectedCellWalkRange
import LatticeProb.Walk.CellWalks.CellConfigBoundaryTarget
import LatticeProb.Walk.ReflectedGMS.GMS.WalkExitLawSeparation

/-!
# The simple random walk on the cells leaves every bounded set

On a cell configuration which is connected along horizontal and vertical lines (GMS,
arXiv:1807.07515, Theorem 1.16, hypothesis (3)) the simple random walk on the cells visits
infinitely many cells almost surely (`CellConfigWalk.ae_infinite_range_of_lineConnected`), while a
bounded set meets only finitely many cells by local finiteness (GMS, Definition 1.15). Hence the
walk visits a cell disjoint from any given bounded set, from every starting cell: the hypothesis
`LeavesBoundedSets` holds almost surely under connectedness along lines.

## Main results

* `CellConfig.leavesBoundedSets_of_lineConnected`.
* `ae_leavesBoundedSets`.
-/

set_option autoImplicit false

open MeasureTheory Set Filter

namespace ReflectedGMS.GMS

/-- On a line-connected cell configuration the simple random walk on the cells leaves every
bounded set almost surely, from every starting cell. -/
theorem CellConfig.leavesBoundedSets_of_lineConnected {H : CellConfig}
    (hH : H.IsCellConfiguration) (hL : H.LineConnected) : H.LeavesBoundedSets := by
  intro K₀ Q hQ B hB
  have hfin := LatticeProb.CellConfigBoundary.finite_cells_meeting H hH hB.isCompact_closure
  filter_upwards [LatticeProb.CellConfigWalk.ae_infinite_range_of_lineConnected H hH hL hQ]
    with ω hω
  have hsub : ¬ (Set.range ω ⊆
      {K : H.cells | ((K.1 : Set Plane) ∩ closure B).Nonempty}) := fun h =>
    hω (hfin.subset h)
  obtain ⟨_, ⟨n, rfl⟩, hn⟩ := Set.not_subset.1 hsub
  refine ⟨n, Set.disjoint_left.2 fun x hx hxB => hn ?_⟩
  exact (show (((ω n).1 : Set Plane) ∩ closure B).Nonempty from
    ⟨x, hx, subset_closure hxB⟩)

/-- Under connectedness along lines, almost surely the simple random walk on the cells leaves
every bounded set, from every starting cell. -/
theorem ae_leavesBoundedSets {μ : Measure GMSSpace} (hCL : ConnectedAlongLines μ) :
    ∀ᵐ H ∂μ, H.1.LeavesBoundedSets := by
  filter_upwards [hCL] with H hH
  exact CellConfig.leavesBoundedSets_of_lineConnected H.2 hH

end ReflectedGMS.GMS
