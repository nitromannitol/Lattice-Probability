import LatticeProb.Network.Basic

/-!
# Increments along walks inside a finite vertex set

For a function `u` on the vertices of a graph and a finite vertex set `P`, the increment
`|u v - u x|` between the endpoints of any walk whose vertices all lie in `P` is at most the total
variation `Σ_{y, y' ∈ P, y ∼ y'} |u y - u y'|` of `u` over the edges inside `P` (each edge counted
in both orientations). The walk is shortened to a path, which uses each edge at most once.

This is the step "Hence `u ≤ C/√J` on all perimeter cells" of the written proof of the
uniform-start step of GMS Theorem 3.10 (arXiv:1807.07515; "Uniform starting points for the GMS
invariance principle", section "From area fraction to all graph starts"): `u` vanishes at a good
cell of the perimeter, the perimeter cells are connected, and `V(s)` is the sum of `|u(H) - u(H')|`
over the edges with both cells on the perimeter.

## Main results

* `abs_sub_le_sum_darts`: the triangle inequality along a walk.
* `abs_sub_le_edgeVariation_of_walk`: the bound by the edge variation inside `P`.
-/

set_option autoImplicit false

namespace ReflectedGMS.GMS

open LatticeProb LatticeProb.Network

variable {V : Type*} {G : SimpleGraph V}

/-- The variation `Σ_{y, y' ∈ P, y ∼ y'} |u y - u y'|` of `u` over the edges inside `P`, each edge
counted in both orientations. -/
noncomputable def edgeVariation (G : SimpleGraph V) (P : Finset V) (u : V → ℝ) : ℝ :=
  ∑ y ∈ P, ∑ y' ∈ P, unitCond G y y' * |u y - u y'|

theorem edgeVariation_nonneg (P : Finset V) (u : V → ℝ) : 0 ≤ edgeVariation G P u :=
  Finset.sum_nonneg fun y _ => Finset.sum_nonneg fun y' _ =>
    mul_nonneg (isCond_unitCond.nonneg y y') (abs_nonneg _)

/-- The triangle inequality along a walk. -/
theorem abs_sub_le_sum_darts (u : V → ℝ) {v x : V} (w : G.Walk v x) :
    |u v - u x| ≤ (w.darts.map fun d => |u d.fst - u d.snd|).sum := by
  induction w with
  | nil => simp
  | cons h p ih =>
    rw [SimpleGraph.Walk.darts_cons, List.map_cons, List.sum_cons]
    exact (abs_sub_le _ _ _).trans (add_le_add le_rfl ih)

/-- **The increment along a walk inside `P`.** If every vertex of a walk from `v` to `x` lies in
`P`, then `|u v - u x|` is at most the variation of `u` over the edges inside `P`. -/
theorem abs_sub_le_edgeVariation_of_walk (u : V → ℝ) (P : Finset V) {v x : V}
    (w : G.Walk v x) (hw : ∀ y ∈ w.support, y ∈ P) :
    |u v - u x| ≤ edgeVariation G P u := by
  classical
  set p := w.bypass
  have hpP : ∀ y ∈ p.support, y ∈ P := fun y hy => hw y (w.support_bypass_subset_support hy)
  have hnodup : p.darts.Nodup :=
    SimpleGraph.Walk.darts_nodup_of_support_nodup w.bypass_isPath.support_nodup
  have hsum := abs_sub_le_sum_darts u p
  rw [← List.sum_toFinset _ hnodup] at hsum
  refine hsum.trans ?_
  have himage : ∑ d ∈ p.darts.toFinset, |u d.fst - u d.snd| =
      ∑ q ∈ p.darts.toFinset.image SimpleGraph.Dart.toProd, unitCond G q.1 q.2 * |u q.1 - u q.2| := by
    rw [Finset.sum_image fun d _ d' _ h => SimpleGraph.Dart.toProd_injective h]
    refine Finset.sum_congr rfl fun d _ => ?_
    show |u d.fst - u d.snd| = unitCond G d.fst d.snd * |u d.fst - u d.snd|
    rw [unitCond, ite_eq_left d.adj, one_mul]
  rw [himage, edgeVariation, ← Finset.sum_product']
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun q hq => ?_)
    (fun q _ _ => mul_nonneg (isCond_unitCond.nonneg q.1 q.2) (abs_nonneg _))
  obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hq
  have hd' := List.mem_toFinset.1 hd
  exact Finset.mem_product.2 ⟨hpP _ (p.dart_fst_mem_support_of_mem_darts hd'),
    hpP _ (p.dart_snd_mem_support_of_mem_darts hd')⟩

end ReflectedGMS.GMS
