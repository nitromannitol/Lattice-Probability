import LatticeProb.Bonanno.ReflectedGMS.GMS.CodingDef

/-!
# The cells on the boundary of a square around a point

For a point `z` of the plane let `ρ(x) = max(|x₀ - z₀|, |x₁ - z₁|)` be the sup-norm distance from
`z`, so that `Q_s = {ρ ≤ s}` is the closed square of half-side `s` centred at `z`. For a cell
configuration `H` let `P_s` be the cells meeting the boundary `{ρ = s}` of `Q_s` and `R_s` the cells
contained in the open square `{ρ < s}`.

This is the geometric part of the step "The cells touching each side form a connected subgraph by
Theorem 1.16(3), and the sets for adjacent sides share a cell at the corner. Hence `u ≤ C/√J` on
all perimeter cells. Every graph path from `H_z` to `A_1` meets a perimeter cell since its
successive intersecting connected cells have connected union." of the written proof of the
uniform-start step of GMS Theorem 3.10 (arXiv:1807.07515; "Uniform starting points for the GMS
invariance principle", section "From area fraction to all graph starts").

## Main results

* `mem_innerCells_or_boundaryCells`: a cell meeting the open square lies inside it or meets its
  boundary (cells are connected).
* `adj_mem_innerCells_or_boundaryCells`: every neighbour of a cell of `R_s` lies in `R_s ∪ P_s`.
* `reachable_boundaryCells`: if `H` is connected along horizontal and vertical lines, the cells of
  `P_s` induce a connected subgraph.
* `exists_walk_boundaryCells`: any two cells of `P_s` are joined by a walk inside `P_s`.
-/

set_option autoImplicit false

open Set

namespace ReflectedGMS.GMS

/-- The sup-norm distance `max(|x₀ - z₀|, |x₁ - z₁|)` from `z` to `x`. -/
noncomputable def boxRadius (z x : Plane) : ℝ := max |x 0 - z 0| |x 1 - z 1|

theorem continuous_boxRadius (z : Plane) : Continuous (boxRadius z) := by
  unfold boxRadius
  fun_prop

@[simp] theorem boxRadius_self (z : Plane) : boxRadius z z = 0 := by
  simp [boxRadius]

theorem boxRadius_nonneg (z x : Plane) : 0 ≤ boxRadius z x :=
  (abs_nonneg _).trans (le_max_left _ _)

/-- The sup-norm distance is `1`-Lipschitz for the Euclidean distance. -/
theorem abs_boxRadius_sub_le (z x y : Plane) : |boxRadius z x - boxRadius z y| ≤ dist x y := by
  have h0 : |x 0 - y 0| ≤ dist x y := by simpa [Real.dist_eq] using PiLp.dist_apply_le x y 0
  have h1 : |x 1 - y 1| ≤ dist x y := by simpa [Real.dist_eq] using PiLp.dist_apply_le x y 1
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le ?_ ?_)
  · have h := abs_abs_sub_abs_le_abs_sub (x 0 - z 0) (y 0 - z 0)
    rw [sub_sub_sub_cancel_right] at h
    exact h.trans h0
  · have h := abs_abs_sub_abs_le_abs_sub (x 1 - z 1) (y 1 - z 1)
    rw [sub_sub_sub_cancel_right] at h
    exact h.trans h1

theorem boxRadius_le_dist (z x : Plane) : boxRadius z x ≤ dist z x := by
  have h := abs_boxRadius_sub_le z x z
  rw [boxRadius_self, sub_zero, abs_of_nonneg (boxRadius_nonneg z x), dist_comm] at h
  exact h

theorem exists_point (a b : ℝ) : ∃ x : Plane, x 0 = a ∧ x 1 = b :=
  ⟨WithLp.toLp 2 ![a, b], by simp, by simp⟩

namespace CellConfig

variable (H : CellConfig)

/-- `P_s`: the cells meeting the boundary `{ρ = s}` of the square `Q_s` centred at `z`. -/
def boundaryCells (z : Plane) (s : ℝ) : Set H.cells :=
  {K | ∃ x ∈ ((K : Cell) : Set Plane), boxRadius z x = s}

/-- `R_s`: the cells contained in the open square `{ρ < s}` centred at `z`. -/
def innerCells (z : Plane) (s : ℝ) : Set H.cells :=
  {K | ∀ x ∈ ((K : Cell) : Set Plane), boxRadius z x < s}

variable {H}

/-- A cell meeting the open square `{ρ < s}` lies inside it or meets its boundary, since cells are
connected. -/
theorem mem_innerCells_or_boundaryCells (hH : H.IsCellConfiguration) {z : Plane} {s : ℝ}
    {K : H.cells} {x : Plane} (hx : x ∈ ((K : Cell) : Set Plane)) (hxs : boxRadius z x < s) :
    K ∈ H.innerCells z s ∪ H.boundaryCells z s := by
  by_cases hK : K ∈ H.innerCells z s
  · exact Or.inl hK
  · right
    obtain ⟨y, hy, hys⟩ : ∃ y ∈ ((K : Cell) : Set Plane), s ≤ boxRadius z y := by
      by_contra hcon
      exact hK fun y hy => lt_of_not_ge fun h => hcon ⟨y, hy, h⟩
    obtain ⟨w, hw, hws⟩ := (hH.isConnected K.1 K.2).isPreconnected.intermediate_value hx hy
      (continuous_boxRadius z).continuousOn ⟨hxs.le, hys⟩
    exact ⟨w, hw, hws⟩

/-- The cell containing the centre lies in `R_s ∪ P_s` for `s > 0`. -/
theorem mem_innerCells_or_boundaryCells_of_mem (hH : H.IsCellConfiguration) {z : Plane}
    {s : ℝ} (hs : 0 < s) {K : H.cells} (hz : z ∈ ((K : Cell) : Set Plane)) :
    K ∈ H.innerCells z s ∪ H.boundaryCells z s :=
  mem_innerCells_or_boundaryCells hH hz (by rw [boxRadius_self]; exact hs)

/-- Every neighbour of a cell inside the open square lies inside it or meets its boundary. -/
theorem adj_mem_innerCells_or_boundaryCells (hH : H.IsCellConfiguration) {z : Plane} {s : ℝ}
    {K K' : H.cells} (hK : K ∈ H.innerCells z s) (hadj : H.graph.Adj K K') :
    K' ∈ H.innerCells z s ∪ H.boundaryCells z s := by
  obtain ⟨x, hxK, hxK'⟩ := hH.adj_inter K.1 K'.1 hadj.2.1
  exact mem_innerCells_or_boundaryCells hH hxK' (hK x hxK)

theorem boxRadius_eq_of_abs_one {z x : Plane} {s : ℝ} (h0 : |x 0 - z 0| ≤ s)
    (h1 : |x 1 - z 1| = s) : boxRadius z x = s := by
  rw [boxRadius, h1]
  exact max_eq_right h0

theorem boxRadius_eq_of_abs_zero {z x : Plane} {s : ℝ} (h0 : |x 0 - z 0| = s)
    (h1 : |x 1 - z 1| ≤ s) : boxRadius z x = s := by
  rw [boxRadius, h0]
  exact max_eq_left h1

/-- A side of the square whose cells induce a connected subgraph: any two cells meeting it are
joined inside `P_s`. -/
theorem reachable_of_side (z : Plane) (s : ℝ) {A : Set Plane}
    (hA : A ⊆ {x | boxRadius z x = s}) (hconn : (H.inducedGraph A).Connected) {K K' : H.cells}
    (hK : ((K : Set Plane) ∩ A).Nonempty) (hK' : ((K' : Set Plane) ∩ A).Nonempty)
    (hKP : K ∈ H.boundaryCells z s) (hK'P : K' ∈ H.boundaryCells z s) :
    (H.graph.induce (H.boundaryCells z s)).Reachable ⟨K, hKP⟩ ⟨K', hK'P⟩ := by
  have hsub : {K : H.cells | ((K : Set Plane) ∩ A).Nonempty} ⊆ H.boundaryCells z s :=
    fun K ⟨x, hxK, hxA⟩ => ⟨x, hxK, hA hxA⟩
  exact (hconn.preconnected ⟨K, hK⟩ ⟨K', hK'⟩).map
    (SimpleGraph.induceHomOfLE (G := H.graph) hsub).toHom

/-- **The boundary cells of a square are connected.** If the cell configuration is connected along
horizontal and vertical lines, the cells meeting the boundary of the square `Q_s(z)`, `s > 0`,
induce a connected subgraph: the cells meeting each side are connected, and adjacent sides share
the cells containing their common corner. -/
theorem reachable_boundaryCells (hH : H.IsCellConfiguration) (hL : H.LineConnected) (z : Plane)
    {s : ℝ} (hs : 0 < s) (K K' : H.boundaryCells z s) :
    (H.graph.induce (H.boundaryCells z s)).Reachable K K' := by
  have cellAt : ∀ x : Plane, ∃ K : H.cells, x ∈ ((K : Cell) : Set Plane) := by
    intro x
    have hx : x ∈ ⋃ K ∈ H.cells, (K : Set Plane) := by rw [hH.iUnion_eq_univ]; trivial
    obtain ⟨K, hK, hxK⟩ := Set.mem_iUnion₂.1 hx
    exact ⟨⟨K, hK⟩, hxK⟩
  have hab : z 0 - s < z 0 + s := by linarith
  have hab' : z 1 - s < z 1 + s := by linarith
  -- the four sides
  have hB : horizontal (z 0 - s) (z 0 + s) (z 1 - s) ⊆ {x | boxRadius z x = s} := by
    intro x ⟨h1, h2, h3⟩
    refine boxRadius_eq_of_abs_one (abs_le.2 ⟨by linarith, by linarith⟩) ?_
    rw [h3, show z 1 - s - z 1 = -s by ring, abs_neg, abs_of_pos hs]
  have hT : horizontal (z 0 - s) (z 0 + s) (z 1 + s) ⊆ {x | boxRadius z x = s} := by
    intro x ⟨h1, h2, h3⟩
    refine boxRadius_eq_of_abs_one (abs_le.2 ⟨by linarith, by linarith⟩) ?_
    rw [h3, show z 1 + s - z 1 = s by ring, abs_of_pos hs]
  have hLt : vertical (z 0 - s) (z 1 - s) (z 1 + s) ⊆ {x | boxRadius z x = s} := by
    intro x ⟨h1, h2, h3⟩
    refine boxRadius_eq_of_abs_zero ?_ (abs_le.2 ⟨by linarith, by linarith⟩)
    rw [h1, show z 0 - s - z 0 = -s by ring, abs_neg, abs_of_pos hs]
  have hRt : vertical (z 0 + s) (z 1 - s) (z 1 + s) ⊆ {x | boxRadius z x = s} := by
    intro x ⟨h1, h2, h3⟩
    refine boxRadius_eq_of_abs_zero ?_ (abs_le.2 ⟨by linarith, by linarith⟩)
    rw [h1, show z 0 + s - z 0 = s by ring, abs_of_pos hs]
  -- the corner cells
  obtain ⟨xbl, hbl0, hbl1⟩ := exists_point (z 0 - s) (z 1 - s)
  obtain ⟨xbr, hbr0, hbr1⟩ := exists_point (z 0 + s) (z 1 - s)
  obtain ⟨xtl, htl0, htl1⟩ := exists_point (z 0 - s) (z 1 + s)
  obtain ⟨Cbl, hCbl⟩ := cellAt xbl
  obtain ⟨Cbr, hCbr⟩ := cellAt xbr
  obtain ⟨Ctl, hCtl⟩ := cellAt xtl
  have hblB : xbl ∈ horizontal (z 0 - s) (z 0 + s) (z 1 - s) :=
    ⟨by linarith, by linarith, hbl1⟩
  have hblL : xbl ∈ vertical (z 0 - s) (z 1 - s) (z 1 + s) :=
    ⟨hbl0, by linarith, by linarith⟩
  have hbrB : xbr ∈ horizontal (z 0 - s) (z 0 + s) (z 1 - s) :=
    ⟨by linarith, by linarith, hbr1⟩
  have hbrR : xbr ∈ vertical (z 0 + s) (z 1 - s) (z 1 + s) :=
    ⟨hbr0, by linarith, by linarith⟩
  have htlL : xtl ∈ vertical (z 0 - s) (z 1 - s) (z 1 + s) :=
    ⟨htl0, by linarith, by linarith⟩
  have htlT : xtl ∈ horizontal (z 0 - s) (z 0 + s) (z 1 + s) :=
    ⟨by linarith, by linarith, htl1⟩
  have hPbl : Cbl ∈ H.boundaryCells z s := ⟨xbl, hCbl, hB hblB⟩
  have hPbr : Cbr ∈ H.boundaryCells z s := ⟨xbr, hCbr, hB hbrB⟩
  have hPtl : Ctl ∈ H.boundaryCells z s := ⟨xtl, hCtl, hT htlT⟩
  -- every boundary cell is reachable from the bottom-left corner cell
  suffices hroot : ∀ K : H.boundaryCells z s,
      (H.graph.induce (H.boundaryCells z s)).Reachable ⟨Cbl, hPbl⟩ K from
    (hroot K).symm.trans (hroot K')
  rintro ⟨K, hKP⟩
  obtain ⟨x, hxK, hxs⟩ := hKP
  have hP : K ∈ H.boundaryCells z s := ⟨x, hxK, hxs⟩
  have hle0 : |x 0 - z 0| ≤ s := by rw [← hxs]; exact le_max_left _ _
  have hle1 : |x 1 - z 1| ≤ s := by rw [← hxs]; exact le_max_right _ _
  rcases le_total |x 1 - z 1| |x 0 - z 0| with h | h
  · have h0 : |x 0 - z 0| = s := by rw [← hxs, boxRadius, max_eq_left h]
    rcases (abs_eq hs.le).1 h0 with h0 | h0
    · -- right side
      have hxR : x ∈ vertical (z 0 + s) (z 1 - s) (z 1 + s) :=
        ⟨by linarith, by linarith [(abs_le.1 hle1).1], by linarith [(abs_le.1 hle1).2]⟩
      exact (reachable_of_side z s hB (hL.1 _ _ _ hab) (K := Cbl) (K' := Cbr)
        ⟨xbl, hCbl, hblB⟩ ⟨xbr, hCbr, hbrB⟩ hPbl hPbr).trans
        (reachable_of_side z s hRt (hL.2 _ _ _ hab') (K := Cbr) (K' := K)
          ⟨xbr, hCbr, hbrR⟩ ⟨x, hxK, hxR⟩ hPbr hP)
    · -- left side
      have hxL : x ∈ vertical (z 0 - s) (z 1 - s) (z 1 + s) :=
        ⟨by linarith, by linarith [(abs_le.1 hle1).1], by linarith [(abs_le.1 hle1).2]⟩
      exact reachable_of_side z s hLt (hL.2 _ _ _ hab') (K := Cbl) (K' := K)
        ⟨xbl, hCbl, hblL⟩ ⟨x, hxK, hxL⟩ hPbl hP
  · have h1 : |x 1 - z 1| = s := by rw [← hxs, boxRadius, max_eq_right h]
    rcases (abs_eq hs.le).1 h1 with h1 | h1
    · -- top side
      have hxT : x ∈ horizontal (z 0 - s) (z 0 + s) (z 1 + s) :=
        ⟨by linarith [(abs_le.1 hle0).1], by linarith [(abs_le.1 hle0).2], by linarith⟩
      exact (reachable_of_side z s hLt (hL.2 _ _ _ hab') (K := Cbl) (K' := Ctl)
        ⟨xbl, hCbl, hblL⟩ ⟨xtl, hCtl, htlL⟩ hPbl hPtl).trans
        (reachable_of_side z s hT (hL.1 _ _ _ hab) (K := Ctl) (K' := K)
          ⟨xtl, hCtl, htlT⟩ ⟨x, hxK, hxT⟩ hPtl hP)
    · -- bottom side
      have hxB : x ∈ horizontal (z 0 - s) (z 0 + s) (z 1 - s) :=
        ⟨by linarith [(abs_le.1 hle0).1], by linarith [(abs_le.1 hle0).2], by linarith⟩
      exact reachable_of_side z s hB (hL.1 _ _ _ hab) (K := Cbl) (K' := K)
        ⟨xbl, hCbl, hblB⟩ ⟨x, hxK, hxB⟩ hPbl hP

/-- **Walks inside the boundary cells.** Under connectedness along lines, any two cells meeting the
boundary of the square `Q_s(z)`, `s > 0`, are joined by a walk of the cell graph all of whose cells
meet that boundary. -/
theorem exists_walk_boundaryCells (hH : H.IsCellConfiguration) (hL : H.LineConnected)
    (z : Plane) {s : ℝ} (hs : 0 < s) {K K' : H.cells} (hK : K ∈ H.boundaryCells z s)
    (hK' : K' ∈ H.boundaryCells z s) :
    ∃ w : H.graph.Walk K K', ∀ y ∈ w.support, y ∈ H.boundaryCells z s := by
  obtain ⟨q⟩ := reachable_boundaryCells hH hL z hs ⟨K, hK⟩ ⟨K', hK'⟩
  have hsupp : ∀ y ∈ (q.map (SimpleGraph.Embedding.induce (H.boundaryCells z s)).toHom).support,
      y ∈ H.boundaryCells z s := by
    intro y hy
    rw [SimpleGraph.Walk.support_map] at hy
    rcases List.mem_map.mp hy with ⟨y', -, rfl⟩
    exact y'.property
  exact ⟨q.map (SimpleGraph.Embedding.induce (H.boundaryCells z s)).toHom, hsupp⟩

end CellConfig

end ReflectedGMS.GMS
