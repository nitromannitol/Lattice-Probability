import LatticeProb.Topology.ComponentsOfCompactSets.UniqueBoundedComplementFill
import LatticeProb.Topology.ComponentsOfCompactSets.CompactSplit

/-! # Contact components and the boundary of a unique hole -/

open Set Metric Bornology

namespace LatticeProb.Topology

/-- If a compact set and a nonempty closed set have preconnected union, every component
of the compact set meets the closed set. -/
theorem connectedComponentIn_inter_nonempty_of_union_preconnected
    {X : Type*} [TopologicalSpace X] [T2Space X] {T F : Set X}
    (hT : IsCompact T) (hF : IsClosed F) (hFn : F.Nonempty)
    (hTF : IsPreconnected (T ∪ F)) {x : X} (hx : x ∈ T) :
    (connectedComponentIn T x ∩ F).Nonempty := by
  by_contra h
  have hdis : Disjoint (connectedComponentIn T x) F := disjoint_left.mpr (by
    intro y hyT hyF
    exact h ⟨y, hyT, hyF⟩)
  obtain ⟨P, Q, hP, hQ, hPQ, hcover, hPF, hQx⟩ :=
    exists_compact_split hT isClosed_singleton hF (by
      intro S hST hSc hmeet
      obtain ⟨⟨y, hyS, hyx⟩, z, hzS, hzF⟩ := hmeet
      have hxS : x ∈ S := by
        have hy : y = x := mem_singleton_iff.mp hyx
        simpa only [hy] using hyS
      exact disjoint_left.mp hdis (hSc.subset_connectedComponentIn hxS hST hzS) hzF)
  have hxP : x ∈ P := by
    have : x ∈ P ∪ Q := hcover ▸ hx
    rcases this with hp | hq
    · exact hp
    · exact False.elim (disjoint_left.mp hQx hq (mem_singleton x))
  have hsub : T ∪ F ⊆ P ∪ (Q ∪ F) := by
    intro z hz
    rcases hz with hzT | hzF
    · rw [← hcover] at hzT
      rcases hzT with hp | hq
      · exact Or.inl hp
      · exact Or.inr (Or.inl hq)
    · exact Or.inr (Or.inr hzF)
  have hmeet := isPreconnected_closed_iff.mp hTF P (Q ∪ F) hP.isClosed
    (hQ.isClosed.union hF) hsub ⟨x, Or.inl hx, hxP⟩
    (by obtain ⟨y, hy⟩ := hFn; exact ⟨y, Or.inr hy, Or.inr hy⟩)
  obtain ⟨y, _, hyP, hyQF⟩ := hmeet
  rcases hyQF with hyQ | hyF
  · exact disjoint_left.mp hPQ hyP hyQ
  · exact disjoint_left.mp hPF hyP hyF

/-- Every component of the intersection is incident to the unique bounded complementary
component of the union. -/
theorem contact_component_meets_frontier_of_unique_bounded_component
    {A B U : Set ℂ} (hA : IsCompact A) (hB : IsCompact B)
    (hAc : IsConnected A) (hBc : IsConnected B)
    (hAcom : IsPreconnected Aᶜ) (hAu : ¬ IsBounded Aᶜ)
    (hBcom : IsPreconnected Bᶜ) (hBu : ¬ IsBounded Bᶜ)
    (hU : U ∈ connectedComponentsIn (A ∪ B)ᶜ) (hUb : IsBounded U)
    (huniq : ∀ V ∈ connectedComponentsIn (A ∪ B)ᶜ, IsBounded V → V = U)
    {x : ℂ} (hx : x ∈ A ∩ B) :
    (connectedComponentIn (A ∩ B) x ∩ frontier U).Nonempty := by
  have hF : (frontier U ∩ B).Nonempty :=
    (frontier_inter_nonempty_of_bounded_compl_component hA.isClosed hB.isClosed
      hAcom hAu hBcom hBu hU hUb).2
  have h := connectedComponentIn_inter_nonempty_of_union_preconnected
    (hA.inter_right hB.isClosed) (isClosed_frontier.inter hB.isClosed) hF
    (isPreconnected_inter_union_frontier_of_unique_bounded_component
      hA hB hAc hBc hAcom hAu hBcom hBu hU hUb huniq) hx
  obtain ⟨y, hy, hyF, _⟩ := h
  exact ⟨y, hy, hyF⟩


/-- If every component of a set meets a subset, inclusion induces a surjection on
connected components. -/
theorem cardinal_components_le_of_components_meet {X : Type*} [TopologicalSpace X]
    {T F : Set X} (h : ∀ x ∈ T, (connectedComponentIn T x ∩ F).Nonempty) :
    Cardinal.mk (ConnectedComponents T) ≤ Cardinal.mk (ConnectedComponents ↥(T ∩ F)) := by
  let f : ↥(T ∩ F) → T := fun x => ⟨x.1, x.2.1⟩
  have hf : Continuous f := continuous_subtype_val.subtype_mk _
  apply Cardinal.mk_le_of_surjective (f := hf.connectedComponentsMap)
  intro c
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
  obtain ⟨y, hy, hyF⟩ := h x x.2
  rw [connectedComponentIn_eq_image x.2] at hy
  obtain ⟨z, hz, hzval⟩ := hy
  let w : ↥(T ∩ F) := ⟨y, (connectedComponentIn_subset T x.1 (by
    rw [connectedComponentIn_eq_image x.2]
    exact ⟨z, hz, hzval⟩)), hyF⟩
  refine ⟨ConnectedComponents.mk w, ?_⟩
  rw [Continuous.connectedComponentsMap_mk, ConnectedComponents.coe_eq_coe]
  have hzw : z = f w := Subtype.ext hzval
  rw [← hzw]
  exact (connectedComponent_eq hz).symm

/-- The number of contact components is bounded by the number of components of
contact points lying on the boundary of the unique bounded complementary component. -/
theorem cardinal_contact_components_le_frontier_of_unique_bounded_component
    {A B U : Set ℂ} (hA : IsCompact A) (hB : IsCompact B)
    (hAc : IsConnected A) (hBc : IsConnected B)
    (hAcom : IsPreconnected Aᶜ) (hAu : ¬ IsBounded Aᶜ)
    (hBcom : IsPreconnected Bᶜ) (hBu : ¬ IsBounded Bᶜ)
    (hU : U ∈ connectedComponentsIn (A ∪ B)ᶜ) (hUb : IsBounded U)
    (huniq : ∀ V ∈ connectedComponentsIn (A ∪ B)ᶜ, IsBounded V → V = U) :
    Cardinal.mk (ConnectedComponents ↥(A ∩ B)) ≤
      Cardinal.mk (ConnectedComponents ↥((A ∩ B) ∩ frontier U)) := by
  apply cardinal_components_le_of_components_meet
  intro x hx
  exact contact_component_meets_frontier_of_unique_bounded_component
    hA hB hAc hBc hAcom hAu hBcom hBu hU hUb huniq hx

end LatticeProb.Topology
