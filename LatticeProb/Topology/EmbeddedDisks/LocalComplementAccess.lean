import LatticeProb.Topology.PolygonalChainsAndDisks.BoundaryAccess
import LatticeProb.Topology.EmbeddedDisks.EmbeddedClosedDiskExterior
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Topology.Connected.LocallyPathConnected

/-! # Local access to a complementary component -/

open Set Metric
open scoped Topology

namespace LatticeProb.Topology

/-- A point in the closure of a complementary component of a locally connected compact
plane set can be joined to that component by a compact connected set in any prescribed
open neighborhood. -/
theorem exists_local_access_continuum {K W V : Set ℂ}
    (hK : IsCompact K) (hlc : IsLocallyConnectedSet K)
    (hW : W ∈ connectedComponentsIn Kᶜ) {x : ℂ} (hx : x ∈ closure W)
    (hV : IsOpen V) (hxV : x ∈ V) :
    ∃ (q : ℂ) (P : Set ℂ), q ∈ W ∩ V ∧ IsCompact P ∧ IsConnected P ∧
      x ∈ P ∧ q ∈ P ∧ P ⊆ V ∩ (insert x W) := by
  obtain ⟨β, hβc, hβ1, hβW⟩ := exists_access_curve_of_mem_closure hK hlc hW hx
  have hev : β ⁻¹' V ∈ 𝓝[Icc 0 1] (1 : ℝ) :=
    (hβc 1 (by norm_num)).eventually (hβ1 ▸ hV.mem_nhds hxV)
  obtain ⟨r, hr, hrsub⟩ := Metric.mem_nhdsWithin_iff.mp hev
  let t : ℝ := 1 - min r 1 / 2
  have ht0 : 0 ≤ t := by dsimp [t]; have := min_le_right r 1; linarith
  have ht1 : t < 1 := by dsimp [t]; have : 0 < min r 1 := lt_min hr zero_lt_one; linarith
  have htsub : Icc t 1 ⊆ ball (1 : ℝ) r ∩ Icc 0 1 := by
    intro s hs
    refine ⟨?_, ⟨le_trans ht0 hs.1, hs.2⟩⟩
    rw [mem_ball, Real.dist_eq]
    have hm : min r 1 ≤ r := min_le_left _ _
    have hslo : 1 - s ≤ min r 1 / 2 := by
      have hs0 : t ≤ s := hs.1
      dsimp [t] at hs0
      linarith
    rw [abs_of_nonpos (sub_nonpos.mpr hs.2)]
    linarith
  refine ⟨β t, β '' Icc t 1, ⟨hβW ⟨t, ⟨ht0, ht1⟩, rfl⟩, hrsub (htsub ⟨le_rfl, le_of_lt ht1⟩)⟩,
    (isCompact_Icc.image_of_continuousOn (hβc.mono (fun s hs => (htsub hs).2))),
    (isConnected_Icc (le_of_lt ht1)).image β (hβc.mono (fun s hs => (htsub hs).2)),
    ⟨1, ⟨le_of_lt ht1, le_rfl⟩, hβ1⟩, ⟨t, ⟨le_rfl, le_of_lt ht1⟩, rfl⟩, ?_⟩
  rintro z ⟨s, hs, rfl⟩
  refine ⟨hrsub (htsub hs), ?_⟩
  rcases eq_or_lt_of_le hs.2 with heq | hlt
  · left
    simpa only [heq] using hβ1
  · right
    exact hβW ⟨s, ⟨le_trans ht0 hs.1, hlt⟩, rfl⟩

/-- A boundary point of an embedded disk outside a closed set is accessible from the
complement of their union. -/
theorem exists_embedded_disk_local_access {A B : Set ℂ}
    (e : closedBall (0 : ℂ) 1 ≃ₜ A) (hB : IsClosed B)
    {x : ℂ} (hx : x ∈ frontier A) (hxB : x ∉ B) :
    ∃ (q : ℂ) (P : Set ℂ), q ∈ (A ∪ B)ᶜ ∧ IsCompact P ∧ IsConnected P ∧
      x ∈ P ∧ q ∈ P ∧ P ⊆ Bᶜ ∩ closure Aᶜ := by
  let : LocallyPathConnectedSpace (closedBall (0 : ℂ) 1) :=
    (convex_closedBall (0 : ℂ) 1).locallyPathConnectedSpace
  let : LocallyConnectedSpace A := e.isQuotientMap.isCoinducing.locallyConnectedSpace
  have hlc : IsLocallyConnectedSet A := isLocallyConnectedSet_iff_locallyConnectedSpace.mpr inferInstance
  have hcompact : IsCompact A := by
    have h := isCompact_range (continuous_subtype_val.comp e.continuous)
    have hrange : Set.range (fun z => (e z : ℂ)) = A := by
      ext z
      constructor
      · rintro ⟨w, rfl⟩
        exact (e w).property
      · intro hz
        exact ⟨e.symm ⟨z, hz⟩, by simp⟩
    change IsCompact (Set.range (fun z => (e z : ℂ))) at h
    rwa [hrange] at h
  have hpc := (LatticeProb.complex_embedded_closed_disk_compl_preconnected_unbounded e).1
  have hxcl : x ∈ closure Aᶜ := by
    rw [frontier_eq_closure_inter_closure] at hx
    exact hx.2
  obtain ⟨y, hy⟩ := closure_nonempty_iff.mp ⟨x, hxcl⟩
  have heq : connectedComponentIn Aᶜ y = Aᶜ :=
    Subset.antisymm (connectedComponentIn_subset _ _) (hpc.subset_connectedComponentIn hy subset_rfl)
  have hW : Aᶜ ∈ connectedComponentsIn Aᶜ := ⟨y, hy, heq⟩
  obtain ⟨q, P, hq, hPcomp, hPconn, hxP, hqP, hP⟩ :=
    exists_local_access_continuum hcompact hlc hW hxcl hB.isOpen_compl hxB
  refine ⟨q, P, ?_, hPcomp, hPconn, hxP, hqP, ?_⟩
  · exact fun h => h.elim hq.1 hq.2
  · intro z hz
    obtain ⟨hzB, hzA⟩ := hP hz
    refine ⟨hzB, ?_⟩
    rcases hzA with rfl | hzA
    · exact hxcl
    · exact subset_closure hzA

/-- Two compact connected sets meeting the same component of an open set can be
joined by a compact connected set in any common ambient set containing that component. -/
theorem exists_compact_connected_join_of_component {U S P Q : Set ℂ} (hU : IsOpen U)
    {p q : ℂ} (hpU : p ∈ U) (hqU : q ∈ connectedComponentIn U p)
    (hPS : P ⊆ S) (hQS : Q ⊆ S) (hUS : U ⊆ S)
    (hPc : IsCompact P) (hQc : IsCompact Q) (hPconn : IsConnected P)
    (hQconn : IsConnected Q) (hpP : p ∈ P) (hqQ : q ∈ Q) :
    ∃ T : Set ℂ, IsCompact T ∧ IsConnected T ∧ P ∪ Q ⊆ T ∧ T ⊆ S := by
  let W := connectedComponentIn U p
  have hpW : p ∈ W := mem_connectedComponentIn hpU
  have hWo : IsOpen W := hU.connectedComponentIn
  have hWc : IsConnected W := ⟨⟨p, hpW⟩, isPreconnected_connectedComponentIn⟩
  obtain ⟨γ, hγ⟩ := (hWo.isConnected_iff_isPathConnected.mp hWc).joinedIn p hpW q hqU
  let R : Set ℂ := range γ
  have hRc : IsCompact R := isCompact_range γ.continuous
  have hRconn : IsConnected R := isConnected_range γ.continuous
  have hpR : p ∈ R := ⟨0, γ.source⟩
  have hqR : q ∈ R := ⟨1, γ.target⟩
  have hRS : R ⊆ S := by
    rintro z ⟨t, rfl⟩
    exact hUS (connectedComponentIn_subset U p (hγ t))
  refine ⟨P ∪ R ∪ Q, (hPc.union hRc).union hQc,
    (hPconn.union ⟨p, hpP, hpR⟩ hRconn).union ⟨q, Or.inr hqR, hqQ⟩ hQconn, ?_, ?_⟩
  · intro z hz
    rcases hz with hz | hz
    · exact Or.inl (Or.inl hz)
    · exact Or.inr hz
  · exact union_subset (union_subset hPS hRS) hQS

/-- A continuous interval whose endpoints lie in different components of a set has
an interior point outside the set. -/
theorem exists_interior_point_outside_of_distinct_components {T : Set ℂ} {f : ℝ → ℂ}
    {a b : ℝ} (hab : a < b) (hf : ContinuousOn f (Icc a b))
    (ha : f a ∈ T) (hb : f b ∈ T) (hdiff : f b ∉ connectedComponentIn T (f a)) :
    ∃ t ∈ Ioo a b, f t ∉ T := by
  by_contra hgap
  have hsub : f '' Icc a b ⊆ T := by
    rintro z ⟨t, ht, rfl⟩
    by_cases hta : t = a
    · simpa only [hta] using ha
    by_cases htb : t = b
    · simpa only [htb] using hb
    by_contra hnot
    apply hgap
    exact ⟨t, ⟨lt_of_le_of_ne ht.1 (Ne.symm hta), lt_of_le_of_ne ht.2 htb⟩, hnot⟩
  have hconn : IsPreconnected (f '' Icc a b) := isPreconnected_Icc.image f hf
  have haimage : f a ∈ f '' Icc a b := ⟨a, ⟨le_rfl, hab.le⟩, rfl⟩
  have hbimage : f b ∈ f '' Icc a b := ⟨b, ⟨hab.le, le_rfl⟩, rfl⟩
  exact hdiff (hconn.subset_connectedComponentIn haimage hsub hbimage)

end LatticeProb.Topology
