import LatticeProb.Analysis.Elliptic.FlattenedLaplacian
import LatticeProb.Analysis.Elliptic.HolderDefiningGraphProved

/-!
# The domain and closure in flattened boundary coordinates

A graph shear takes the open part of a boundary neighborhood into a
coordinate half-space. The associated homeomorphism also identifies the
closure and the flat face in that neighborhood.
-/

namespace LatticeProb.Elliptic

open Set Filter Metric
open scoped ENNReal Topology

variable {d : ℕ}

/-- A graph shear with a normal-coordinate-independent graph is a homeomorphism. -/
def flattenGraphHomeomorph (i : Fin d) (ε : ℝ) (g : (Fin d → ℝ) → ℝ)
    (hε : ε ^ 2 = 1) (hg : ContDiff ℝ 2 g)
    (hgind : ∀ x t, g (Function.update x i t) = g x) :
    (Fin d → ℝ) ≃ₜ (Fin d → ℝ) where
  toFun := flattenGraph i ε g
  invFun := unflattenGraph i ε g
  left_inv := unflattenGraph_flattenGraph i ε g hε hgind
  right_inv := flattenGraph_unflattenGraph i ε g hε hgind
  continuous_toFun := continuous_iff_continuousAt.mpr fun _ =>
    (contDiffAt_flattenGraph i ε hg.contDiffAt).continuousAt
  continuous_invFun := continuous_iff_continuousAt.mpr fun _ =>
    (contDiffAt_unflattenGraph i ε hg.contDiffAt).continuousAt

/-- A boundary chart identifies the interior, closure and frontier by the sign of the
normal coordinate. -/
theorem exists_boundary_flattening {σ : ℝ} (hσ : 0 < σ) (hσ' : σ < 1)
    {U : Set (Fin d → ℝ)} (hU : IsC2HolderDomain σ U)
    {p : Fin d → ℝ} (hp : p ∈ frontier U) :
    ∃ (i : Fin d) (ε : ℝ) (g : (Fin d → ℝ) → ℝ) (r : ℝ),
      ε ^ 2 = 1 ∧ 0 < r ∧ ContDiff ℝ 2 g ∧ c2HolderNorm σ univ g < ⊤ ∧
      (∀ x t, g (Function.update x i t) = g x) ∧ flattenGraph i ε g p i = 0 ∧
      ∀ x ∈ ball p r,
        (x ∈ U ↔ 0 < flattenGraph i ε g x i) ∧
        (x ∈ closure U ↔ 0 ≤ flattenGraph i ε g x i) ∧
        (x ∈ frontier U ↔ flattenGraph i ε g x i = 0) := by
  obtain ⟨i, g, r, hr, hg, hgn, hgind, hgp, hside⟩ :=
    HolderExtension.definingFunction_local_graph hσ hσ' hU hp
  obtain ⟨ε, hε, hlocal⟩ : ∃ ε : ℝ, ε ^ 2 = 1 ∧
      ∀ x ∈ ball p r, x ∈ U ↔ 0 < flattenGraph i ε g x i := by
    rcases hside with hleft | hright
    · refine ⟨-1, by norm_num, ?_⟩
      intro x hx
      rw [hleft x hx, flattenGraph, Function.update_self]
      constructor <;> intro h <;> linarith
    · refine ⟨1, by norm_num, ?_⟩
      intro x hx
      rw [hright x hx]
      simp only [flattenGraph, Function.update_self, one_mul, sub_pos]
  refine ⟨i, ε, g, r, hε, hr, hg, hgn, hgind, by simp [flattenGraph, hgp], ?_⟩
  let F := flattenGraphHomeomorph i ε g hε hg hgind
  let H : Set (Fin d → ℝ) := {x | 0 < x i}
  have hH : closure H = {x | 0 ≤ x i} := by
    change closure ((fun x : Fin d → ℝ => x i) ⁻¹' Ioi (0 : ℝ)) = _
    rw [← (isOpenMap_eval i).preimage_closure_eq_closure_preimage (continuous_apply i), closure_Ioi]
    rfl
  intro x hx
  have hevent : U =ᶠ[𝓝 x] F ⁻¹' H := by
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy
    exact propext (hlocal y hy)
  have hclose : x ∈ closure U ↔ 0 ≤ flattenGraph i ε g x i := by
    calc
      x ∈ closure U ↔ x ∈ closure (F ⁻¹' H) := by
        simp only [mem_closure_iff_nhdsWithin_neBot, nhdsWithin_eq_iff_eventuallyEqSet.mpr hevent]
      _ ↔ 0 ≤ flattenGraph i ε g x i := by simp only [← F.preimage_closure, hH]; rfl
  refine ⟨hlocal x hx, hclose, ?_⟩
  rw [hU.1.frontier_eq]
  change (x ∈ closure U ∧ x ∉ U) ↔ _
  rw [hclose, hlocal x hx]
  exact ⟨fun h => le_antisymm (le_of_not_gt h.2) h.1,
    fun h => h ▸ ⟨le_rfl, lt_irrefl _⟩⟩

end LatticeProb.Elliptic
