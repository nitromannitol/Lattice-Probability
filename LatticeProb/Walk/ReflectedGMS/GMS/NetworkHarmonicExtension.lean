import LatticeProb.Network.Dirichlet
import LatticeProb.Network.Variational

/-!
# The harmonic extension from the complement of a finite set

Let `F` be a finite set of vertices of a locally finite network and `b` boundary values vanishing
on `F`. The vertices of `F` split into the part `accessiblePart G F` from which some vertex outside
`F` is reachable and the closed part, all of whose neighbours lie again in the closed part. The
harmonic extension `harmonicExtension hc F b` solves the Dirichlet problem on the accessible part
with boundary values `b`, and vanishes on the closed part. It is harmonic at every vertex of `F`
and agrees with `b` off `F`; it lies between the bounds of `b`; and by the Dirichlet principle its
energy is at most the energy of every competitor agreeing with `b` off `F`.

With `F` the cells off `A_0 ∪ A_1` and `b` the indicator of `A_1`, this is the function `u` of the
Dirichlet argument for uniform starting points in the GMS invariance principle ("Uniform starting
points for the GMS invariance principle", section "From area fraction to all graph starts", the
written proof of the uniform-start step of GMS Theorem 3.10, arXiv:1807.07515): "The graph off
`A_1` is finite and every component can reach its boundary. The Dirichlet principle and the
competitor ... give (2)."

## Main results

* `netLaplacian_harmonicExtension`: harmonic on `F`.
* `harmonicExtension_eq_of_notMem`: boundary values off `F`.
* `harmonicExtension_nonneg`, `harmonicExtension_le_one`: bounds.
* `energyOn_harmonicExtension_le`: the Dirichlet principle against competitors.
-/

set_option autoImplicit false

namespace ReflectedGMS.GMS

open LatticeProb LatticeProb.Network

section Accessible

variable {V : Type*}

open Classical in
/-- The vertices of `F` from which some vertex outside `F` is reachable. -/
noncomputable def accessiblePart (G : SimpleGraph V) (F : Finset V) : Finset V :=
  F.filter fun x => ∃ w, w ∉ F ∧ G.Reachable x w

open Classical in
theorem accessiblePart_subset (G : SimpleGraph V) (F : Finset V) : accessiblePart G F ⊆ F := by
  unfold accessiblePart
  exact Finset.filter_subset _ _

open Classical in
theorem mem_accessiblePart {G : SimpleGraph V} {F : Finset V} {x : V} :
    x ∈ accessiblePart G F ↔ x ∈ F ∧ ∃ w, w ∉ F ∧ G.Reachable x w := by
  unfold accessiblePart
  exact Finset.mem_filter

theorem boundaryAccessible_accessiblePart (G : SimpleGraph V) (F : Finset V) :
    BoundaryAccessible G (accessiblePart G F) := by
  intro x hx
  obtain ⟨-, w, hw, hr⟩ := mem_accessiblePart.1 hx
  exact ⟨w, fun h => hw (accessiblePart_subset G F h), hr⟩

/-- The neighbours of a vertex of the closed part of `F` lie in the closed part. -/
theorem adj_mem_closedPart {G : SimpleGraph V} {F : Finset V} {x y : V} (hx : x ∈ F)
    (hxA : x ∉ accessiblePart G F) (hxy : G.Adj x y) : y ∈ F ∧ y ∉ accessiblePart G F := by
  have hyF : y ∈ F := by
    by_contra hyF
    exact hxA (mem_accessiblePart.2 ⟨hx, y, hyF, hxy.reachable⟩)
  refine ⟨hyF, fun hyA => hxA ?_⟩
  obtain ⟨-, w, hw, hr⟩ := mem_accessiblePart.1 hyA
  exact mem_accessiblePart.2 ⟨hx, w, hw, hxy.reachable.trans hr⟩

end Accessible

section Extension

variable {V : Type*} {G : SimpleGraph V} [G.LocallyFinite] {c : V → V → ℝ}

/-- The harmonic extension of `b` from the complement of the finite set `F`: the solution of the
Dirichlet problem on the accessible part of `F` with boundary values `b`. -/
noncomputable def harmonicExtension (hc : IsCond G c) (F : Finset V) (b : V → ℝ) : V → ℝ :=
  dirichletSolution hc (accessiblePart G F) (boundaryAccessible_accessiblePart G F) b

theorem harmonicExtension_eq_of_notMem_accessiblePart (hc : IsCond G c) (F : Finset V)
    (b : V → ℝ) {x : V} (hx : x ∉ accessiblePart G F) : harmonicExtension hc F b x = b x :=
  (dirichletSolution_spec hc (accessiblePart G F) (boundaryAccessible_accessiblePart G F) b).2 x hx

/-- Off `F` the harmonic extension takes the boundary values. -/
theorem harmonicExtension_eq_of_notMem (hc : IsCond G c) (F : Finset V) (b : V → ℝ) {x : V}
    (hx : x ∉ F) : harmonicExtension hc F b x = b x :=
  harmonicExtension_eq_of_notMem_accessiblePart hc F b fun h => hx (accessiblePart_subset G F h)

/-- On the closed part of `F` the harmonic extension vanishes. -/
theorem harmonicExtension_eq_zero_of_closed (hc : IsCond G c) {F : Finset V} {b : V → ℝ}
    (hb : ∀ x ∈ F, b x = 0) {x : V} (hx : x ∈ F) (hxA : x ∉ accessiblePart G F) :
    harmonicExtension hc F b x = 0 := by
  rw [harmonicExtension_eq_of_notMem_accessiblePart hc F b hxA]
  exact hb x hx

/-- The harmonic extension is harmonic at every vertex of `F`. -/
theorem netLaplacian_harmonicExtension (hc : IsCond G c) {F : Finset V} {b : V → ℝ}
    (hb : ∀ x ∈ F, b x = 0) {x : V} (hx : x ∈ F) :
    netLaplacian G c (harmonicExtension hc F b) x = 0 := by
  by_cases hxA : x ∈ accessiblePart G F
  · exact (dirichletSolution_spec hc (accessiblePart G F)
      (boundaryAccessible_accessiblePart G F) b).1 x hxA
  · unfold netLaplacian
    refine Finset.sum_eq_zero fun y hy => ?_
    have hyx := adj_mem_closedPart hx hxA ((G.mem_neighborFinset x y).1 hy)
    rw [harmonicExtension_eq_zero_of_closed hc hb hyx.1 hyx.2,
      harmonicExtension_eq_zero_of_closed hc hb hx hxA, sub_self, mul_zero]

/-- The harmonic extension of nonnegative boundary values is nonnegative. -/
theorem harmonicExtension_nonneg (hc : IsCond G c) {F : Finset V} {b : V → ℝ}
    (hb0 : ∀ x, 0 ≤ b x) (x : V) : 0 ≤ harmonicExtension hc F b x := by
  refine superharmonic_minimum_principle hc (accessiblePart G F)
    (boundaryAccessible_accessiblePart G F) (harmonicExtension hc F b) 0 (fun v hv => ?_)
    (fun v hv => ?_) x
  · exact ((dirichletSolution_spec hc (accessiblePart G F)
      (boundaryAccessible_accessiblePart G F) b).1 v hv).le
  · rw [harmonicExtension_eq_of_notMem_accessiblePart hc F b hv]
    exact hb0 v

/-- The harmonic extension of boundary values at most `1` is at most `1`. -/
theorem harmonicExtension_le_one (hc : IsCond G c) {F : Finset V} {b : V → ℝ}
    (hb1 : ∀ x, b x ≤ 1) (x : V) : harmonicExtension hc F b x ≤ 1 := by
  refine subharmonic_maximum_principle hc (accessiblePart G F)
    (boundaryAccessible_accessiblePart G F) (harmonicExtension hc F b) 1 (fun v hv => ?_)
    (fun v hv => ?_) x
  · exact ((dirichletSolution_spec hc (accessiblePart G F)
      (boundaryAccessible_accessiblePart G F) b).1 v hv).ge
  · rw [harmonicExtension_eq_of_notMem_accessiblePart hc F b hv]
    exact hb1 v

/-- **The Dirichlet principle for the harmonic extension.** If `b` vanishes on `F`, the energy of
the harmonic extension over any index set `S` containing `F` and its neighbours is at most the
energy of every function agreeing with `b` off `F`. -/
theorem energyOn_harmonicExtension_le (hc : IsCond G c) {F : Finset V} {b : V → ℝ}
    (hb : ∀ x ∈ F, b x = 0) (S : Finset V) (hFS : F ⊆ S)
    (hnb : ∀ x ∈ F, ∀ y, G.Adj x y → y ∈ S) (φ : V → ℝ) (hφ : ∀ x, x ∉ F → φ x = b x) :
    energyOn G c S (harmonicExtension hc F b) ≤ energyOn G c S φ := by
  classical
  obtain ⟨ψ, hψ⟩ : ∃ ψ : V → ℝ,
      ∀ x, ψ x = if x ∈ F ∧ x ∉ accessiblePart G F then 0 else φ x := ⟨_, fun _ => rfl⟩
  have hψ0 : ∀ x, x ∈ F → x ∉ accessiblePart G F → ψ x = 0 := fun x hx hxA => by
    rw [hψ x, ite_eq_left ⟨hx, hxA⟩]
  have hψφ : ∀ x, ¬ (x ∈ F ∧ x ∉ accessiblePart G F) → ψ x = φ x := fun x hx => by
    rw [hψ x, ite_eq_right hx]
  have hAS : accessiblePart G F ⊆ S := (accessiblePart_subset G F).trans hFS
  have h1 : energyOn G c S (harmonicExtension hc F b) ≤ energyOn G c S ψ := by
    refine dirichlet_principle hc S (accessiblePart G F) (harmonicExtension hc F b) ψ
      (fun x hx => ?_) hAS
      (fun x hx y hxy => hnb x (accessiblePart_subset G F hx) y hxy)
      (fun x hx => (dirichletSolution_spec hc (accessiblePart G F)
        (boundaryAccessible_accessiblePart G F) b).1 x hx)
    by_cases hxF : x ∈ F
    · rw [hψ0 x hxF hx, harmonicExtension_eq_zero_of_closed hc hb hxF hx]
    · rw [hψφ x fun h => hxF h.1, hφ x hxF, harmonicExtension_eq_of_notMem hc F b hxF]
  refine h1.trans ?_
  rw [energyOn_eq_sum, energyOn_eq_sum]
  refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y hy => ?_
  have hxy : G.Adj x y := (G.mem_neighborFinset x y).1 hy
  refine mul_le_mul_of_nonneg_left ?_ (hc.nonneg x y)
  by_cases hx : x ∈ F ∧ x ∉ accessiblePart G F
  · have hy' := adj_mem_closedPart hx.1 hx.2 hxy
    rw [hψ0 x hx.1 hx.2, hψ0 y hy'.1 hy'.2, sub_self, zero_pow two_ne_zero]
    exact sq_nonneg _
  · have hy : ¬ (y ∈ F ∧ y ∉ accessiblePart G F) := fun hy' =>
      hx (adj_mem_closedPart hy'.1 hy'.2 hxy.symm)
    exact le_of_eq (by rw [hψφ x hx, hψφ y hy])

end Extension

end ReflectedGMS.GMS
