import LatticeProb.Analysis.Elliptic.Dirichlet
import LatticeProb.Analysis.Elliptic.HolderDefiningGraph

/-!
# Laplacian in flattened graph coordinates

The graph shear and its inverse, and the transformation of coordinate derivatives.
-/

open scoped BigOperators Topology

namespace LatticeProb.Elliptic

/-- Flatten a graph, with either orientation in the distinguished coordinate. -/
def flattenGraph {d : ℕ} (i : Fin d) (ε : ℝ) (g : (Fin d → ℝ) → ℝ)
    (x : Fin d → ℝ) : Fin d → ℝ :=
  Function.update x i (ε * (x i - g x))

/-- Undo the graph shear. -/
def unflattenGraph {d : ℕ} (i : Fin d) (ε : ℝ) (g : (Fin d → ℝ) → ℝ)
    (y : Fin d → ℝ) : Fin d → ℝ :=
  Function.update y i (g y + ε * y i)

/-- The coordinate entries of the derivative of the graph shear. -/
noncomputable def graphDerivative {d : ℕ} (i : Fin d) (ε : ℝ) (g : (Fin d → ℝ) → ℝ)
    (x : Fin d → ℝ) (j k : Fin d) : ℝ :=
  if j = i then ε * ((if k = i then 1 else 0) - partialDeriv k g x)
  else if j = k then 1 else 0

/-- The inverse shear after the shear is the identity. -/
theorem unflattenGraph_flattenGraph {d : ℕ} (i : Fin d) (ε : ℝ)
    (g : (Fin d → ℝ) → ℝ) (hε : ε ^ 2 = 1)
    (hg : ∀ x t, g (Function.update x i t) = g x) (x : Fin d → ℝ) :
    unflattenGraph i ε g (flattenGraph i ε g x) = x := by
  classical
  ext j
  by_cases h : j = i
  · subst j
    simp only [unflattenGraph, flattenGraph, Function.update_self, hg]
    linear_combination (x i - g x) * hε
  · simp [unflattenGraph, flattenGraph, Function.update_of_ne h]

/-- The shear after the inverse shear is the identity. -/
theorem flattenGraph_unflattenGraph {d : ℕ} (i : Fin d) (ε : ℝ)
    (g : (Fin d → ℝ) → ℝ) (hε : ε ^ 2 = 1)
    (hg : ∀ x t, g (Function.update x i t) = g x) (x : Fin d → ℝ) :
    flattenGraph i ε g (unflattenGraph i ε g x) = x := by
  classical
  ext j
  by_cases h : j = i
  · subst j
    simp only [unflattenGraph, flattenGraph, Function.update_self, hg]
    linear_combination x i * hε
  · simp [unflattenGraph, flattenGraph, Function.update_of_ne h]

/-- The graph shear is twice continuously differentiable at a smooth graph point. -/
theorem contDiffAt_flattenGraph {d : ℕ} (i : Fin d) (ε : ℝ)
    {g : (Fin d → ℝ) → ℝ} {x : Fin d → ℝ} (hg : ContDiffAt ℝ 2 g x) :
    ContDiffAt ℝ 2 (flattenGraph i ε g) x := by
  have hε : ContDiffAt ℝ 2 (fun _ : Fin d → ℝ => ε) x := contDiffAt_const
  have h := (HolderExtension.contDiff_update_pair i).contDiffAt.comp x
    (contDiffAt_id.prodMk (hε.mul ((contDiff_apply ℝ ℝ i).contDiffAt.sub hg)))
  change ContDiffAt ℝ 2 (fun y => Function.update y i (ε * (y i - g y))) x
  simpa only [Function.comp_def, id_eq] using h

/-- The inverse graph shear is twice continuously differentiable at a smooth graph point. -/
theorem contDiffAt_unflattenGraph {d : ℕ} (i : Fin d) (ε : ℝ)
    {g : (Fin d → ℝ) → ℝ} {x : Fin d → ℝ} (hg : ContDiffAt ℝ 2 g x) :
    ContDiffAt ℝ 2 (unflattenGraph i ε g) x := by
  have hε : ContDiffAt ℝ 2 (fun _ : Fin d → ℝ => ε) x := contDiffAt_const
  have h := (HolderExtension.contDiff_update_pair i).contDiffAt.comp x
    (contDiffAt_id.prodMk (hg.add (hε.mul (contDiff_apply ℝ ℝ i).contDiffAt)))
  change ContDiffAt ℝ 2 (fun y => Function.update y i (g y + ε * y i)) x
  simpa only [Function.comp_def, id_eq] using h


/-- The entries of the graph derivative are the coordinate partial derivatives. -/
theorem partialDeriv_flattenGraph {d : ℕ} (i : Fin d) (ε : ℝ)
    {g : (Fin d → ℝ) → ℝ} {x : Fin d → ℝ}
    (hg : DifferentiableAt ℝ g x) (j k : Fin d) :
    partialDeriv k (fun y => flattenGraph i ε g y j) x =
      graphDerivative i ε g x j k := by
  classical
  by_cases h : j = i
  · subst j
    have he : (fun y => flattenGraph i ε g y i) =
        (fun y : Fin d → ℝ => ε * (y i - g y)) := by
      funext y
      simp [flattenGraph]
    rw [he]
    have hp : DifferentiableAt ℝ (fun y : Fin d → ℝ => y i) x :=
      (ContinuousLinearMap.proj i : (Fin d → ℝ) →L[ℝ] ℝ).differentiableAt
    have hproj : fderiv ℝ (fun y : Fin d → ℝ => y i) x =
        (ContinuousLinearMap.proj i : (Fin d → ℝ) →L[ℝ] ℝ) :=
      (ContinuousLinearMap.proj i : (Fin d → ℝ) →L[ℝ] ℝ).hasFDerivAt.fderiv
    change fderiv ℝ (fun y : Fin d → ℝ => ε * (y i - g y)) x (Pi.single k 1) = _
    have hd : DifferentiableAt ℝ (fun y : Fin d → ℝ => y i - g y) x := hp.sub hg
    rw [fderiv_const_mul hd ε, fderiv_fun_sub hp hg, hproj]
    simp [graphDerivative, partialDeriv, Pi.single_apply, eq_comm]
  · have he : (fun y => flattenGraph i ε g y j) = (fun y : Fin d → ℝ => y j) := by
      funext y
      simp [flattenGraph, Function.update_of_ne h]
    rw [he]
    have hproj : fderiv ℝ (fun y : Fin d → ℝ => y j) x =
        (ContinuousLinearMap.proj j : (Fin d → ℝ) →L[ℝ] ℝ) :=
      (ContinuousLinearMap.proj j : (Fin d → ℝ) →L[ℝ] ℝ).hasFDerivAt.fderiv
    simp only [partialDeriv, hproj, graphDerivative, ite_eq_right h]
    by_cases hkj : j = k <;> simp [hkj]

private theorem secondPartial_flattenGraph {d : ℕ} (i : Fin d) (ε : ℝ)
    {g : (Fin d → ℝ) → ℝ} {x : Fin d → ℝ}
    (hg : ContDiffAt ℝ 2 g x) (j k l : Fin d) :
    secondPartial j k (fun y => flattenGraph i ε g y l) x =
      if l = i then -ε * secondPartial j k g x else 0 := by
  classical
  by_cases h : l = i
  · subst l
    have he : (fun y => flattenGraph i ε g y i) =
        (fun y : Fin d → ℝ => ε * (y i - g y)) := by
      funext y
      simp [flattenGraph]
    rw [he, ite_eq_left rfl]
    have hp : ContDiffAt ℝ 2 (fun y : Fin d → ℝ => y i) x :=
      (contDiff_apply ℝ ℝ i).contDiffAt
    simp only [secondPartial, ← smul_eq_mul, iteratedFDeriv_const_smul_apply' (hp.sub hg),
      smul_apply, fun_iteratedFDeriv_sub_apply hp hg, sub_apply]
    have hz := HolderExtension.secondPartial_coordinate j k i x
    simp only [secondPartial] at hz
    rw [hz]
    simp
  · have he : (fun y => flattenGraph i ε g y l) = (fun y : Fin d → ℝ => y l) := by
      funext y
      simp [flattenGraph, Function.update_of_ne h]
    rw [he, ite_eq_right h, HolderExtension.secondPartial_coordinate]

/-- The Laplacian transforms by the second-order chain rule under the graph shear. -/
theorem laplacian_comp_flattenGraph {d : ℕ} (i : Fin d) (ε : ℝ)
    {g v : (Fin d → ℝ) → ℝ} {x : Fin d → ℝ}
    (hg : ContDiffAt ℝ 2 g x) (hv : ContDiffAt ℝ 2 v (flattenGraph i ε g x)) :
    laplacian (v ∘ flattenGraph i ε g) x =
      (∑ j, ∑ k, (∑ l, graphDerivative i ε g x j l * graphDerivative i ε g x k l) *
        secondPartial j k v (flattenGraph i ε g x)) -
      ε * laplacian g x * partialDeriv i v (flattenGraph i ε g x) := by
  classical
  let φ := flattenGraph i ε g
  have hφ := contDiffAt_flattenGraph i ε hg
  obtain ⟨S, hS, hgS⟩ := hg.contDiffOn (m := 2) le_rfl (by norm_num)
  obtain ⟨S₀, hS₀S, hS₀open, hxS₀⟩ := mem_nhds_iff.mp hS
  obtain ⟨T, hT, hvT⟩ := hv.contDiffOn (m := 2) le_rfl (by norm_num)
  obtain ⟨T₀, hT₀T, hT₀open, hxT₀⟩ := mem_nhds_iff.mp hT
  have hnear : S₀ ∩ φ ⁻¹' T₀ ∈ 𝓝 x :=
    Filter.inter_mem (hS₀open.mem_nhds hxS₀) (hφ.continuousAt (hT₀open.mem_nhds hxT₀))
  obtain ⟨U, hUsub, hUopen, hxU⟩ := mem_nhds_iff.mp hnear
  have hφU : ContDiffOn ℝ 2 φ U := by
    intro y hy
    have hyS : y ∈ S₀ := (hUsub hy).1
    have hgy : ContDiffAt ℝ 2 g y :=
      (hgS y (hS₀S hyS)).contDiffAt (Filter.mem_of_superset (hS₀open.mem_nhds hyS) hS₀S)
    exact (contDiffAt_flattenGraph i ε hgy).contDiffWithinAt
  have hvT₀ : ContDiffOn ℝ 2 v T₀ := hvT.mono hT₀T
  have hmap : Set.MapsTo φ U T₀ := fun _ hy => (hUsub hy).2
  have hchain (l : Fin d) := secondPartial_comp hUopen hT₀open hφU hvT₀ hmap hxU l l
  have hfirst (j l : Fin d) : partialDeriv l (fun y => φ y j) x =
      graphDerivative i ε g x j l := partialDeriv_flattenGraph i ε (hg.differentiableAt (by norm_num)) j l
  have hsecond (j l : Fin d) : secondPartial l l (fun y => φ y j) x =
      if j = i then -ε * secondPartial l l g x else 0 :=
    secondPartial_flattenGraph i ε hg l l j
  have herror (l : Fin d) :
      (∑ k, partialDeriv k v (φ x) * secondPartial l l (fun y => φ y k) x) =
        partialDeriv i v (φ x) * (-ε * secondPartial l l g x) := by
    rw [Finset.sum_eq_single i]
    · rw [hsecond, ite_eq_left rfl]
    · intro k _ hki
      rw [hsecond, ite_eq_right hki, mul_zero]
    · intro hi
      exact (hi (Finset.mem_univ i)).elim
  have hformula (l : Fin d) :
      secondPartial l l (v ∘ φ) x =
        (∑ k, ∑ j, secondPartial j k v (φ x) *
          graphDerivative i ε g x j l * graphDerivative i ε g x k l) +
        partialDeriv i v (φ x) * (-ε * secondPartial l l g x) := by
    rw [hchain, Finset.sum_add_distrib, herror]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [hfirst, hfirst]
  have hsum :
      (∑ l, ∑ k, ∑ j, secondPartial j k v (φ x) *
        graphDerivative i ε g x j l * graphDerivative i ε g x k l) =
      (∑ j, ∑ k, (∑ l, graphDerivative i ε g x j l * graphDerivative i ε g x k l) *
        secondPartial j k v (φ x)) := by
    simp_rw [Finset.sum_mul]
    trans ∑ k, ∑ j, ∑ l, secondPartial j k v (φ x) *
        graphDerivative i ε g x j l * graphDerivative i ε g x k l
    · rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k _
      rw [Finset.sum_comm]
    · rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro l _
      ring
  change (∑ l, secondPartial l l (v ∘ φ) x) = _
  simp_rw [hformula, Finset.sum_add_distrib]
  rw [hsum]
  simp only [laplacian, ← Finset.mul_sum]
  ring

end LatticeProb.Elliptic
