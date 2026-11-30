import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Topology.Algebra.Module.ClosedSubmodule
import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-!
# Closedness of the derivative graph in supremum norms

The derivative relation on an open set is closed in the product of
bounded continuous values and bounded continuous linear-map fields.
The construction applies successively to first and second derivatives.
-/

namespace LatticeProb.Elliptic

open Set Filter
open scoped Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {S : Set E}

/-- View a function on a subtype as a function vanishing outside the subtype. -/
noncomputable def ambientValue (f : S → F) (x : E) : F := by
  classical
  exact if hx : x ∈ S then f ⟨x, hx⟩ else 0

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℝ F] in
@[simp] theorem ambientValue_coe (f : S → F) (x : S) : ambientValue f x = f x := by
  simp [ambientValue, x.property]

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
private theorem ambientValue_add (f g : BoundedContinuousFunction S F) :
    ambientValue (⇑(f + g)) = ambientValue f + ambientValue g := by
  funext x
  by_cases hx : x ∈ S <;> simp [ambientValue, hx]

omit [NormedSpace ℝ E] in
private theorem ambientValue_smul (c : ℝ) (f : BoundedContinuousFunction S F) :
    ambientValue (⇑(c • f)) = c • ambientValue f := by
  funext x
  by_cases hx : x ∈ S <;> simp [ambientValue, hx]

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
private theorem ambientValue_zero :
    ambientValue (⇑(0 : BoundedContinuousFunction S F)) = 0 := by
  funext x
  by_cases hx : x ∈ S <;> simp [ambientValue, hx]

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
/-- Supremum-norm convergence of the representatives gives uniform convergence on the domain. -/
theorem tendstoUniformlyOn_ambientValue {ι : Type*} {l : Filter ι}
    {f : ι → BoundedContinuousFunction S F} {g : BoundedContinuousFunction S F}
    (h : Tendsto f l (𝓝 g)) :
    TendstoUniformlyOn (fun i => ambientValue (f i)) (ambientValue g) l S := by
  rw [tendstoUniformlyOn_iff_tendstoUniformly_comp_coe]
  change TendstoUniformly (fun i (x : S) => ambientValue (f i) x)
    (fun x : S => ambientValue g x) l
  simpa only [ambientValue_coe] using
    (BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp h)

/-- The product of a continuous value and a continuous candidate derivative field. -/
abbrev BoundedDerivativeProduct (S : Set E) (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] :=
  BoundedContinuousFunction S F × BoundedContinuousFunction S (E →L[ℝ] F)

/-- The closed graph of the Fréchet derivative on an open domain. -/
noncomputable def boundedDerivativeGraph (hS : IsOpen S) :
    ClosedSubmodule ℝ (BoundedDerivativeProduct S F) where
  carrier := {q | ∀ x : S, HasFDerivAt (ambientValue q.1) (q.2 x) (x : E)}
  zero_mem' := by
    intro x
    change HasFDerivAt (ambientValue (⇑(0 : BoundedContinuousFunction S F))) 0 (x : E)
    rw [ambientValue_zero]
    exact hasFDerivAt_const _ _
  add_mem' := by
    intro f g hf hg x
    change HasFDerivAt (ambientValue (⇑(f.1 + g.1))) (f.2 x + g.2 x) (x : E)
    rw [ambientValue_add]
    exact (hf x).add (hg x)
  smul_mem' := by
    intro c f hf x
    change HasFDerivAt (ambientValue (⇑(c • f.1))) (c • f.2 x) (x : E)
    rw [ambientValue_smul]
    exact (hf x).const_smul c
  isClosed' := by
    refine IsSeqClosed.isClosed fun {f} {g} hf hfg x => ?_
    have h1 := tendstoUniformlyOn_ambientValue (continuous_fst.continuousAt.tendsto.comp hfg)
    have h2 := tendstoUniformlyOn_ambientValue (continuous_snd.continuousAt.tendsto.comp hfg)
    change HasFDerivAt (ambientValue g.1) (g.2 x) (x : E)
    rw [← ambientValue_coe (⇑g.2) x]
    exact hasFDerivAt_of_tendstoUniformlyOn hS h2
      (fun k y hy => by
        change HasFDerivAt (ambientValue (f k).1) (ambientValue (f k).2 y) y
        rw [show ambientValue (f k).2 y = (f k).2 ⟨y, hy⟩ from ambientValue_coe _ ⟨y, hy⟩]
        exact hf k ⟨y, hy⟩)
      (fun y hy => h1.tendsto_at hy) x.property

end LatticeProb.Elliptic
