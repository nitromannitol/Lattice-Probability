import LatticeProb.Analysis.Elliptic.BoundedDerivativeGraph
import LatticeProb.Analysis.Elliptic.HolderDataSpace
import LatticeProb.Analysis.Elliptic.HolderDataBounds
import Mathlib.Analysis.Normed.Group.Submodule

/-!
# A Banach realization of the zero-boundary Hölder space

Treat the values on the closure, the first derivative, the Hessian, and
its coordinate Hölder fields as independent until imposing their closed
compatibility relations. Zero boundary values are closed conditions on
the value field.
-/

namespace LatticeProb.Elliptic

open Set Filter
open scoped ENNReal Topology

set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 800000

variable {d : ℕ}
private abbrev E := Fin d → ℝ

private abbrev normedBoundedContinuousFunction (T F : Type*) [TopologicalSpace T]
    [NormedAddCommGroup F] := BoundedContinuousFunction T F

/-- The ambient product for the values and derivative fields of a Dirichlet function. -/
abbrev DirichletHolderProduct (σ : ℝ) (S : Set (E (d := d))) :=
  BoundedContinuousFunction (closure S) ℝ ×
    (normedBoundedContinuousFunction S (E (d := d) →L[ℝ] ℝ) ×
      (normedBoundedContinuousFunction S (E (d := d) →L[ℝ] E (d := d) →L[ℝ] ℝ) ×
        (Fin d → Fin d → holderDataSubmodule σ S)))

private def includeClosure (S : Set (E (d := d))) : ContinuousMap S (closure S) :=
  ⟨fun x => ⟨x, subset_closure x.property⟩,
    continuous_subtype_val.subtype_mk fun x => subset_closure x.property⟩

private noncomputable def dirichletValueRestriction (S : Set (E (d := d))) :
    BoundedContinuousFunction (closure S) ℝ →L[ℝ] BoundedContinuousFunction S ℝ :=
  BoundedContinuousFunction.compContinuousCLM ℝ ℝ (includeClosure S)

private def coordinate (i : Fin d) : E (d := d) := Pi.single i 1

private theorem isClosed_dirichletJets {σ : ℝ} {S : Set (E (d := d))} (hS : IsOpen S) :
    IsClosed {z : DirichletHolderProduct σ S |
      (dirichletValueRestriction S z.1, z.2.1) ∈ boundedDerivativeGraph hS ∧
      (z.2.1, z.2.2.1) ∈ boundedDerivativeGraph hS ∧
      (∀ i j (x : S), (z.2.2.2 i j).1.1 x = z.2.2.1 x (coordinate i) (coordinate j)) ∧
      ∀ x : closure S, (x : E (d := d)) ∈ frontier S → z.1 x = 0} := by
  have h₁ : IsClosed {z : DirichletHolderProduct σ S |
      (dirichletValueRestriction S z.1, z.2.1) ∈
        (boundedDerivativeGraph hS : ClosedSubmodule ℝ (BoundedDerivativeProduct S ℝ))} :=
    (boundedDerivativeGraph hS).isClosed.preimage
      (((dirichletValueRestriction S).continuous.comp continuous_fst).prodMk
        (continuous_fst.comp continuous_snd))
  have h₂ : IsClosed {z : DirichletHolderProduct σ S |
      (z.2.1, z.2.2.1) ∈
        (boundedDerivativeGraph hS :
          ClosedSubmodule ℝ (BoundedDerivativeProduct S (E (d := d) →L[ℝ] ℝ)))} :=
    (boundedDerivativeGraph hS).isClosed.preimage
      ((continuous_fst.comp continuous_snd).prodMk
        (continuous_fst.comp (continuous_snd.comp continuous_snd)))
  have h₃ : IsClosed {z : DirichletHolderProduct σ S |
      ∀ i j (x : S), (z.2.2.2 i j).1.1 x = z.2.2.1 x (coordinate i) (coordinate j)} := by
    simp_rw [Set.ofPred_forall]
    refine isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun x => ?_
    have hdata : Continuous (fun z : DirichletHolderProduct σ S => z.2.2.2 i j) :=
      (continuous_apply j).comp ((continuous_apply i).comp
        (continuous_snd.comp (continuous_snd.comp continuous_snd)))
    have hdata' : Continuous (fun z : DirichletHolderProduct σ S => (z.2.2.2 i j).1.1 x) :=
      (BoundedContinuousFunction.evalCLM ℝ x).continuous.comp
        (continuous_fst.comp (continuous_subtype_val.comp hdata))
    have hH : Continuous (fun z : DirichletHolderProduct σ S => z.2.2.1 x) :=
      (BoundedContinuousFunction.lipschitz_eval_const x).continuous.comp
        (continuous_fst.comp (continuous_snd.comp continuous_snd))
    exact isClosed_eq hdata' ((hH.clm_apply continuous_const).clm_apply continuous_const)
  have h₄ : IsClosed {z : DirichletHolderProduct σ S |
      ∀ x : closure S, (x : E (d := d)) ∈ frontier S → z.1 x = 0} := by
    simp_rw [Set.ofPred_forall]
    refine isClosed_iInter fun x => isClosed_iInter fun _ => ?_
    exact isClosed_eq ((BoundedContinuousFunction.evalCLM ℝ x).continuous.comp continuous_fst)
      continuous_const
  exact h₁.inter (h₂.inter (h₃.inter h₄))

private noncomputable def closedDirichletHolderSubmodule (σ : ℝ)
    {S : Set (E (d := d))} (hS : IsOpen S) :
    ClosedSubmodule ℝ (DirichletHolderProduct σ S) where
  carrier := {z |
    (dirichletValueRestriction S z.1, z.2.1) ∈ boundedDerivativeGraph hS ∧
    (z.2.1, z.2.2.1) ∈ boundedDerivativeGraph hS ∧
    (∀ i j (x : S), (z.2.2.2 i j).1.1 x = z.2.2.1 x (coordinate i) (coordinate j)) ∧
    ∀ x : closure S, (x : E (d := d)) ∈ frontier S → z.1 x = 0}
  zero_mem' := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa only [Prod.fst_zero, Prod.snd_zero, map_zero,
        ClosedSubmodule.mem_toSubmodule_iff, Prod.zero_eq_mk] using
        ((boundedDerivativeGraph (F := ℝ) hS).zero_mem)
    · exact (boundedDerivativeGraph hS).zero_mem
    · intro i j x
      rfl
    · intro x hx
      rfl
  add_mem' := by
    intro u v hu hv
    refine ⟨?_, ?_, ?_, ?_⟩
    · have h := (boundedDerivativeGraph (F := ℝ) hS).add_mem hu.1 hv.1
      simpa only [Prod.fst_add, Prod.snd_add, map_add,
        ClosedSubmodule.mem_toSubmodule_iff, Prod.mk_add_mk] using h
    · exact (boundedDerivativeGraph hS).add_mem hu.2.1 hv.2.1
    · intro i j x
      change (u.2.2.2 i j).1.1 x + (v.2.2.2 i j).1.1 x =
        u.2.2.1 x (coordinate i) (coordinate j) + v.2.2.1 x (coordinate i) (coordinate j)
      rw [hu.2.2.1 i j x, hv.2.2.1 i j x]
    · intro x hx
      change u.1 x + v.1 x = 0
      rw [hu.2.2.2 x hx, hv.2.2.2 x hx, add_zero]
  smul_mem' := by
    intro c u hu
    refine ⟨?_, ?_, ?_, ?_⟩
    · have h := (boundedDerivativeGraph (F := ℝ) hS).smul_mem c hu.1
      change (dirichletValueRestriction S (c • u.1), c • u.2.1) ∈ boundedDerivativeGraph hS
      rw [map_smul]
      simpa only [ClosedSubmodule.mem_toSubmodule_iff, Prod.smul_mk] using h
    · exact (boundedDerivativeGraph hS).smul_mem c hu.2.1
    · intro i j x
      change c • (u.2.2.2 i j).1.1 x = c • u.2.2.1 x (coordinate i) (coordinate j)
      rw [hu.2.2.1 i j x]
    · intro x hx
      change c • u.1 x = 0
      rw [hu.2.2.2 x hx, smul_zero]
  isClosed' := isClosed_dirichletJets hS

/-- The subspace of compatible zero-boundary second-order Hölder jets. -/
noncomputable abbrev dirichletHolderSubmodule (σ : ℝ)
    {S : Set (E (d := d))} (hS : IsOpen S) : Submodule ℝ (DirichletHolderProduct σ S) :=
  (closedDirichletHolderSubmodule σ hS).toSubmodule

noncomputable instance (σ : ℝ) {S : Set (E (d := d))} (hS : IsOpen S) :
    NormedAddCommGroup (dirichletHolderSubmodule σ hS) :=
  @Submodule.normedAddCommGroup ℝ (DirichletHolderProduct σ S) inferInstance inferInstance
    inferInstance (dirichletHolderSubmodule σ hS)

/-- The compatible Dirichlet Hölder jets form a complete normed space. -/
theorem completeSpace_dirichletHolder (σ : ℝ) {S : Set (E (d := d))} (hS : IsOpen S) :
    CompleteSpace (dirichletHolderSubmodule σ hS) := by
  have : CompleteSpace (holderDataSubmodule σ S) := completeSpace_holderData σ S
  exact (closedDirichletHolderSubmodule σ hS).isClosed.completeSpace_coe

/-- Recover a function on the full coordinate space from its values on the closure. -/
noncomputable def dirichletHolderValue {σ : ℝ} {S : Set (E (d := d))} {hS : IsOpen S}
    (z : dirichletHolderSubmodule σ hS) : E (d := d) → ℝ :=
  ambientValue z.1.1

private theorem hasFDerivAt_dirichletHolderValue {σ : ℝ} {S : Set (E (d := d))} {hS : IsOpen S}
    (z : dirichletHolderSubmodule σ hS) (x : S) :
    HasFDerivAt (dirichletHolderValue z) (z.1.2.1 x) (x : E (d := d)) := by
  apply (z.2.1 x).congr_of_eventuallyEq
  filter_upwards [hS.mem_nhds x.property] with y hy
  have h := ambientValue_coe (⇑z.1.1) (⟨y, subset_closure hy⟩ : closure S)
  have h' := ambientValue_coe (⇑(dirichletValueRestriction S z.1.1)) (⟨y, hy⟩ : S)
  exact h.trans h'.symm

private theorem hasFDerivAt_derivative_dirichletHolderValue {σ : ℝ} {S : Set (E (d := d))}
    {hS : IsOpen S} (z : dirichletHolderSubmodule σ hS) (x : S) :
    HasFDerivAt (fderiv ℝ (dirichletHolderValue z)) (z.1.2.2.1 x) (x : E (d := d)) := by
  apply (z.2.2.1 x).congr_of_eventuallyEq
  filter_upwards [hS.mem_nhds x.property] with y hy
  rw [(hasFDerivAt_dirichletHolderValue z ⟨y, hy⟩).fderiv]
  exact (ambientValue_coe (⇑z.1.2.1) (⟨y, hy⟩ : S)).symm

/-- A compatible value field is (C²) in the open domain. -/
theorem contDiffOn_dirichletHolderValue {σ : ℝ} {S : Set (E (d := d))} {hS : IsOpen S}
    (z : dirichletHolderSubmodule σ hS) : ContDiffOn ℝ 2 (dirichletHolderValue z) S := by
  have hF (x : E (d := d)) (hx : x ∈ S) :=
    hasFDerivAt_dirichletHolderValue z (⟨x, hx⟩ : S)
  have hG (x : E (d := d)) (hx : x ∈ S) :=
    hasFDerivAt_derivative_dirichletHolderValue z (⟨x, hx⟩ : S)
  have hD : ContinuousOn (fderiv ℝ (fderiv ℝ (dirichletHolderValue z))) S := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have he : (fun x : S => fderiv ℝ (fderiv ℝ (dirichletHolderValue z)) x) = ⇑z.1.2.2.1 :=
      funext fun x => (hG x x.property).fderiv
    change Continuous (fun x : S => fderiv ℝ (fderiv ℝ (dirichletHolderValue z)) x)
    rw [he]
    exact z.1.2.2.1.continuous
  have hG₁ : ContDiffOn ℝ 1 (fderiv ℝ (dirichletHolderValue z)) S := by
    apply (contDiffOn_succ_iff_fderiv_of_isOpen (n := 0) hS).mpr
    exact ⟨fun x hx => (hG x hx).differentiableAt.differentiableWithinAt,
      by simp, contDiffOn_zero.mpr hD⟩
  apply (contDiffOn_succ_iff_fderiv_of_isOpen (n := 1) hS).mpr
  exact ⟨fun x hx => (hF x hx).differentiableAt.differentiableWithinAt, by simp, hG₁⟩

/-- A compatible value field is continuous on the closure and zero on the frontier. -/
theorem dirichletHolderValue_boundary {σ : ℝ} {S : Set (E (d := d))} {hS : IsOpen S}
    (z : dirichletHolderSubmodule σ hS) :
    ContinuousOn (dirichletHolderValue z) (closure S) ∧
      ∀ x ∈ frontier S, dirichletHolderValue z x = 0 := by
  refine ⟨?_, ?_⟩
  · apply continuousOn_iff_continuous_domRestrict.mpr
    change Continuous (fun x : closure S => ambientValue (⇑z.1.1) x)
    simpa only [ambientValue_coe] using z.1.1.continuous
  · intro x hx
    exact (ambientValue_coe (⇑z.1.1) (⟨x, frontier_subset_closure hx⟩ : closure S)).trans
      (z.2.2.2.2 ⟨x, frontier_subset_closure hx⟩ hx)

/-- The first coordinate derivatives are evaluations of the stored derivative field. -/
theorem partialDeriv_dirichletHolderValue {σ : ℝ} {S : Set (E (d := d))} {hS : IsOpen S}
    (z : dirichletHolderSubmodule σ hS) (i : Fin d) (x : S) :
    partialDeriv i (dirichletHolderValue z) x = z.1.2.1 x (Pi.single i 1) := by
  rw [partialDeriv, (hasFDerivAt_dirichletHolderValue z x).fderiv]

/-- The second coordinate derivatives coincide with the stored Hölder fields. -/
theorem secondPartial_dirichletHolderValue {σ : ℝ} {S : Set (E (d := d))} {hS : IsOpen S}
    (z : dirichletHolderSubmodule σ hS) (i j : Fin d) (x : S) :
    secondPartial i j (dirichletHolderValue z) x = (z.1.2.2.2 i j).1.1 x := by
  simp only [secondPartial, iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    (hasFDerivAt_derivative_dirichletHolderValue z x).fderiv]
  exact (z.2.2.2.1 i j x).symm

/-- The values on the closure determine all compatible Dirichlet jets. -/
theorem dirichletHolder_ext {σ : ℝ} {S : Set (E (d := d))} {hS : IsOpen S}
    {v w : dirichletHolderSubmodule σ hS}
    (h : EqOn (dirichletHolderValue v) (dirichletHolderValue w) (closure S)) : v = w := by
  have hval : v.1.1 = w.1.1 := by
    apply BoundedContinuousFunction.ext
    intro x
    have he := h x.property
    simpa only [dirichletHolderValue, ambientValue_coe] using he
  have hfun : dirichletHolderValue v = dirichletHolderValue w := by
    unfold dirichletHolderValue
    rw [hval]
  apply Subtype.ext
  apply Prod.ext hval
  apply Prod.ext
  · apply BoundedContinuousFunction.ext
    intro x
    rw [← (hasFDerivAt_dirichletHolderValue v x).fderiv,
      ← (hasFDerivAt_dirichletHolderValue w x).fderiv, hfun]
  · apply Prod.ext
    · apply BoundedContinuousFunction.ext
      intro x
      rw [← (hasFDerivAt_derivative_dirichletHolderValue v x).fderiv,
        ← (hasFDerivAt_derivative_dirichletHolderValue w x).fderiv, hfun]
    · funext i j
      apply holderData_ext
      intro x
      rw [← secondPartial_dirichletHolderValue v i j x,
        ← secondPartial_dirichletHolderValue w i j x, hfun]

/-- The full coordinate norm is controlled by the norm of the compatible fields. -/
theorem c2HolderNorm_dirichletHolderValue_le {σ : ℝ} {S : Set (E (d := d))}
    {hS : IsOpen S} (z : dirichletHolderSubmodule σ hS) :
    c2HolderNorm σ S (dirichletHolderValue z) ≤
      ENNReal.ofReal ((1 + (d : ℝ) + 2 * (d : ℝ) ^ 2) * ‖z‖) := by
  let M := ‖z‖
  have hM : 0 ≤ M := norm_nonneg _
  have hv (x : S) : |dirichletHolderValue z x| ≤ M := by
    have he := ambientValue_coe (⇑z.1.1) (⟨x, subset_closure x.property⟩ : closure S)
    change dirichletHolderValue z x = z.1.1 ⟨x, subset_closure x.property⟩ at he
    rw [he, ← Real.norm_eq_abs]
    exact (BoundedContinuousFunction.norm_coe_le_norm _ _).trans (norm_fst_le z.1)
  have hd (i : Fin d) (x : S) : |partialDeriv i (dirichletHolderValue z) x| ≤ M := by
    rw [partialDeriv, (hasFDerivAt_dirichletHolderValue z x).fderiv, ← Real.norm_eq_abs]
    have h := (z.1.2.1 x).le_opNorm (coordinate i)
    have h1 : ‖coordinate i‖ = 1 := by simp [coordinate, Pi.norm_single]
    rw [h1, mul_one] at h
    exact h.trans ((BoundedContinuousFunction.norm_coe_le_norm _ _).trans
      ((norm_fst_le z.1.2).trans (norm_snd_le z.1)))
  have hh (i j : Fin d) : c0HolderNorm σ S (secondPartial i j (dirichletHolderValue z)) ≤
      ENNReal.ofReal (2 * M) := by
    refine (c0HolderNorm_le_of_holderData (z.1.2.2.2 i j)
      (fun x => (secondPartial_dirichletHolderValue z i j x).symm)).trans ?_
    apply ENNReal.ofReal_le_ofReal
    gcongr
    exact (norm_le_pi_norm _ j).trans ((norm_le_pi_norm _ i).trans
      ((norm_snd_le z.1.2.2).trans ((norm_snd_le z.1.2).trans (norm_snd_le z.1))))
  have hc : ∑ i, ∑ j, c0HolderNorm σ S (secondPartial i j (dirichletHolderValue z)) ≤
      ∑ _i : Fin d, ∑ _j : Fin d, ENNReal.ofReal (2 * M) :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hh i j
  let f := dirichletHolderValue z
  calc
    c2HolderNorm σ S f = supNorm S f + (∑ i, supNorm S (partialDeriv i f)) +
        ∑ i, ∑ j, c0HolderNorm σ S (secondPartial i j f) := by
      simp only [c2HolderNorm, c0HolderNorm, Finset.sum_add_distrib]
      ac_rfl
    _ ≤ ENNReal.ofReal M + (∑ _i : Fin d, ENNReal.ofReal M) +
        ∑ _i : Fin d, ∑ _j : Fin d, ENNReal.ofReal (2 * M) := by
      exact add_le_add (add_le_add (supNorm_le_of_abs_bound fun x hx => hv ⟨x, hx⟩)
        (Finset.sum_le_sum fun i _ => supNorm_le_of_abs_bound fun x hx => hd i ⟨x, hx⟩)) hc
    _ = _ := by
      have hfirst : (∑ _i : Fin d, ENNReal.ofReal M) = ENNReal.ofReal (∑ _i : Fin d, M) :=
        (ENNReal.ofReal_sum_of_nonneg (fun _ _ => hM)).symm
      rw [hfirst, ← ENNReal.ofReal_add hM (Finset.sum_nonneg fun _ _ => hM)]
      have hh : (∑ _i : Fin d, ∑ _j : Fin d, ENNReal.ofReal (2 * M)) =
          ENNReal.ofReal (∑ _i : Fin d, ∑ _j : Fin d, 2 * M) := by
        calc
          _ = ∑ _i : Fin d, ENNReal.ofReal (∑ _j : Fin d, 2 * M) :=
            Finset.sum_congr rfl fun _ _ => (ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)).symm
          _ = _ := (ENNReal.ofReal_sum_of_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => by positivity))).symm
      rw [hh, ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, M]
      ring

private theorem norm_clm_pi_le_of_basis_le {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (L : E (d := d) →L[ℝ] F) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ i, ‖L (coordinate i)‖ ≤ M) : ‖L‖ ≤ (d : ℝ) * M := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  have he : x = ∑ i, x i • coordinate i := by
    ext i
    simp [coordinate, Finset.sum_apply, Pi.smul_apply, Pi.single_apply]
  conv_lhs => rw [he]
  simp only [map_sum, map_smul]
  calc
    _ ≤ ∑ i, ‖x i • L (coordinate i)‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin d, ‖x‖ * M := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_smul]
      exact mul_le_mul (norm_le_pi_norm x i) (h i) (norm_nonneg _) (norm_nonneg _)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- Every zero-boundary function with finite coordinate Hölder norm has a compatible
representative, bounded in terms of the original norm. -/
theorem exists_dirichletHolder_of_c2HolderNorm_lt_top {σ : ℝ} (hσ : 0 ≤ σ)
    {S : Set (E (d := d))} (hS : IsOpen S) {u : E (d := d) → ℝ}
    (hu : ContDiffOn ℝ 2 u S) (huc : ContinuousOn u (closure S))
    (hu0 : ∀ x ∈ frontier S, u x = 0) (hun : c2HolderNorm σ S u < ⊤) :
    ∃ z : dirichletHolderSubmodule σ hS, EqOn (dirichletHolderValue z) u (closure S) ∧
      ‖z‖ ≤ (2 + (d : ℝ) + (d : ℝ) ^ 2) * (c2HolderNorm σ S u).toReal := by
  let N := (c2HolderNorm σ S u).toReal
  have hN : 0 ≤ N := ENNReal.toReal_nonneg
  let D := fderiv ℝ u
  let Q := fderiv ℝ D
  let A := (2 + (d : ℝ) + (d : ℝ) ^ 2) * N
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hAN : N ≤ A := by
    dsimp only [A]
    nlinarith [mul_nonneg (Nat.cast_nonneg d : (0 : ℝ) ≤ d) hN,
      mul_nonneg (sq_nonneg (d : ℝ)) hN]
  have hD (x : E (d := d)) (hx : x ∈ S) : ‖D x‖ ≤ (d : ℝ) * N := by
    apply norm_clm_pi_le_of_basis_le _ hN
    intro i
    simpa only [Real.norm_eq_abs, partialDeriv, D, coordinate] using
      abs_partialDeriv_le_c2HolderNorm_toReal hun i hx
  have hQ (x : E (d := d)) (hx : x ∈ S) : ‖Q x‖ ≤ (d : ℝ) ^ 2 * N := by
    have hb (i : Fin d) : ‖Q x (coordinate i)‖ ≤ (d : ℝ) * N := by
      apply norm_clm_pi_le_of_basis_le _ hN
      intro j
      have h := abs_secondPartial_le_c2HolderNorm_toReal hun i j hx
      simpa only [secondPartial, iteratedFDeriv_two_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, ← Real.norm_eq_abs, Q, D, coordinate] using h
    exact (norm_clm_pi_le_of_basis_le (Q x) (by positivity) hb).trans_eq (by ring)
  have hv (x : closure S) : ‖u x‖ ≤ A := by
    rw [Real.norm_eq_abs]
    exact (ContinuousWithinAt.closure_le x.property ((huc x x.property).mono subset_closure).abs
      continuousWithinAt_const (fun y hy => abs_le_c2HolderNorm_toReal hun hy)).trans hAN
  have hfirst (x : S) : ‖D x‖ ≤ A :=
    (hD x x.property).trans (by dsimp [A]; nlinarith [mul_nonneg (sq_nonneg (d : ℝ)) hN])
  have hsecond (x : S) : ‖Q x‖ ≤ A :=
    (hQ x x.property).trans (by dsimp [A]; nlinarith [mul_nonneg (Nat.cast_nonneg d : (0 : ℝ) ≤ d) hN])
  have hDdiff : ContDiffOn ℝ 1 D S := hu.fderiv_of_isOpen (m := 1) hS (by norm_num)
  have hQc : ContinuousOn Q S := (hDdiff.fderiv_of_isOpen (m := 0) hS (by norm_num)).continuousOn
  let v : BoundedContinuousFunction (closure S) ℝ :=
    BoundedContinuousFunction.mkOfBound
      ⟨fun x : closure S => u x, continuousOn_iff_continuous_domRestrict.mp huc⟩ (2 * A)
      (BoundedContinuousFunction.dist_le_two_norm' hv)
  let v₁ : normedBoundedContinuousFunction S (E (d := d) →L[ℝ] ℝ) :=
    BoundedContinuousFunction.ofNormedAddCommGroup (fun x : S => D x)
      (continuousOn_iff_continuous_domRestrict.mp hDdiff.continuousOn) A hfirst
  let v₂ : normedBoundedContinuousFunction S (E (d := d) →L[ℝ] E (d := d) →L[ℝ] ℝ) :=
    BoundedContinuousFunction.ofNormedAddCommGroup (fun x : S => Q x)
      (continuousOn_iff_continuous_domRestrict.mp hQc) A hsecond
  have hH (i j : Fin d) : ∃ F : holderDataSubmodule σ S,
      (∀ x : S, F.1.1 x = secondPartial i j u x) ∧ ‖F‖ ≤ A := by
    have hz : c0HolderNorm σ S (secondPartial i j u) ≤ 2 * c2HolderNorm σ S u := by
      rw [two_mul]
      exact add_le_add (secondPartial_supNorm_le_c2HolderNorm i j)
        (secondPartial_holderSeminorm_le_c2HolderNorm i j)
    have hz' : c0HolderNorm σ S (secondPartial i j u) < ⊤ := by
      exact hz.trans_lt (ENNReal.mul_lt_top (by norm_num) hun)
    have hc : ContinuousOn (secondPartial i j u) S := by
      intro x hx
      exact ((hu.contDiffAt (hS.mem_nhds hx)).continuousAt_iteratedFDeriv (by norm_num) |>.eval
        continuousAt_const).continuousWithinAt
    obtain ⟨F, hF, hFn⟩ := exists_holderData_of_c0HolderNorm_lt_top hσ hc hz'
    refine ⟨F, hF, hFn.trans ?_⟩
    have hfinite : 2 * c2HolderNorm σ S u ≠ ⊤ := (ENNReal.mul_lt_top (by norm_num) hun).ne
    have h := ENNReal.toReal_mono hfinite hz
    rw [ENNReal.toReal_mul] at h
    norm_num at h
    refine h.trans ?_
    have h₁ := mul_nonneg (Nat.cast_nonneg d : (0 : ℝ) ≤ d) hN
    have h₂ := mul_nonneg (sq_nonneg (d : ℝ)) hN
    dsimp only [A]
    change 2 * N ≤ (2 + (d : ℝ) + (d : ℝ) ^ 2) * N
    nlinarith
  choose F hFeq hFn using hH
  let z : DirichletHolderProduct σ S := (v, v₁, v₂, F)
  have hcompat : z ∈ dirichletHolderSubmodule σ hS := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x
      have hd : DifferentiableAt ℝ u (x : E (d := d)) :=
        (hu.contDiffAt (hS.mem_nhds x.property)).differentiableAt (by norm_num)
      apply hd.hasFDerivAt.congr_of_eventuallyEq
      filter_upwards [hS.mem_nhds x.property] with y hy
      exact ambientValue_coe (⇑(dirichletValueRestriction S v)) ⟨y, hy⟩
    · intro x
      have hd := (hDdiff.contDiffAt (hS.mem_nhds x.property)).differentiableAt one_ne_zero
      apply hd.hasFDerivAt.congr_of_eventuallyEq
      filter_upwards [hS.mem_nhds x.property] with y hy
      exact ambientValue_coe (⇑v₁) ⟨y, hy⟩
    · intro i j x
      change (F i j).1.1 x = Q x (coordinate i) (coordinate j)
      rw [hFeq]
      simp only [secondPartial, iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Q, D, coordinate]
    · intro x hx
      exact hu0 x hx
  refine ⟨⟨z, hcompat⟩, ?_, ?_⟩
  · intro x hx
    exact ambientValue_coe (⇑v) ⟨x, hx⟩
  · change ‖z‖ ≤ A
    simp only [z, Prod.norm_def, max_le_iff]
    exact ⟨(BoundedContinuousFunction.norm_le hA).mpr hv,
      (BoundedContinuousFunction.norm_le hA).mpr hfirst,
      (BoundedContinuousFunction.norm_le hA).mpr hsecond,
      (pi_norm_le_iff_of_nonneg hA).2 fun i => (pi_norm_le_iff_of_nonneg hA).2 fun j => hFn i j⟩

end LatticeProb.Elliptic
