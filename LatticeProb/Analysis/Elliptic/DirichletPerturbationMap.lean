import LatticeProb.Analysis.Elliptic.CoordinateEllipticOperator
import LatticeProb.Analysis.Elliptic.DirichletLaplacianMap
import LatticeProb.Analysis.Elliptic.HolderLowerOrderProducts

/-!
# Bounded coefficient perturbations on Dirichlet Hölder spaces

The coordinate operator acts on the value and derivative fields by
Hölder multiplication. The resulting compatible scalar field defines
a bounded linear perturbation of the Dirichlet Laplacian.
-/

namespace LatticeProb.Elliptic

open Set HolderExtension
open scoped ENNReal

set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 400000

variable {d : ℕ}
private abbrev E := Fin d → ℝ

/-- A coordinate operator with Hölder coefficients defines a bounded linear map
on the compatible Dirichlet fields. -/
theorem exists_dirichletPerturbation {σ : ℝ} (hσ : 0 < σ) {S : Set (E (d := d))}
    (hS : IsOpen S)
    (hinterp : ∀ ε > (0 : ℝ), ∃ C : ℝ, 0 ≤ C ∧ ∀ {u : E (d := d) → ℝ},
      ContDiffOn ℝ 2 u S → c2HolderNorm σ S u < ⊤ →
      c0HolderNorm σ S u ≤
        ENNReal.ofReal C * supNorm S u + ENNReal.ofReal ε * c2HolderNorm σ S u ∧
      ∀ i, c0HolderNorm σ S (partialDeriv i u) ≤
        ENNReal.ofReal C * supNorm S u + ENNReal.ofReal ε * c2HolderNorm σ S u)
    {a : Fin d → Fin d → E (d := d) → ℝ} {b : Fin d → E (d := d) → ℝ} {c : E (d := d) → ℝ}
    (hac : ∀ i j, ContinuousOn (a i j) S) (hbc : ∀ i, ContinuousOn (b i) S)
    (hcc : ContinuousOn c S) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ha : ∀ i j, c0HolderNorm σ S (a i j) ≤ ENNReal.ofReal A)
    (hb : ∀ i, c0HolderNorm σ S (b i) ≤ ENNReal.ofReal B)
    (hc : c0HolderNorm σ S c ≤ ENNReal.ofReal B) :
    ∃ P : DirichletHolderContinuousLinearMap σ hS,
      ∀ z (x : S), (P z).1.1 x = coordinateEllipticOperator a b c (dirichletHolderValue z) x := by
  classical
  obtain ⟨C, hC, hCest⟩ := exists_c0HolderNorm_linear_lower_order_le
    (ε := 1) zero_lt_one hB hinterp
  let D : ℝ := 1 + d + 2 * (d : ℝ) ^ 2
  have hD : 0 ≤ D := by dsimp [D]; positivity
  let G (z : dirichletHolderSubmodule σ hS) :=
    coordinateEllipticOperator a b c (dirichletHolderValue z)
  have hsplit (u : E (d := d) → ℝ) : coordinateEllipticOperator a b c u =
      (∑ i, ∑ j, a i j * secondPartial i j u) +
        ((∑ i, b i * partialDeriv i u) + (-c) * u) := by
    ext x
    simp [coordinateEllipticOperator, sub_eq_add_neg, add_assoc]
  have hcn : c0HolderNorm σ S (-c) ≤ ENNReal.ofReal B := by
    have h : -c = (-1 : ℝ) • c := by ext x; simp
    simpa only [h, c0HolderNorm_smul, abs_neg, abs_one, ENNReal.ofReal_one, one_mul] using hc
  have hnorm (z : dirichletHolderSubmodule σ hS) :
      c0HolderNorm σ S (G z) ≤ ENNReal.ofReal ((A + C + 1) * D * ‖z‖) := by
    let u := dirichletHolderValue z
    have h := c2HolderNorm_dirichletHolderValue_le z
    have hfin := h.trans_lt ENNReal.ofReal_lt_top
    have hU := supNorm_le_c2HolderNorm.trans h
    change c0HolderNorm σ S (coordinateEllipticOperator a b c u) ≤ _
    rw [hsplit]
    calc
      _ ≤ c0HolderNorm σ S (∑ i, ∑ j, a i j * secondPartial i j u) +
          c0HolderNorm σ S ((∑ i, b i * partialDeriv i u) + (-c) * u) := c0HolderNorm_add_le _ _
      _ ≤ ENNReal.ofReal A * c2HolderNorm σ S u +
          (ENNReal.ofReal C * supNorm S u + ENNReal.ofReal 1 * c2HolderNorm σ S u) :=
        add_le_add (c0HolderNorm_sum_mul_secondPartial_le a u ha)
          (hCest b (-c) (contDiffOn_dirichletHolderValue z) hfin hb hcn)
      _ ≤ ENNReal.ofReal A * ENNReal.ofReal (D * ‖z‖) +
          (ENNReal.ofReal C * ENNReal.ofReal (D * ‖z‖) + ENNReal.ofReal 1 * ENNReal.ofReal (D * ‖z‖)) :=
        add_le_add (mul_le_mul' le_rfl h) (add_le_add (mul_le_mul' le_rfl hU) (mul_le_mul' le_rfl h))
      _ = _ := by
        rw [← add_mul, ← add_mul, ← ENNReal.ofReal_add hC zero_le_one,
          ← ENNReal.ofReal_add hA (by positivity),
          ← ENNReal.ofReal_mul (show 0 ≤ A + (C + 1) by positivity)]
        congr 1
        ring
  have hcont (z : dirichletHolderSubmodule σ hS) : ContinuousOn (G z) S := by
    let u := dirichletHolderValue z
    have hu := contDiffOn_dirichletHolderValue z
    have h₁ (i : Fin d) : ContinuousOn (partialDeriv i u) S :=
      (hu.fderiv_of_isOpen (m := 0) hS (by norm_num)).continuousOn.clm_apply continuousOn_const
    have h₂ (i j : Fin d) : ContinuousOn (secondPartial i j u) S :=
      (ContinuousOn.continuousOn_iteratedFDeriv hu hS (by norm_num)).eval continuousOn_const
    have hprincipal : ContinuousOn (fun x => ∑ i, ∑ j, a i j x * secondPartial i j u x) S :=
      continuousOn_finsetSum Finset.univ fun i _ =>
        continuousOn_finsetSum Finset.univ fun j _ => (hac i j).mul (h₂ i j)
    have hdrift : ContinuousOn (fun x => ∑ i, b i x * partialDeriv i u x) S :=
      continuousOn_finsetSum Finset.univ fun i _ => (hbc i).mul (h₁ i)
    exact (hprincipal.add hdrift).sub (hcc.mul hu.continuousOn)
  have hex (z : dirichletHolderSubmodule σ hS) :=
    exists_holderData_of_c0HolderNorm_lt_top hσ.le (hcont z)
      ((hnorm z).trans_lt ENNReal.ofReal_lt_top)
  choose p hp hpn using hex
  let q (x : S) : closure S := ⟨x, subset_closure x.property⟩
  have he (z : dirichletHolderSubmodule σ hS) (x : S) :
      (p z).1.1 x = (∑ i, ∑ j, a i j x * (z.1.2.2.2 i j).1.1 x) +
        (∑ i, b i x * z.1.2.1 x (Pi.single i 1)) - c x * z.1.1 (q x) := by
    rw [hp]
    change coordinateEllipticOperator a b c (dirichletHolderValue z) x = _
    have hw : dirichletHolderValue z x = z.1.1 (q x) := ambientValue_coe (⇑z.1.1) (q x)
    have h₁ (i : Fin d) := partialDeriv_dirichletHolderValue z i x
    have h₂ (i j : Fin d) := secondPartial_dirichletHolderValue z i j x
    simp only [coordinateEllipticOperator, h₁, h₂, hw]
  let P : DirichletHolderLinearMap σ hS :=
    { toFun := p
      map_add' := fun z w => holderData_ext fun x => by
        change (p (z + w)).1.1 x = (p z).1.1 x + (p w).1.1 x
        rw [he, he, he]
        simp only [AddMemClass.coe_add, Prod.fst_add, Prod.snd_add, Pi.add_apply,
          BoundedContinuousFunction.add_apply, add_apply, mul_add, Finset.sum_add_distrib]
        ring
      map_smul' := fun r z => holderData_ext fun x => by
        change (p (r • z)).1.1 x = r * (p z).1.1 x
        rw [he, he]
        let H (i j : Fin d) := (z.1.2.2.2 i j).1.1 x
        let G (i : Fin d) := z.1.2.1 x (Pi.single i 1)
        let U := z.1.1 (q x)
        change (∑ i, ∑ j, a i j x * (r * H i j)) + (∑ i, b i x * (r * G i)) -
          c x * (r * U) = r * ((∑ i, ∑ j, a i j x * H i j) + (∑ i, b i x * G i) - c x * U)
        have hmul (x y : ℝ) : x * (r * y) = r * (x * y) := mul_left_comm x r y
        simp_rw [hmul, ← Finset.mul_sum]
        ring }
  refine ⟨P.mkContinuous ((A + C + 1) * D) (fun z => ?_), hp⟩
  have hn := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hnorm z)
  rw [ENNReal.toReal_ofReal (by positivity)] at hn
  exact (hpn z).trans hn

end LatticeProb.Elliptic
