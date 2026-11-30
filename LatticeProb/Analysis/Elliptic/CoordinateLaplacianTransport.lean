import LatticeProb.Analysis.Elliptic.CoordinateEllipticOperator
import LatticeProb.Analysis.Elliptic.HolderCompositionConvex

/-!
# Transporting the Laplacian by a coordinate map

The first derivatives furnish the principal directions and the
coordinate Laplacians furnish the drift.
-/

namespace LatticeProb.Elliptic

open Set
open scoped BigOperators

variable {d : ℕ}
private abbrev E := Fin d → ℝ

/-- The second-order chain rule in factorized elliptic form. -/
theorem laplacian_comp_eq_linearEllipticOperator {S T : Set (E (d := d))}
    (hS : IsOpen S) (hT : IsOpen T) {φ ψ : E (d := d) → E (d := d)}
    {v : E (d := d) → ℝ} (hφ : ContDiffOn ℝ 2 φ S) (hv : ContDiffOn ℝ 2 v T)
    (hmap : MapsTo φ S T) {x : E (d := d)} (hx : x ∈ S) (hψ : ψ (φ x) = x) :
    laplacian (v ∘ φ) x =
      linearEllipticOperator
        (fun y (i : Fin d) j => partialDeriv i (fun z => φ z j) (ψ y))
        (fun y j => laplacian (fun z => φ z j) (ψ y)) 0 v (φ x) := by
  let P (i j : Fin d) := partialDeriv i (fun z => φ z j) x
  let H (j k : Fin d) := secondPartial j k v (φ x)
  let R (i j : Fin d) := secondPartial i i (fun z => φ z j) x
  let Q (j : Fin d) := partialDeriv j v (φ x)
  have hchain (i : Fin d) : secondPartial i i (v ∘ φ) x =
      (∑ k, ∑ j, (P i j * P i k) * H j k) + ∑ k, R i k * Q k := by
    rw [secondPartial_comp hS hT hφ hv hmap hx i i, Finset.sum_add_distrib]
    congr 1
    · apply Finset.sum_congr rfl
      intro k _
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by dsimp [P, H]; ring
    · exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  unfold laplacian at *
  simp only [hchain, Finset.sum_add_distrib]
  rw [linearEllipticOperator_eq_coordinate]
  simp only [coordinateEllipticOperator, hψ, Pi.zero_apply, zero_mul, sub_zero]
  change (∑ i, ∑ k, ∑ j, (P i j * P i k) * H j k) + (∑ i, ∑ k, R i k * Q k) =
    (∑ j, ∑ k, (∑ i, P i j * P i k) * H j k) + (∑ k, (∑ i, R i k) * Q k)
  congr 1
  · simp_rw [Finset.sum_mul]
    calc
      _ = ∑ k, ∑ i, ∑ j, (P i j * P i k) * H j k := Finset.sum_comm
      _ = ∑ k, ∑ j, ∑ i, (P i j * P i k) * H j k :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ := Finset.sum_comm
  · simp_rw [Finset.sum_mul]
    exact Finset.sum_comm

/-- Scaling a principal direction by the length scale and the drift and mass
by its square scales the whole operator by the square of the length scale. -/
theorem linearEllipticOperator_scale_directions {ι : Type*} [Fintype ι] (r : ℝ)
    (V : E (d := d) → ι → E (d := d)) (b : E (d := d) → E (d := d))
    (c v : E (d := d) → ℝ) (x : E (d := d)) :
    linearEllipticOperator (fun y i => r • V y i) (r ^ 2 • b) (r ^ 2 • c) v x =
      r ^ 2 * linearEllipticOperator V b c v x := by
  unfold linearEllipticOperator
  have h (i : ι) :
      iteratedFDeriv ℝ 2 v x ![r • V x i, r • V x i] =
        r ^ 2 * iteratedFDeriv ℝ 2 v x ![V x i, V x i] := by
    let m : Fin 2 → E (d := d) := ![V x i, V x i]
    have hm : (![r • V x i, r • V x i] : Fin 2 → E (d := d)) = fun j => r • m j := by
      funext j
      fin_cases j <;> rfl
    rw [hm, (iteratedFDeriv ℝ 2 v x).map_smul_univ]
    simp only [m, Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  simp only [h, ← Finset.mul_sum, Pi.smul_apply, map_smul, smul_eq_mul]
  ring

/-- The mass term can be supplied after applying the coordinate Laplacian chain rule. -/
theorem linearEllipticOperator_eq_sub_mass {ι : Type*} [Fintype ι]
    (V : E (d := d) → ι → E (d := d)) (b : E (d := d) → E (d := d))
    (c v : E (d := d) → ℝ) (x : E (d := d)) :
    linearEllipticOperator V b c v x =
      linearEllipticOperator V b 0 v x - c x * v x := by
  simp only [linearEllipticOperator, Pi.zero_apply, zero_mul, sub_zero]

end LatticeProb.Elliptic
