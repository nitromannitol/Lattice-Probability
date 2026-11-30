import LatticeProb.Analysis.Elliptic.HolderHalfSpaceInterpolation
import LatticeProb.Analysis.Elliptic.HolderCompositionConvex

/-!
# Lower-order Hölder interpolation on a half-space

Forward differences bound first coordinate derivatives. Splitting Hölder increments into near and
far pairs then gives small-parameter bounds in terms of the value supremum and full second-order
Hölder norm.
-/

namespace LatticeProb.Elliptic.HolderExtension

open Set LatticeProb.Euclidean.Lattice
open scoped ENNReal Topology

noncomputable section

variable {d : ℕ}

/-- A value bound and a radius-Lipschitz bound control a Hölder seminorm at any chosen scale. -/
theorem holderSeminorm_le_of_abs_and_radius_lipschitz {S : Set (E d)} {f : E d → ℝ}
    {σ r A B : ℝ} (hσ : 0 < σ) (hσ' : σ < 1) (hr : 0 < r)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (habs : ∀ x ∈ S, |f x| ≤ A)
    (hlip : ∀ x ∈ S, ∀ y ∈ S, |f x - f y| ≤ B * radius (x - y)) :
    holderSeminorm σ S f ≤ ENNReal.ofReal (2 / r ^ σ * A + r ^ (1 - σ) * B) := by
  have hrσ : 0 < r ^ σ := Real.rpow_pos_of_pos hr σ
  have hcoeff : 0 ≤ 2 / r ^ σ * A := by positivity
  have hpowr : 0 ≤ r ^ (1 - σ) := Real.rpow_nonneg hr.le _
  refine holderSeminorm_le_of_increment_bound fun x hx y hy => ?_
  let q := radius (x - y)
  have hq : 0 ≤ q := radius_nonneg _
  have hqσ : 0 ≤ q ^ σ := Real.rpow_nonneg hq _
  by_cases hnear : q ≤ r
  · have hsplit : q = q ^ σ * q ^ (1 - σ) := by
      rw [← Real.rpow_add' hq (by norm_num), add_sub_cancel, Real.rpow_one]
    have hpow : q ^ (1 - σ) ≤ r ^ (1 - σ) :=
      Real.rpow_le_rpow hq hnear (by linarith)
    have hqbound : q ≤ r ^ (1 - σ) * q ^ σ := by
      calc q = q ^ σ * q ^ (1 - σ) := hsplit
        _ ≤ q ^ σ * r ^ (1 - σ) := mul_le_mul_of_nonneg_left hpow hqσ
        _ = r ^ (1 - σ) * q ^ σ := mul_comm _ _
    have hsmall := mul_le_mul_of_nonneg_left hqbound hB
    have hextra : 0 ≤ (2 / r ^ σ * A) * q ^ σ := mul_nonneg hcoeff hqσ
    have hbase := hlip x hx y hy
    change |f x - f y| ≤ (2 / r ^ σ * A + r ^ (1 - σ) * B) * q ^ σ
    nlinarith
  · have hfar : r ≤ q := le_of_not_ge hnear
    have hpow : r ^ σ ≤ q ^ σ := Real.rpow_le_rpow hr.le hfar hσ.le
    have hfrac : 2 * A ≤ (2 / r ^ σ * A) * q ^ σ := by
      calc 2 * A = (2 * A / r ^ σ) * r ^ σ := by field_simp
        _ ≤ (2 * A / r ^ σ) * q ^ σ :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
        _ = (2 / r ^ σ * A) * q ^ σ := by ring
    have hlarge : |f x - f y| ≤ 2 * A := by
      have hab := abs_sub (f x) (f y)
      linarith [habs x hx, habs y hy]
    have hextra : 0 ≤ (r ^ (1 - σ) * B) * q ^ σ :=
      mul_nonneg (mul_nonneg hpowr hB) hqσ
    change |f x - f y| ≤ (2 / r ^ σ * A + r ^ (1 - σ) * B) * q ^ σ
    nlinarith

/-- Bounds on the coordinate partial derivatives control increments on a convex set. -/
theorem abs_sub_le_radius_of_coordinate_bound {S : Set (E d)} {f : E d → ℝ}
    (hS : IsOpen S) (hSc : Convex ℝ S) (hf : ContDiffOn ℝ 1 f S)
    {B : ℝ} (hB : 0 ≤ B) (hpart : ∀ i x, x ∈ S → |partialDeriv i f x| ≤ B)
    {x y : E d} (hx : x ∈ S) (hy : y ∈ S) :
    |f x - f y| ≤ ((d : ℝ) * B) * radius (x - y) := by
  have hd (z : E d) (hz : z ∈ S) : DifferentiableAt ℝ f z :=
    (hf.contDiffAt (hS.mem_nhds hz)).differentiableAt (by norm_num)
  have hbound (z : E d) (hz : z ∈ S) : ‖fderiv ℝ f z‖ ≤ (d : ℝ) * B := by
    apply norm_linearMap_le_of_coordinate_bound _ hB
    intro i
    exact hpart i z hz
  have hdist : |f x - f y| ≤ ((d : ℝ) * B) * ‖x - y‖ := by
    simpa only [Real.norm_eq_abs] using hSc.norm_image_sub_le_of_norm_fderiv_le hd hbound hy hx
  exact hdist.trans (mul_le_mul_of_nonneg_left (pi_norm_le_radius _) (by positivity))


/-- A first-derivative bound at a chosen scale gives lower-order Hölder interpolation
on an open convex set. -/
theorem exists_c0HolderNorm_lower_order_le_of_convex {S : Set (E d)}
    (hopen : IsOpen S) (hconv : Convex ℝ S) {D : ℝ} (hD : 0 ≤ D)
    {σ ε : ℝ} (hσ : 0 < σ) (hσ' : σ < 1) (hε : 0 < ε)
    (hbound : ∀ {h : ℝ}, 0 < h → h ≤ 1 / 2 → ∀ {u : E d → ℝ},
      ContDiffOn ℝ 2 u S → c2HolderNorm σ S u < ⊤ → ∀ i {x}, x ∈ S →
      |partialDeriv i u x| ≤ 2 * (supNorm S u).toReal / h +
        D * h * (c2HolderNorm σ S u).toReal) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {u : E d → ℝ},
      ContDiffOn ℝ 2 u S → c2HolderNorm σ S u < ⊤ →
      c0HolderNorm σ S u ≤
        ENNReal.ofReal C * supNorm S u + ENNReal.ofReal ε * c2HolderNorm σ S u ∧
      ∀ i, c0HolderNorm σ S (partialDeriv i u) ≤
        ENNReal.ofReal C * supNorm S u + ENNReal.ofReal ε * c2HolderNorm σ S u := by
  let δ : ℝ := ε / (4 * ((d : ℝ) + 1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  let r : ℝ := δ ^ ((1 - σ)⁻¹)
  have hr : 0 < r := Real.rpow_pos_of_pos hδ _
  have hrσ : 0 < r ^ σ := Real.rpow_pos_of_pos hr _
  have hrpow : r ^ (1 - σ) = δ := by
    dsimp [r]
    exact Real.rpow_inv_rpow hδ.le (by linarith)
  let K : ℝ := 1 + 2 / r ^ σ
  have hK : 0 < K := by dsimp [K]; positivity
  let h : ℝ := min (1 / 2) (ε / (4 * K * (D + 1)))
  have hh : 0 < h := lt_min (by norm_num) (by positivity)
  have hh₁ : h ≤ 1 / 2 := min_le_left _ _
  let C : ℝ := K * (1 + 2 / h)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hKle : K ≤ C := by
    dsimp [C]
    have hq : 0 ≤ 2 / h := by positivity
    nlinarith
  have hKC : K * (2 / h) ≤ C := by
    dsimp [C]
    nlinarith
  have hKDh : K * h * D ≤ ε / 4 := by
    have hm : h ≤ ε / (4 * K * (D + 1)) := min_le_right _ _
    calc
      _ ≤ K * (ε / (4 * K * (D + 1))) * D :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm hK.le) hD
      _ = ε / 4 * (D / (D + 1)) := by field_simp
      _ ≤ _ := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left
          ((div_le_one (by positivity : 0 < D + 1)).mpr (by linarith)) (by positivity : 0 ≤ ε / 4)
  have hδbound : (d : ℝ) * δ ≤ ε / 4 := by
    dsimp [δ]
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (by positivity : 0 < 4 * ((d : ℝ) + 1))).2
    have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg _
    nlinarith
  have hsmall : (d : ℝ) * r ^ (1 - σ) ≤ ε / 4 := by
    rw [hrpow]
    exact hδbound
  have htotal : K * h * D + (d : ℝ) * r ^ (1 - σ) ≤ ε := by
    linarith [hKDh, hsmall]
  refine ⟨C, hC, ?_⟩
  intro u hu hn
  have hUn : supNorm S u < ⊤ := lt_of_le_of_lt supNorm_le_c2HolderNorm hn
  let U : ℝ := (supNorm S u).toReal
  let N : ℝ := (c2HolderNorm σ S u).toReal
  have hU : 0 ≤ U := ENNReal.toReal_nonneg
  have hN : 0 ≤ N := ENNReal.toReal_nonneg
  have hL : 0 ≤ (d : ℝ) * N := by positivity
  have hu0 : ∀ x ∈ S, |u x| ≤ U := fun _ hx => abs_le_supNorm_toReal hUn hx
  have hpart : ∀ i x, x ∈ S → |partialDeriv i u x| ≤ N := fun i _ hx =>
    abs_partialDeriv_le_c2HolderNorm_toReal hn i hx
  have hulip : ∀ x ∈ S, ∀ y ∈ S,
      |u x - u y| ≤ ((d : ℝ) * N) * radius (x - y) := fun _ hx _ hy =>
    abs_sub_le_radius_of_coordinate_bound hopen hconv (hu.of_le (by norm_num)) hN hpart hx hy
  have hplip (i : Fin d) : ∀ x ∈ S, ∀ y ∈ S,
      |partialDeriv i u x - partialDeriv i u y| ≤ ((d : ℝ) * N) * radius (x - y) := by
    intro x hx y hy
    exact (abs_sub_partialDeriv_le_of_convex hopen hconv hu hn i hx hy).trans
      (mul_le_mul_of_nonneg_left (pi_norm_le_radius _) hL)
  let P : ℝ := 2 * U / h + D * h * N
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hpbound (i : Fin d) : ∀ x ∈ S, |partialDeriv i u x| ≤ P := by
    intro x hx
    exact hbound hh hh₁ hu hn i hx
  have huSup : supNorm S u ≤ ENNReal.ofReal U := supNorm_le_of_abs_bound hu0
  have huHold : holderSeminorm σ S u ≤
      ENNReal.ofReal (2 / r ^ σ * U + r ^ (1 - σ) * ((d : ℝ) * N)) :=
    holderSeminorm_le_of_abs_and_radius_lipschitz hσ hσ' hr hU hL hu0 hulip
  have huNorm : c0HolderNorm σ S u ≤
      ENNReal.ofReal (K * U + ((d : ℝ) * r ^ (1 - σ)) * N) := by
    calc c0HolderNorm σ S u
        ≤ ENNReal.ofReal U + ENNReal.ofReal
          (2 / r ^ σ * U + r ^ (1 - σ) * ((d : ℝ) * N)) := add_le_add huSup huHold
      _ = ENNReal.ofReal (U + (2 / r ^ σ * U + r ^ (1 - σ) * ((d : ℝ) * N))) :=
        (ENNReal.ofReal_add hU (by positivity)).symm
      _ = ENNReal.ofReal (K * U + ((d : ℝ) * r ^ (1 - σ)) * N) := by
        congr 1
        dsimp [K]
        ring
  have hpNorm (i : Fin d) : c0HolderNorm σ S (partialDeriv i u) ≤
      ENNReal.ofReal (K * P + ((d : ℝ) * r ^ (1 - σ)) * N) := by
    have hpSup : supNorm S (partialDeriv i u) ≤ ENNReal.ofReal P :=
      supNorm_le_of_abs_bound (hpbound i)
    have hpHold : holderSeminorm σ S (partialDeriv i u) ≤
        ENNReal.ofReal (2 / r ^ σ * P + r ^ (1 - σ) * ((d : ℝ) * N)) :=
      holderSeminorm_le_of_abs_and_radius_lipschitz hσ hσ' hr hP hL (hpbound i) (hplip i)
    calc c0HolderNorm σ S (partialDeriv i u)
        ≤ ENNReal.ofReal P + ENNReal.ofReal
          (2 / r ^ σ * P + r ^ (1 - σ) * ((d : ℝ) * N)) := add_le_add hpSup hpHold
      _ = ENNReal.ofReal (P + (2 / r ^ σ * P + r ^ (1 - σ) * ((d : ℝ) * N))) :=
        (ENNReal.ofReal_add hP (by positivity)).symm
      _ = ENNReal.ofReal (K * P + ((d : ℝ) * r ^ (1 - σ)) * N) := by
        congr 1
        dsimp [K]
        ring
  have huReal : K * U + ((d : ℝ) * r ^ (1 - σ)) * N ≤ C * U + ε * N := by
    apply add_le_add (mul_le_mul_of_nonneg_right hKle hU)
    exact mul_le_mul_of_nonneg_right (by linarith [hsmall]) hN
  have hpReal : K * P + ((d : ℝ) * r ^ (1 - σ)) * N ≤ C * U + ε * N := by
    calc K * P + ((d : ℝ) * r ^ (1 - σ)) * N =
        (K * (2 / h)) * U + (K * h * D + (d : ℝ) * r ^ (1 - σ)) * N := by
          dsimp [P]
          ring
      _ ≤ C * U + ε * N := add_le_add (mul_le_mul_of_nonneg_right hKC hU)
        (mul_le_mul_of_nonneg_right htotal hN)
  have hconvert : ENNReal.ofReal (C * U + ε * N) =
      ENNReal.ofReal C * supNorm S u +
        ENNReal.ofReal ε * c2HolderNorm σ S u := by
    rw [ENNReal.ofReal_add (mul_nonneg hC hU) (mul_nonneg hε.le hN),
      ENNReal.ofReal_mul hC, ENNReal.ofReal_mul hε.le]
    dsimp [U, N]
    rw [ENNReal.ofReal_toReal hUn.ne, ENNReal.ofReal_toReal hn.ne]
  constructor
  · exact (huNorm.trans (ENNReal.ofReal_le_ofReal huReal)).trans_eq hconvert
  · intro i
    exact ((hpNorm i).trans (ENNReal.ofReal_le_ofReal hpReal)).trans_eq hconvert

/-- The value and first partial Hölder norms on a half-space admit small-parameter interpolation
against the full second-order Hölder norm. -/
theorem exists_c0HolderNorm_lower_order_le_of_halfSpace (n : Fin d)
    {σ ε : ℝ} (hσ : 0 < σ) (hσ' : σ < 1) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {u : E d → ℝ},
      ContDiffOn ℝ 2 u (halfSpace n) →
      c2HolderNorm σ (halfSpace n) u < ⊤ →
      c0HolderNorm σ (halfSpace n) u ≤
        ENNReal.ofReal C * supNorm (halfSpace n) u +
          ENNReal.ofReal ε * c2HolderNorm σ (halfSpace n) u ∧
      ∀ i, c0HolderNorm σ (halfSpace n) (partialDeriv i u) ≤
        ENNReal.ofReal C * supNorm (halfSpace n) u +
          ENNReal.ofReal ε * c2HolderNorm σ (halfSpace n) u := by
  have hopen : IsOpen (halfSpace n) := isOpen_lt continuous_const (continuous_apply n)
  have hconv : Convex ℝ (halfSpace n) := by
    change Convex ℝ ((LinearMap.proj n : E d →ₗ[ℝ] ℝ) ⁻¹' Set.Ioi 0)
    exact (convex_Ioi (0 : ℝ)).linear_preimage (LinearMap.proj n : E d →ₗ[ℝ] ℝ)
  apply exists_c0HolderNorm_lower_order_le_of_convex hopen hconv (D := 1) zero_le_one hσ hσ' hε
  intro h hh _ u hu hn i x hx
  rw [one_mul]
  exact abs_partialDeriv_le_of_halfSpace_bounds n i hh hu
    (fun _ hy => abs_le_supNorm_toReal (supNorm_le_c2HolderNorm.trans_lt hn) hy)
    (fun _ hy => abs_secondPartial_le_c2HolderNorm_toReal hn i i hy) hx


end
end LatticeProb.Elliptic.HolderExtension
