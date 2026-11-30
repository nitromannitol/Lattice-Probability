import LatticeProb.Analysis.Elliptic.BallRoundingGeometry
import LatticeProb.Analysis.Elliptic.HolderLowerOrderInterpolation

/-!
# Local geometry and smallness for a rounded boundary

The bottom of a tangent ball is represented locally by a graph. Its local graph
representation is useful when pulling boundary estimates back through a shear.
-/

noncomputable section

open scoped BigOperators Topology ENNReal
open Filter Set
open LatticeProb.Euclidean.Lattice

namespace LatticeProb.Elliptic

/-- The height of the lower hemisphere over the tangential coordinates. -/
def sphereBottom {d : ℕ} (i : Fin d) (y : Fin d → ℝ) : ℝ :=
  1 - Real.sqrt (1 - ∑ j ∈ Finset.univ.erase i, (y j) ^ 2)

/-- The lower hemisphere is continuous, including outside its graph domain. -/
theorem continuous_sphereBottom {d : ℕ} (i : Fin d) : Continuous (sphereBottom i) := by
  unfold sphereBottom
  fun_prop

/-- The lower hemisphere vanishes at the origin. -/
theorem sphereBottom_zero {d : ℕ} (i : Fin d) : sphereBottom i 0 = 0 := by
  simp [sphereBottom]

/-- Below the height of the centre and over the interior of the projection disk,
being above the lower hemisphere is equivalent to being in the ball. -/
theorem sphereBottom_lt_iff_radius_lt_one {d : ℕ} (i : Fin d) (y : Fin d → ℝ)
    (htan : ∑ j ∈ Finset.univ.erase i, (y j) ^ 2 < 1) (hi : y i < 1) :
    sphereBottom i y < y i ↔ radius (y - Pi.single i 1) < 1 := by
  constructor
  · intro hy
    have hsq := radius_sub_single_one_sq i y
    have hr := radius_nonneg (y - Pi.single i 1)
    have hsqrt := Real.sq_sqrt (le_of_lt (sub_pos.mpr htan))
    have hsqrtn := Real.sqrt_nonneg (1 - ∑ j ∈ Finset.univ.erase i, (y j) ^ 2)
    dsimp [sphereBottom] at hy
    nlinarith
  · exact sphere_bottom_lt_of_radius_lt_one i y

/-- The point on the lower graph lies on the sphere over the projection disk. -/
theorem radius_update_sphereBottom_eq_one {d : ℕ} (i : Fin d) (y : Fin d → ℝ)
    (htan : ∑ j ∈ Finset.univ.erase i, (y j) ^ 2 ≤ 1) :
    radius (Function.update y i (sphereBottom i y) - Pi.single i 1) = 1 := by
  classical
  have hsq := radius_sub_single_one_sq i (Function.update y i (sphereBottom i y))
  have he : (∑ j ∈ Finset.univ.erase i, (Function.update y i (sphereBottom i y) j) ^ 2) =
      ∑ j ∈ Finset.univ.erase i, (y j) ^ 2 := by
    apply Finset.sum_congr rfl
    intro j hj
    simp [(Finset.mem_erase.mp hj).1]
  rw [Function.update_self, he] at hsq
  have hsqrt := Real.sq_sqrt (sub_nonneg.mpr htan)
  have hr := radius_nonneg (Function.update y i (sphereBottom i y) - Pi.single i 1)
  dsimp [sphereBottom] at hsq hr ⊢
  nlinarith

/-- A shear satisfying the tangent-sphere condition vanishes at the origin. -/
theorem sphere_shear_eq_zero_at_origin {d : ℕ} (i : Fin d) {g : (Fin d → ℝ) → ℝ}
    {r : ℝ} (hr : 0 < r)
    (hsphere : ∀ y, radius (y - Pi.single i 1) = 1 → ‖y‖ < r →
      flattenGraph i 1 g y i = 0) : g 0 = 0 := by
  have htan : (∑ j ∈ Finset.univ.erase i, ((0 : Fin d → ℝ) j) ^ 2) ≤ 1 := by simp
  have hz := radius_update_sphereBottom_eq_one i 0 htan
  have hzero : radius ((0 : Fin d → ℝ) - Pi.single i 1) = 1 := by
    simpa [sphereBottom_zero] using hz
  have h := hsphere 0 hzero (by simpa using hr)
  simpa [flattenGraph] using h

/-- A nonnegative tangent-sphere graph has zero Fréchet derivative at the origin. -/
theorem fderiv_sphere_shear_eq_zero_at_origin {d : ℕ} (i : Fin d)
    {g : (Fin d → ℝ) → ℝ} {r : ℝ} (hr : 0 < r) (hnonneg : ∀ y, 0 ≤ g y)
    (hsphere : ∀ y, radius (y - Pi.single i 1) = 1 → ‖y‖ < r →
      flattenGraph i 1 g y i = 0) : fderiv ℝ g 0 = 0 := by
  have hg0 := sphere_shear_eq_zero_at_origin i hr hsphere
  apply IsLocalMin.fderiv_eq_zero
  exact Filter.Eventually.of_forall fun y => by simpa [hg0] using hnonneg y

/-- A normal-independent graph which agrees with the sphere near the origin is
locally the lower-hemisphere graph. -/
theorem sphere_shear_eventually_eq_sphereBottom {d : ℕ} (i : Fin d)
    {g : (Fin d → ℝ) → ℝ} {r : ℝ} (hr : 0 < r)
    (hind : ∀ y t, g (Function.update y i t) = g y)
    (hsphere : ∀ y, radius (y - Pi.single i 1) = 1 → ‖y‖ < r →
      flattenGraph i 1 g y i = 0) :
    ∀ᶠ y in 𝓝 (0 : Fin d → ℝ), g y = sphereBottom i y := by
  classical
  let S : (Fin d → ℝ) → ℝ := fun y => ∑ j ∈ Finset.univ.erase i, (y j) ^ 2
  let p : (Fin d → ℝ) → (Fin d → ℝ) := fun y =>
    Function.update y i (sphereBottom i y)
  have hSc : Continuous S := by
    dsimp [S]
    fun_prop
  have hS0 : S 0 = 0 := by simp [S]
  have hp0 : p 0 = 0 := by simp [p, sphereBottom_zero]
  have hpc : Continuous p := by
    have hc := (HolderExtension.contDiff_update_pair i).continuous.comp
      (continuous_id.prodMk (continuous_sphereBottom i))
    simpa [p, Function.comp_def] using hc
  have hSt : ∀ᶠ y in 𝓝 (0 : Fin d → ℝ), S y < 1 := by
    have h : ∀ᶠ s in 𝓝 (S 0), s < (1 : ℝ) := by
      apply eventually_lt_nhds
      rw [hS0]
      norm_num
    exact (hSc.continuousAt (x := 0)).eventually h
  have hpnear : ∀ᶠ y in 𝓝 (0 : Fin d → ℝ), ‖p y‖ < r := by
    have h : ∀ᶠ z in 𝓝 (p 0), ‖z‖ < r := by
      rw [hp0]
      filter_upwards [Metric.ball_mem_nhds (0 : Fin d → ℝ) hr] with z hz
      simpa only [Metric.mem_ball, dist_zero_right] using hz
    exact (hpc.continuousAt (x := 0)).eventually h
  filter_upwards [hSt, hpnear] with y hy hpy
  have hz : radius (p y - Pi.single i 1) = 1 :=
    radius_update_sphereBottom_eq_one i y hy.le
  have h := hsphere (p y) hz hpy
  have h' : sphereBottom i y - g y = 0 := by
    simpa [flattenGraph, p, hind] using h
  exact (sub_eq_zero.mp h').symm

/-- The tangent-ball shear also represents the ball by the positive half-space
on some neighborhood of the origin. -/
theorem exists_sphere_bottom_shear_local {d : ℕ} (i : Fin d) :
    ∃ (g : (Fin d → ℝ) → ℝ) (r : ℝ),
      ContDiff ℝ (⊤ : ℕ∞) g ∧ 0 < r ∧ g 0 = 0 ∧
      (∀ y t, g (Function.update y i t) = g y) ∧
      (∀ y, 0 ≤ g y) ∧
      (∀ y, radius (y - Pi.single i 1) < 1 → 0 < flattenGraph i 1 g y i) ∧
      (∀ y, radius (y - Pi.single i 1) ≤ 1 → 0 ≤ flattenGraph i 1 g y i) ∧
      (∀ y, radius (y - Pi.single i 1) = 1 → ‖y‖ < r →
        flattenGraph i 1 g y i = 0) ∧
      (∀ y, ‖y‖ < r → (radius (y - Pi.single i 1) < 1 ↔
        0 < flattenGraph i 1 g y i)) := by
  obtain ⟨g, R, hg, hR, hind, hnonneg, hopen, hclosed, hsphere⟩ :=
    exists_sphere_bottom_shear i
  have hg0 := sphere_shear_eq_zero_at_origin i hR hsphere
  have heq := sphere_shear_eventually_eq_sphereBottom i hR hind hsphere
  let S : (Fin d → ℝ) → ℝ := fun y => ∑ j ∈ Finset.univ.erase i, (y j) ^ 2
  have hSc : Continuous S := by
    dsimp [S]
    fun_prop
  have hS0 : S 0 = 0 := by simp [S]
  have hSt : ∀ᶠ y in 𝓝 (0 : Fin d → ℝ), S y < 1 := by
    have h : ∀ᶠ s in 𝓝 (S 0), s < (1 : ℝ) := by
      apply eventually_lt_nhds
      rw [hS0]
      norm_num
    exact (hSc.continuousAt (x := 0)).eventually h
  obtain ⟨δ, hδ, hδball⟩ := Metric.mem_nhds_iff.mp (heq.and hSt)
  refine ⟨g, min R (min δ 1), hg, lt_min hR (lt_min hδ zero_lt_one), hg0,
    hind, hnonneg, hopen, hclosed, ?_, ?_⟩
  · intro y hy hn
    exact hsphere y hy (lt_of_lt_of_le hn (min_le_left _ _))
  · intro y hn
    have hnδ : ‖y‖ < δ := lt_of_lt_of_le hn
      ((min_le_right _ _).trans (min_le_left _ _))
    have hn1 : ‖y‖ < 1 := lt_of_lt_of_le hn
      ((min_le_right _ _).trans (min_le_right _ _))
    have hball : y ∈ Metric.ball (0 : Fin d → ℝ) δ := by
      simpa only [Metric.mem_ball, dist_zero_right] using hnδ
    obtain ⟨hgy, hSy⟩ := hδball hball
    have hi : y i < 1 := lt_of_le_of_lt
      ((le_abs_self (y i)).trans (norm_le_pi_norm y i)) hn1
    simpa only [flattenGraph, Function.update_self, one_mul, sub_pos, hgy] using
      (sphereBottom_lt_iff_radius_lt_one i y hSy hi).symm

/-- A twice continuously differentiable function with vanishing value and derivative at
zero has linear derivative growth and quadratic value growth near zero. -/
theorem exists_linear_fderiv_and_quadratic_value_bound {d : ℕ}
    {g : (Fin d → ℝ) → ℝ} (hg : ContDiff ℝ 2 g)
    (hg0 : g 0 = 0) (hD0 : fderiv ℝ g 0 = 0) :
    ∃ (C r : ℝ), 0 ≤ C ∧ 0 < r ∧
      (∀ x, ‖x‖ < r → ‖fderiv ℝ g x‖ ≤ C * ‖x‖) ∧
      (∀ x, ‖x‖ < r → |g x| ≤ C * ‖x‖ ^ 2) := by
  obtain ⟨L, r, hr, hL⟩ := HolderExtension.exists_fderiv_lipschitzOn_ball g hg 0
  have hgrad (x : Fin d → ℝ) (hx : ‖x‖ < r) :
      ‖fderiv ℝ g x‖ ≤ (L : ℝ) * ‖x‖ := by
    have hx' : x ∈ Metric.ball (0 : Fin d → ℝ) r := by
      simpa only [Metric.mem_ball, dist_zero_right] using hx
    have h0 : (0 : Fin d → ℝ) ∈ Metric.ball 0 r := Metric.mem_ball_self hr
    have h := hL.dist_le_mul x hx' 0 h0
    simpa only [dist_eq_norm, hD0, sub_zero] using h
  refine ⟨L, r, L.coe_nonneg, hr, hgrad, ?_⟩
  intro x hx
  have hd (z : Fin d → ℝ) (_ : z ∈ Metric.closedBall (0 : Fin d → ℝ) ‖x‖) :
      DifferentiableAt ℝ g z := (hg.differentiable (by norm_num)) z
  have hb (z : Fin d → ℝ) (hz : z ∈ Metric.closedBall (0 : Fin d → ℝ) ‖x‖) :
      ‖fderiv ℝ g z‖ ≤ (L : ℝ) * ‖x‖ := by
    have hz' : ‖z‖ ≤ ‖x‖ := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hz
    exact (hgrad z (lt_of_le_of_lt hz' hx)).trans
      (mul_le_mul_of_nonneg_left hz' L.coe_nonneg)
  have h0 : (0 : Fin d → ℝ) ∈ Metric.closedBall 0 ‖x‖ := by simp
  have hx' : x ∈ Metric.closedBall (0 : Fin d → ℝ) ‖x‖ := by simp
  have h := (convex_closedBall (0 : Fin d → ℝ) ‖x‖).norm_image_sub_le_of_norm_fderiv_le
    hd hb h0 hx'
  simpa only [hg0, sub_zero, Real.norm_eq_abs, pow_two, mul_assoc] using h

/-- Multiplication by a normal-independent cutoff between zero and one preserves
the tangent-ball geometry and the local converse. -/
theorem sphere_shear_mul_cutoff {d : ℕ} (i : Fin d)
    {g χ : (Fin d → ℝ) → ℝ} {r : ℝ}
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (hr : 0 < r) (hg0 : g 0 = 0)
    (hgind : ∀ y t, g (Function.update y i t) = g y) (hgnonneg : ∀ y, 0 ≤ g y)
    (hopen : ∀ y, radius (y - Pi.single i 1) < 1 → 0 < flattenGraph i 1 g y i)
    (hclosed : ∀ y, radius (y - Pi.single i 1) ≤ 1 → 0 ≤ flattenGraph i 1 g y i)
    (hsphere : ∀ y, radius (y - Pi.single i 1) = 1 → ‖y‖ < r →
      flattenGraph i 1 g y i = 0)
    (hlocal : ∀ y, ‖y‖ < r → (radius (y - Pi.single i 1) < 1 ↔
      0 < flattenGraph i 1 g y i))
    (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hχind : ∀ y t, χ (Function.update y i t) = χ y)
    (hχ0 : ∀ y, 0 ≤ χ y) (hχ1 : ∀ y, χ y ≤ 1)
    (hχnear : ∀ᶠ y in 𝓝 (0 : Fin d → ℝ), χ y = 1) :
    ∃ r' : ℝ, 0 < r' ∧
      ContDiff ℝ (⊤ : ℕ∞) (fun y => χ y * g y) ∧ (χ 0 * g 0 = 0) ∧
      (∀ y t, (χ (Function.update y i t) * g (Function.update y i t)) = χ y * g y) ∧
      (∀ y, 0 ≤ χ y * g y) ∧
      (∀ y, radius (y - Pi.single i 1) < 1 →
        0 < flattenGraph i 1 (fun z => χ z * g z) y i) ∧
      (∀ y, radius (y - Pi.single i 1) ≤ 1 →
        0 ≤ flattenGraph i 1 (fun z => χ z * g z) y i) ∧
      (∀ y, radius (y - Pi.single i 1) = 1 → ‖y‖ < r' →
        flattenGraph i 1 (fun z => χ z * g z) y i = 0) ∧
      (∀ y, ‖y‖ < r' → (radius (y - Pi.single i 1) < 1 ↔
        0 < flattenGraph i 1 (fun z => χ z * g z) y i)) := by
  obtain ⟨δ, hδ, hδball⟩ := Metric.mem_nhds_iff.mp hχnear
  refine ⟨min r δ, lt_min hr hδ, hχ.mul hg, by simp [hg0], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro y t
    simp only [hχind, hgind]
  · intro y
    exact mul_nonneg (hχ0 y) (hgnonneg y)
  · intro y hy
    have h := hopen y hy
    have hp : χ y * g y ≤ g y := mul_le_of_le_one_left (hgnonneg y) (hχ1 y)
    simp only [flattenGraph, Function.update_self, one_mul] at h ⊢
    linarith
  · intro y hy
    have h := hclosed y hy
    have hp : χ y * g y ≤ g y := mul_le_of_le_one_left (hgnonneg y) (hχ1 y)
    simp only [flattenGraph, Function.update_self, one_mul] at h ⊢
    linarith
  · intro y hy hyr
    have hyr' : ‖y‖ < r := lt_of_lt_of_le hyr (min_le_left _ _)
    have hyδ : ‖y‖ < δ := lt_of_lt_of_le hyr (min_le_right _ _)
    have hball : y ∈ Metric.ball (0 : Fin d → ℝ) δ := by
      simpa only [Metric.mem_ball, dist_zero_right] using hyδ
    have heq : χ y = 1 := hδball hball
    simpa [flattenGraph, heq] using hsphere y hy hyr'
  · intro y hyr
    have hyr' : ‖y‖ < r := lt_of_lt_of_le hyr (min_le_left _ _)
    have hyδ : ‖y‖ < δ := lt_of_lt_of_le hyr (min_le_right _ _)
    have hball : y ∈ Metric.ball (0 : Fin d → ℝ) δ := by
      simpa only [Metric.mem_ball, dist_zero_right] using hyδ
    have heq : χ y = 1 := hδball hball
    simpa [flattenGraph, heq] using hlocal y hyr'

/-- A uniform value bound of order `s` and a scale-independent Lipschitz bound
control the global Hölder norm at scale `s`. -/
theorem c0HolderNorm_le_of_scaled_abs_and_lipschitz {d : ℕ}
    {σ s A B : ℝ} (hσ : 0 < σ) (hσ' : σ < 1) (hs : 0 < s)
    (hA : 0 ≤ A) (hB : 0 ≤ B) {f : (Fin d → ℝ) → ℝ}
    (habs : ∀ x, |f x| ≤ A * s)
    (hlip : ∀ x y, |f x - f y| ≤ B * radius (x - y)) :
    c0HolderNorm σ univ f ≤ ENNReal.ofReal (A * s + (2 * A + B) * s ^ (1 - σ)) := by
  have hAs : 0 ≤ A * s := mul_nonneg hA hs.le
  have hsσ : 0 < s ^ σ := Real.rpow_pos_of_pos hs σ
  have hcoeff : 0 ≤ 2 / s ^ σ * (A * s) + s ^ (1 - σ) * B := by positivity
  have hsup : supNorm univ f ≤ ENNReal.ofReal (A * s) :=
    supNorm_le_of_abs_bound (fun x _ => habs x)
  have hholder : holderSeminorm σ univ f ≤
      ENNReal.ofReal (2 / s ^ σ * (A * s) + s ^ (1 - σ) * B) :=
    HolderExtension.holderSeminorm_le_of_abs_and_radius_lipschitz
      hσ hσ' hs hAs hB (fun x _ => habs x) (fun x _ y _ => hlip x y)
  calc
    c0HolderNorm σ univ f ≤ ENNReal.ofReal (A * s) + ENNReal.ofReal
        (2 / s ^ σ * (A * s) + s ^ (1 - σ) * B) := add_le_add hsup hholder
    _ = ENNReal.ofReal (A * s + (2 / s ^ σ * (A * s) + s ^ (1 - σ) * B)) :=
      (ENNReal.ofReal_add hAs hcoeff).symm
    _ = ENNReal.ofReal (A * s + (2 * A + B) * s ^ (1 - σ)) := by
      congr 1
      rw [Real.rpow_sub hs, Real.rpow_one]
      ring

/-- The scaled value and Lipschitz bounds give arbitrarily small global Hölder norm. -/
theorem exists_c0HolderNorm_le_of_scaled_abs_and_lipschitz {d : ℕ}
    {σ ε A B : ℝ} (hσ : 0 < σ) (hσ' : σ < 1) (hε : 0 < ε)
    (hA : 0 ≤ A) (hB : 0 ≤ B) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (s : ℝ), 0 < s → s < δ →
      ∀ (f : (Fin d → ℝ) → ℝ),
        (∀ x, |f x| ≤ A * s) →
        (∀ x y, |f x - f y| ≤ B * radius (x - y)) →
        c0HolderNorm σ univ f ≤ ENNReal.ofReal ε := by
  let G : ℝ → ℝ := fun s => A * s + (2 * A + B) * s ^ (1 - σ)
  have hpow : Continuous (fun t : ℝ => t ^ (1 - σ)) :=
    Real.continuous_rpow_const (sub_nonneg.mpr hσ'.le)
  have hG : Continuous G :=
    (continuous_const.mul continuous_id).add (continuous_const.mul hpow)
  have hG0 : G 0 = 0 := by
    simp [G, Real.zero_rpow (sub_ne_zero.mpr hσ'.ne')]
  obtain ⟨δ, hδ, hsmall⟩ := Metric.continuousAt_iff.mp (hG.continuousAt (x := 0)) ε hε
  refine ⟨δ, hδ, ?_⟩
  intro s hs hsδ f habs hlip
  apply (c0HolderNorm_le_of_scaled_abs_and_lipschitz hσ hσ' hs hA hB habs hlip).trans
  apply ENNReal.ofReal_le_ofReal
  have hdist : dist s 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hs]
    exact hsδ
  have h := hsmall hdist
  rw [hG0, Real.dist_eq, sub_zero] at h
  exact (le_abs_self _).trans h.le

end LatticeProb.Elliptic
