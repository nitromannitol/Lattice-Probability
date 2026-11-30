import LatticeProb.Analysis.Elliptic.BallRoundingGeometry
import LatticeProb.Analysis.Elliptic.HolderLowerOrderInterpolation
import LatticeProb.Analysis.HessianAndViscosityEstimates.HessianLpScale

/-!
# Local geometry and smallness for a rounded boundary

The bottom of a tangent ball is represented locally by a graph. Its local graph
representation is useful when pulling boundary estimates back through a shear. The shrinking
cutoff follows the local boundary smoothing step in Gilbarg–Trudinger §6.4.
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

/-- Projection onto the coordinates tangent to the distinguished coordinate plane. -/
def tangentialProjection {d : ℕ} (i : Fin d) :
    (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) :=
  ContinuousLinearMap.id ℝ (Fin d → ℝ) -
    (ContinuousLinearMap.single ℝ (fun _ : Fin d => ℝ) i).comp (ContinuousLinearMap.proj i)

/-- The tangential projection replaces the distinguished coordinate by zero. -/
theorem tangentialProjection_apply {d : ℕ} (i : Fin d) (x : Fin d → ℝ) :
    tangentialProjection i x = Function.update x i 0 := by
  classical
  ext j
  by_cases h : j = i
  · subst j
    simp [tangentialProjection]
  · simp [tangentialProjection, h]

/-- The tangential projection does not increase the coordinate supremum norm. -/
theorem norm_tangentialProjection_le {d : ℕ} (i : Fin d) (x : Fin d → ℝ) :
    ‖tangentialProjection i x‖ ≤ ‖x‖ := by
  classical
  rw [tangentialProjection_apply]
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg x)).2
  intro j
  by_cases h : j = i
  · subst j
    simp
  · simpa [Function.update_of_ne h] using norm_le_pi_norm x j

/-- A normal-independent function is unchanged by tangential projection. -/
theorem comp_tangentialProjection {d : ℕ} (i : Fin d) {g : (Fin d → ℝ) → ℝ}
    (hg : ∀ y t, g (Function.update y i t) = g y) (x : Fin d → ℝ) :
    g (tangentialProjection i x) = g x := by
  rw [tangentialProjection_apply, hg]

/-- The projection kills the normal basis vector and fixes each tangential one. -/
theorem tangentialProjection_single {d : ℕ} (i j : Fin d) :
    tangentialProjection i (Pi.single j 1) =
      if j = i then 0 else Pi.single j 1 := by
  classical
  by_cases h : j = i
  · subst j
    ext k
    by_cases hk : k = i
    · subst k
      simp [tangentialProjection_apply]
    · simp [tangentialProjection_apply, hk]
  · ext k
    by_cases hk : k = i
    · subst k
      simp [tangentialProjection_apply, h]
    · simp [tangentialProjection_apply, Function.update_of_ne hk, h]

/-- Differentiating a function composed with tangential projection removes its
normal coordinate derivative and preserves its tangential derivatives. -/
theorem partialDeriv_comp_tangentialProjection {d : ℕ} (i j : Fin d)
    {f : (Fin d → ℝ) → ℝ} (hf : Differentiable ℝ f) (x : Fin d → ℝ) :
    partialDeriv j (fun y => f (tangentialProjection i y)) x =
      if j = i then 0 else partialDeriv j f (tangentialProjection i x) := by
  classical
  unfold partialDeriv
  change (fderiv ℝ (f ∘ (tangentialProjection i)) x) (Pi.single j 1) = _
  rw [fderiv_comp x (hf _) (tangentialProjection i).differentiableAt,
    (tangentialProjection i).hasFDerivAt.fderiv,
    ContinuousLinearMap.comp_apply, tangentialProjection_single]
  split_ifs <;> simp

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

/-- The value, first derivative, and second derivative of a function with zero
first jet have uniform bounds on each sufficiently small ball. -/
theorem exists_small_ball_jet_bounds {d : ℕ}
    {g : (Fin d → ℝ) → ℝ} (hg : ContDiff ℝ 2 g)
    (hg0 : g 0 = 0) (hD0 : fderiv ℝ g 0 = 0) :
    ∃ (C r : ℝ), 0 ≤ C ∧ 0 < r ∧ ∀ s : ℝ, 0 < s → s ≤ r →
      ∀ x, ‖x‖ ≤ s / 2 →
        ‖iteratedFDeriv ℝ 0 g x‖ ≤ C * s ^ 2 ∧
        ‖iteratedFDeriv ℝ 1 g x‖ ≤ C * s ∧
        ‖iteratedFDeriv ℝ 2 g x‖ ≤ C := by
  obtain ⟨A, R, hA, hR, hgrad, hvalue⟩ :=
    exists_linear_fderiv_and_quadratic_value_bound hg hg0 hD0
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Fin d → ℝ) (R / 2)).exists_bound_of_continuousOn
    (hg.continuous_iteratedFDeriv (m := 2) le_rfl).continuousOn
  let C := max A (max M 0)
  have hC : 0 ≤ C := (le_max_right M 0).trans (le_max_right A _)
  have hAC : A ≤ C := le_max_left _ _
  have hMC : M ≤ C := (le_max_left M 0).trans (le_max_right A _)
  refine ⟨C, R / 2, hC, half_pos hR, ?_⟩
  intro s hs hsr x hx
  have hxs : ‖x‖ ≤ s := by linarith
  have hxR : ‖x‖ < R := by linarith
  have hxball : x ∈ Metric.closedBall (0 : Fin d → ℝ) (R / 2) := by
    rw [Metric.mem_closedBall, dist_zero_right]
    linarith
  constructor
  · rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
    calc
      |g x| ≤ A * ‖x‖ ^ 2 := hvalue x hxR
      _ ≤ C * s ^ 2 := by gcongr
  constructor
  · rw [norm_iteratedFDeriv_one]
    calc
      ‖fderiv ℝ g x‖ ≤ A * ‖x‖ := hgrad x hxR
      _ ≤ C * s := by gcongr
  · exact (hM x hxball).trans hMC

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

/-- The first two derivatives of a product are bounded by the products of the
corresponding derivative bounds. -/
theorem norm_first_second_deriv_mul_le {d : ℕ}
    {f g : (Fin d → ℝ) → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (x : Fin d → ℝ) {A₀ A₁ A₂ B₀ B₁ B₂ : ℝ}
    (hA₀ : ‖iteratedFDeriv ℝ 0 f x‖ ≤ A₀)
    (hA₁ : ‖iteratedFDeriv ℝ 1 f x‖ ≤ A₁)
    (hA₂ : ‖iteratedFDeriv ℝ 2 f x‖ ≤ A₂)
    (hB₀ : ‖iteratedFDeriv ℝ 0 g x‖ ≤ B₀)
    (hB₁ : ‖iteratedFDeriv ℝ 1 g x‖ ≤ B₁)
    (hB₂ : ‖iteratedFDeriv ℝ 2 g x‖ ≤ B₂) :
    ‖iteratedFDeriv ℝ 1 (fun y => f y * g y) x‖ ≤ A₀ * B₁ + A₁ * B₀ ∧
    ‖iteratedFDeriv ℝ 2 (fun y => f y * g y) x‖ ≤
      A₀ * B₂ + 2 * A₁ * B₁ + A₂ * B₀ := by
  have ha₀ : 0 ≤ A₀ := (norm_nonneg _).trans hA₀
  have ha₁ : 0 ≤ A₁ := (norm_nonneg _).trans hA₁
  have ha₂ : 0 ≤ A₂ := (norm_nonneg _).trans hA₂
  have hb₁ : 0 ≤ B₁ := (norm_nonneg _).trans hB₁
  constructor
  · have h := norm_iteratedFDeriv_mul_le hf hg x (n := 1) (by norm_num)
    norm_num [Finset.sum_range_succ] at h
    calc
      _ ≤ ‖iteratedFDeriv ℝ 0 f x‖ * ‖iteratedFDeriv ℝ 1 g x‖ +
          ‖iteratedFDeriv ℝ 1 f x‖ * ‖iteratedFDeriv ℝ 0 g x‖ := by
        simpa only [norm_iteratedFDeriv_zero, norm_iteratedFDeriv_one, Real.norm_eq_abs,
          Nat.sub_zero, Nat.sub_self, Nat.reduceSub] using h
      _ ≤ A₀ * B₁ + A₁ * B₀ := by
        gcongr
  · have h := norm_iteratedFDeriv_mul_le hf hg x (n := 2) (by norm_num)
    norm_num [Finset.sum_range_succ] at h
    calc
      _ ≤ ‖iteratedFDeriv ℝ 0 f x‖ * ‖iteratedFDeriv ℝ 2 g x‖ +
          2 * ‖iteratedFDeriv ℝ 1 f x‖ * ‖iteratedFDeriv ℝ 1 g x‖ +
          ‖iteratedFDeriv ℝ 2 f x‖ * ‖iteratedFDeriv ℝ 0 g x‖ := by
        simpa only [norm_iteratedFDeriv_zero, norm_iteratedFDeriv_one, Real.norm_eq_abs,
          Nat.sub_zero, Nat.sub_self, Nat.reduceSub] using h
      _ ≤ A₀ * B₂ + 2 * A₁ * B₁ + A₂ * B₀ := by
        gcongr

/-- Local quadratic growth combined with scaled cutoff derivatives gives a global
linear first-derivative bound and a uniform second-derivative bound. -/
theorem scaled_cutoff_product_derivative_bounds {d : ℕ}
    {χ g : (Fin d → ℝ) → ℝ} {s B C : ℝ}
    (hs : 0 < s) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hχ : ContDiff ℝ 2 χ) (hg : ContDiff ℝ 2 g)
    (hχ0 : ∀ x, ‖iteratedFDeriv ℝ 0 χ x‖ ≤ 1)
    (hχ1 : ∀ x, ‖iteratedFDeriv ℝ 1 χ x‖ ≤ s⁻¹ * B)
    (hχ2 : ∀ x, ‖iteratedFDeriv ℝ 2 χ x‖ ≤ s⁻¹ ^ 2 * B)
    (hg0 : ∀ x ∈ tsupport χ, ‖iteratedFDeriv ℝ 0 g x‖ ≤ C * s ^ 2)
    (hg1 : ∀ x ∈ tsupport χ, ‖iteratedFDeriv ℝ 1 g x‖ ≤ C * s)
    (hg2 : ∀ x ∈ tsupport χ, ‖iteratedFDeriv ℝ 2 g x‖ ≤ C) :
    ∀ x, ‖iteratedFDeriv ℝ 1 (fun y => χ y * g y) x‖ ≤ (C + 3 * B * C) * s ∧
      ‖iteratedFDeriv ℝ 2 (fun y => χ y * g y) x‖ ≤ C + 3 * B * C := by
  have hR : 0 ≤ C + 3 * B * C := by positivity
  have hprod : tsupport (fun y => χ y * g y) ⊆ tsupport χ :=
    closure_mono (Function.support_mul_subset_left _ _)
  intro x
  by_cases hx : x ∈ tsupport χ
  · have h := norm_first_second_deriv_mul_le hχ hg x
      (hχ0 x) (hχ1 x) (hχ2 x) (hg0 x hx) (hg1 x hx) (hg2 x hx)
    have hfirst : 1 * (C * s) + (s⁻¹ * B) * (C * s ^ 2) = (C + B * C) * s := by
      field_simp [ne_of_gt hs]
    have hsecond : 1 * C + 2 * (s⁻¹ * B) * (C * s) +
        (s⁻¹ ^ 2 * B) * (C * s ^ 2) = C + 3 * B * C := by
      field_simp [ne_of_gt hs]
      ring
    constructor
    · rw [hfirst] at h
      have hm : 0 ≤ B * C * s := mul_nonneg (mul_nonneg hB hC) hs.le
      nlinarith [h.1]
    · exact h.2.trans_eq hsecond
  · have hxprod : x ∉ tsupport (fun y => χ y * g y) := fun h => hx (hprod h)
    have hz1 : iteratedFDeriv ℝ 1 (fun y => χ y * g y) x = 0 :=
      image_eq_zero_of_notMem_tsupport fun h => hxprod ((tsupport_iteratedFDeriv_subset 1) h)
    have hz2 : iteratedFDeriv ℝ 2 (fun y => χ y * g y) x = 0 :=
      image_eq_zero_of_notMem_tsupport fun h => hxprod ((tsupport_iteratedFDeriv_subset 2) h)
    simp only [hz1, hz2, norm_zero]
    exact ⟨mul_nonneg hR hs.le, hR⟩

/-- A single smooth profile provides cutoffs at all positive scales, with their
first two derivatives bounded by the corresponding inverse powers of the scale. -/
theorem exists_scaled_cutoff_derivative_bounds (d : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s : ℝ, 0 < s →
      ∃ χ : (Fin d → ℝ) → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ ∧
        tsupport χ ⊆ Metric.closedBall 0 (s / 2) ∧
        (∀ x, ‖x‖ < s / 4 → χ x = 1) ∧
        (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧
        (∀ k : ℕ, k ≤ 2 → ∀ x,
          ‖iteratedFDeriv ℝ k χ x‖ ≤ s⁻¹ ^ k * B) := by
  let b : ContDiffBump (0 : Fin d → ℝ) :=
    ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  let β : (Fin d → ℝ) → ℝ := b
  have hβ : ContDiff ℝ (⊤ : ℕ∞) β := b.contDiff
  have hβc : HasCompactSupport β := b.hasCompactSupport
  obtain ⟨B, hB, hbound⟩ := hβc.exists_bound_iteratedFDeriv hβ 2
  refine ⟨B, hB, ?_⟩
  intro s hs
  let χ : (Fin d → ℝ) → ℝ := fun x => β (s⁻¹ • x)
  have hχ : ContDiff ℝ (⊤ : ℕ∞) χ :=
    hβ.comp ((contDiff_const : ContDiff ℝ (⊤ : ℕ∞) (fun _ : Fin d → ℝ => s⁻¹)).smul
      contDiff_id)
  refine ⟨χ, hχ, ?_, ?_, ?_, ?_⟩
  · apply closure_minimal _ Metric.isClosed_closedBall
    intro x hx
    have hmem : s⁻¹ • x ∈ Metric.ball (0 : Fin d → ℝ) (1 / 2) := by
      change s⁻¹ • x ∈ Metric.ball 0 b.rOut
      rw [← b.support_eq]
      exact hx
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hs), inv_mul_eq_div, div_lt_iff₀ hs] at hmem
    rw [Metric.mem_closedBall, dist_zero_right]
    linarith
  · intro x hx
    change b (s⁻¹ • x) = 1
    apply b.one_of_mem_closedBall
    change s⁻¹ • x ∈ Metric.closedBall 0 (1 / 4)
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hs), inv_mul_eq_div, div_le_iff₀ hs]
    linarith
  · intro x
    exact ⟨b.nonneg, b.le_one⟩
  · intro k hk x
    have heq : iteratedFDeriv ℝ k χ x =
        s⁻¹ ^ k • iteratedFDeriv ℝ k β (s⁻¹ • x) := by
      simpa only [χ, zero_add] using
        (HessianAdapter.iteratedFDeriv_comp_affine β 0 (inv_ne_zero hs.ne') k x)
    rw [heq, norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hs.le) k)]
    exact mul_le_mul_of_nonneg_left (hbound k hk _) (pow_nonneg (inv_nonneg.mpr hs.le) k)

/-- A function with vanishing first jet can be localized on arbitrarily small balls,
with first derivative of order the radius and uniformly bounded second derivative. -/
theorem exists_cutoff_product_derivative_bounds {d : ℕ}
    {g : (Fin d → ℝ) → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hg0 : g 0 = 0) (hD0 : fderiv ℝ g 0 = 0) :
    ∃ r K : ℝ, 0 < r ∧ 0 ≤ K ∧ ∀ s : ℝ, 0 < s → s < r →
      ∃ χ : (Fin d → ℝ) → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ ∧
        tsupport χ ⊆ Metric.closedBall 0 (s / 2) ∧
        (∀ x, ‖x‖ < s / 4 → χ x = 1) ∧
        (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧
        (∀ x, ‖iteratedFDeriv ℝ 1 (fun y => χ y * g y) x‖ ≤ K * s ∧
          ‖iteratedFDeriv ℝ 2 (fun y => χ y * g y) x‖ ≤ K) := by
  have hg2 : ContDiff ℝ 2 g := hg.of_le (by simp)
  obtain ⟨C, r, hC, hr, hgrowth⟩ := exists_small_ball_jet_bounds hg2 hg0 hD0
  obtain ⟨B, hB, hcut⟩ := exists_scaled_cutoff_derivative_bounds d
  refine ⟨r, C + 3 * B * C, hr, by positivity, ?_⟩
  intro s hs hsr
  obtain ⟨χ, hχ, hsupp, hone, hrange, hjets⟩ := hcut s hs
  refine ⟨χ, hχ, hsupp, hone, hrange, ?_⟩
  apply scaled_cutoff_product_derivative_bounds hs hB hC (hχ.of_le (by simp)) hg2
  · intro x
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, abs_of_nonneg (hrange x).1]
    exact (hrange x).2
  · intro x
    simpa only [pow_one] using hjets 1 (by norm_num) x
  · intro x
    exact hjets 2 (by norm_num) x
  · intro x hx
    have hnorm : ‖x‖ ≤ s / 2 := by
      have := hsupp hx
      simpa only [Metric.mem_closedBall, dist_zero_right] using this
    exact (hgrowth s hs hsr.le x hnorm).1
  · intro x hx
    have hnorm : ‖x‖ ≤ s / 2 := by
      have := hsupp hx
      simpa only [Metric.mem_closedBall, dist_zero_right] using this
    exact (hgrowth s hs hsr.le x hnorm).2.1
  · intro x hx
    have hnorm : ‖x‖ ≤ s / 2 := by
      have := hsupp hx
      simpa only [Metric.mem_closedBall, dist_zero_right] using this
    exact (hgrowth s hs hsr.le x hnorm).2.2

/-- Uniform first and second derivative bounds give value and Lipschitz bounds
for each coordinate derivative after tangential projection. -/
theorem partialDeriv_comp_projection_bounds {d : ℕ} (i : Fin d)
    {h : (Fin d → ℝ) → ℝ} (hh : ContDiff ℝ (⊤ : ℕ∞) h)
    {s K : ℝ} (hs : 0 ≤ s) (hK : 0 ≤ K)
    (hfirst : ∀ x, ‖iteratedFDeriv ℝ 1 h x‖ ≤ K * s)
    (hsecond : ∀ x, ‖iteratedFDeriv ℝ 2 h x‖ ≤ K) :
    (∀ j x, |partialDeriv j (fun y => h (tangentialProjection i y)) x| ≤ K * s) ∧
    (∀ j x y, |partialDeriv j (fun z => h (tangentialProjection i z)) x -
      partialDeriv j (fun z => h (tangentialProjection i z)) y| ≤
      ((d : ℝ) * K) * radius (x - y)) := by
  classical
  have hd : Differentiable ℝ h := hh.differentiable (by simp)
  have hpd (j : Fin d) : Differentiable ℝ (partialDeriv j h) := by
    exact ((hh.fderiv_right (m := 1) (by simp)).clm_apply contDiff_const).differentiable
      (by norm_num)
  have hval (j : Fin d) (x : Fin d → ℝ) : |partialDeriv j h x| ≤ K * s := by
    have hnorm := (fderiv ℝ h x).le_opNorm (Pi.single j 1)
    rw [Pi.norm_single, norm_one, mul_one] at hnorm
    have hf1 := hfirst x
    rw [norm_iteratedFDeriv_one] at hf1
    have hq : |partialDeriv j h x| ≤ ‖fderiv ℝ h x‖ := by
      simpa only [partialDeriv, Real.norm_eq_abs] using hnorm
    exact hq.trans hf1
  have hsec (a b : Fin d) (x : Fin d → ℝ) : |secondPartial a b h x| ≤ K := by
    have hnorm := (iteratedFDeriv ℝ 2 h x).le_opNorm
      (![Pi.single a 1, Pi.single b 1] : Fin 2 → Fin d → ℝ)
    have hp : (∏ k : Fin 2,
        ‖(![Pi.single a (1 : ℝ), Pi.single b 1] : Fin 2 → Fin d → ℝ) k‖) = 1 := by
      simp [Fin.prod_univ_two, Pi.norm_single]
    rw [hp, mul_one] at hnorm
    have hq : |secondPartial a b h x| ≤ ‖iteratedFDeriv ℝ 2 h x‖ := by
      simpa only [secondPartial, Real.norm_eq_abs] using hnorm
    exact hq.trans (hsecond x)
  have hDbound (j : Fin d) (x : Fin d → ℝ) :
      ‖fderiv ℝ (partialDeriv j h) x‖ ≤ (d : ℝ) * K := by
    apply norm_linearMap_le_of_coordinate_bound _ hK
    intro k
    rw [fderiv_partialDeriv_apply
      ((hh.fderiv_right (m := 1) (by simp)).differentiable (by norm_num) x)]
    exact hsec k j x
  have hlip (j : Fin d) (x y : Fin d → ℝ) :
      |partialDeriv j h x - partialDeriv j h y| ≤ ((d : ℝ) * K) * ‖x - y‖ := by
    have h := convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hpd j z) (fun z _ => hDbound j z) (mem_univ y) (mem_univ x)
    simpa only [Real.norm_eq_abs] using h
  constructor
  · intro j x
    rw [partialDeriv_comp_tangentialProjection i j hd]
    split_ifs
    · simpa using mul_nonneg hK hs
    · exact hval j _
  · intro j x y
    rw [partialDeriv_comp_tangentialProjection i j hd,
      partialDeriv_comp_tangentialProjection i j hd]
    split_ifs
    · simp only [sub_self, abs_zero]
      exact mul_nonneg (mul_nonneg (Nat.cast_nonneg d) hK) (radius_nonneg _)
    · have hP : ‖tangentialProjection i x - tangentialProjection i y‖ ≤ radius (x - y) := by
        rw [← map_sub]
        exact (norm_tangentialProjection_le i (x - y)).trans (pi_norm_le_radius _)
      exact (hlip j _ _).trans (mul_le_mul_of_nonneg_left hP (by positivity))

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

/-- A smooth shear rounds the tangent unit ball and has arbitrarily small global
Hölder norms of all its first coordinate derivatives. -/
theorem exists_sphere_bottom_shear_small {d : ℕ} (i : Fin d)
    {σ ε : ℝ} (hσ : 0 < σ) (hσ' : σ < 1) (hε : 0 < ε) :
    ∃ (g : (Fin d → ℝ) → ℝ) (r : ℝ),
      ContDiff ℝ (⊤ : ℕ∞) g ∧ 0 < r ∧ g 0 = 0 ∧
      (∀ y t, g (Function.update y i t) = g y) ∧
      (∀ y, 0 ≤ g y) ∧
      (∀ y, radius (y - Pi.single i 1) < 1 → 0 < flattenGraph i 1 g y i) ∧
      (∀ y, radius (y - Pi.single i 1) ≤ 1 → 0 ≤ flattenGraph i 1 g y i) ∧
      (∀ y, radius (y - Pi.single i 1) = 1 → ‖y‖ < r →
        flattenGraph i 1 g y i = 0) ∧
      (∀ y, ‖y‖ < r → (radius (y - Pi.single i 1) < 1 ↔
        0 < flattenGraph i 1 g y i)) ∧
      ∀ j, c0HolderNorm σ univ (partialDeriv j g) ≤ ENNReal.ofReal ε := by
  obtain ⟨g, r, hg, hr, hg0, hind, hnonneg, hopen, hclosed, hsphere, hlocal⟩ :=
    exists_sphere_bottom_shear_local i
  have hD0 := fderiv_sphere_shear_eq_zero_at_origin i hr hnonneg hsphere
  obtain ⟨R, K, hR, hK, hcut⟩ := exists_cutoff_product_derivative_bounds hg hg0 hD0
  obtain ⟨δ, hδ, hδbound⟩ := exists_c0HolderNorm_le_of_scaled_abs_and_lipschitz
    (d := d) hσ hσ' hε hK (show 0 ≤ (d : ℝ) * K by positivity)
  let s : ℝ := min R δ / 2
  have hs : 0 < s := half_pos (lt_min hR hδ)
  have hsR : s < R := by dsimp [s]; linarith [min_le_left R δ]
  have hsδ : s < δ := by dsimp [s]; linarith [min_le_right R δ]
  obtain ⟨χ, hχ, hsupp, hone, hrange, hjets⟩ := hcut s hs hsR
  let η : (Fin d → ℝ) → ℝ := fun y => χ (tangentialProjection i y)
  have hη : ContDiff ℝ (⊤ : ℕ∞) η := hχ.comp (tangentialProjection i).contDiff
  have hηind (y : Fin d → ℝ) (t : ℝ) : η (Function.update y i t) = η y := by
    have hp : tangentialProjection i (Function.update y i t) = tangentialProjection i y := by
      rw [tangentialProjection_apply, tangentialProjection_apply, Function.update_idem]
    exact congrArg χ hp
  have hη0 (y : Fin d → ℝ) : 0 ≤ η y := (hrange _).1
  have hη1 (y : Fin d → ℝ) : η y ≤ 1 := (hrange _).2
  have hηnear : ∀ᶠ y in 𝓝 (0 : Fin d → ℝ), η y = 1 := by
    filter_upwards [Metric.ball_mem_nhds (0 : Fin d → ℝ) (show 0 < s / 4 by positivity)]
      with y hy
    have hy' : ‖y‖ < s / 4 := by simpa only [Metric.mem_ball, dist_zero_right] using hy
    exact hone _ ((norm_tangentialProjection_le i y).trans_lt hy')
  obtain ⟨r', hr', hnew, hnew0, hnewind, hnewnonneg, hnewopen, hnewclosed,
    hnewsphere, hnewlocal⟩ :=
    sphere_shear_mul_cutoff i hg hr hg0 hind hnonneg hopen hclosed hsphere hlocal
      hη hηind hη0 hη1 hηnear
  refine ⟨fun y => η y * g y, r', hnew, hr', hnew0, hnewind, hnewnonneg,
    hnewopen, hnewclosed, hnewsphere, hnewlocal, ?_⟩
  have heq : (fun y => η y * g y) =
      fun y => (χ (tangentialProjection i y) * g (tangentialProjection i y)) := by
    funext y
    simp only [η, comp_tangentialProjection i hind]
  have hprod : ContDiff ℝ (⊤ : ℕ∞) (fun y => χ y * g y) := hχ.mul hg
  have hval := partialDeriv_comp_projection_bounds i hprod hs.le hK
    (fun x => (hjets x).1) (fun x => (hjets x).2)
  intro j
  rw [heq]
  exact hδbound s hs hsδ _ (hval.1 j) (hval.2 j)

end LatticeProb.Elliptic
