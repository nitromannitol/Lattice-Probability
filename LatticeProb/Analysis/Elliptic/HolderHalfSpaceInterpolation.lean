import LatticeProb.Analysis.Elliptic.HolderTrace
import LatticeProb.Analysis.Elliptic.HolderCompositionConvex

/-!
# Forward-difference interpolation on a half-space

Coordinate segments with nonnegative parameters remain in the half-space. Mean-value estimates
along these segments compare coordinate derivatives with forward differences.
-/

namespace LatticeProb.Elliptic.HolderExtension

open Set LatticeProb.Euclidean.Lattice
open scoped Topology

noncomputable section

variable {d : ℕ}

/-- A nonnegative displacement in a coordinate direction stays inside the half-space. -/
theorem add_smul_single_mem_halfSpace (n i : Fin d) {x : E d} (hx : x ∈ halfSpace n)
    {t : ℝ} (ht : 0 ≤ t) : x + t • Pi.single i (1 : ℝ) ∈ halfSpace n := by
  change 0 < x n at hx
  change 0 < (x + t • (Pi.single i (1 : ℝ) : E d)) n
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  split_ifs with hi
  · simp only [mul_one]
    linarith
  · simp only [mul_zero, add_zero]
    exact hx

/-- A coordinate derivative attains a difference quotient when the segment stays in an open set. -/
theorem exists_partialDeriv_eq_forward_slope_of_mem_segment {S : Set (E d)}
    (hopen : IsOpen S) (i : Fin d) {f : E d → ℝ} (hf : ContDiffOn ℝ 1 f S)
    {x : E d} {h : ℝ} (hh : 0 < h)
    (hmem : ∀ t ∈ Icc (0 : ℝ) h, x + t • Pi.single i (1 : ℝ) ∈ S) :
    ∃ s ∈ Ioo 0 h, partialDeriv i f (x + s • Pi.single i (1 : ℝ)) =
      (f (x + h • Pi.single i (1 : ℝ)) - f x) / h := by
  have hc : ContinuousOn (fun t : ℝ => f (x + t • Pi.single i (1 : ℝ))) (Icc 0 h) :=
    hf.continuousOn.comp (by fun_prop) hmem
  have hd : ∀ t ∈ Ioo (0 : ℝ) h, HasDerivAt
      (fun t : ℝ => f (x + t • Pi.single i (1 : ℝ)))
      (partialDeriv i f (x + t • Pi.single i (1 : ℝ))) t := by
    intro t ht
    have hf' := (hf.contDiffAt (hopen.mem_nhds (hmem t (Ioo_subset_Icc_self ht)))).differentiableAt
      (by norm_num)
    have hp : HasDerivAt (fun t : ℝ => x + t • Pi.single i (1 : ℝ)) (Pi.single i 1) t := by
      simpa using ((hasDerivAt_id' t).smul_const (Pi.single i (1 : ℝ))).const_add x
    exact hf'.hasFDerivAt.comp_hasDerivAt t hp
  obtain ⟨s, hs, he⟩ := exists_hasDerivAt_eq_slope _ _ hh hc hd
  refine ⟨s, hs, ?_⟩
  simpa only [sub_zero, zero_smul, add_zero] using he

/-- A coordinate derivative takes the value of a forward difference quotient at an interior
point of the segment. -/
theorem exists_partialDeriv_eq_forward_slope (n i : Fin d) {f : E d → ℝ}
    (hf : ContDiffOn ℝ 1 f (halfSpace n)) {x : E d} (hx : x ∈ halfSpace n)
    {h : ℝ} (hh : 0 < h) :
    ∃ s ∈ Ioo 0 h, partialDeriv i f (x + s • Pi.single i (1 : ℝ)) =
      (f (x + h • Pi.single i (1 : ℝ)) - f x) / h := by
  exact exists_partialDeriv_eq_forward_slope_of_mem_segment
    (isOpen_lt continuous_const (continuous_apply n)) i hf hh
    (fun _ ht => add_smul_single_mem_halfSpace n i hx ht.1)

private theorem radius_add_le (a b : E d) : radius (a + b) ≤ radius a + radius b := by
  simp only [radius_norm]
  change ‖(WithLp.toLp 2 a : EuclideanSpace ℝ (Fin d)) + WithLp.toLp 2 b‖ ≤ _
  exact norm_add_le _ _

private theorem radius_smul_single (i : Fin d) (t : ℝ) :
    radius (t • Pi.single i (1 : ℝ)) = |t| := by
  have heq : t • Pi.single i (1 : ℝ) = Pi.single i t := by
    ext k
    by_cases h : k = i <;> simp [h]
  rw [heq, radius_norm]
  change ‖(PiLp.single 2 i t : EuclideanSpace ℝ (Fin d))‖ = |t|
  rw [PiLp.norm_single, Real.norm_eq_abs]

/-- A point reached by two forward coordinate displacements of at most `h` is at Euclidean
radius at most `2h` from the starting point. -/
theorem radius_sub_add_two_smul_single_le (x : E d) (i j : Fin d) {h s t : ℝ}
    (hs : s ∈ Icc 0 h) (ht : t ∈ Icc 0 h) :
    radius (x - (x + s • Pi.single i (1 : ℝ) + t • Pi.single j (1 : ℝ))) ≤ 2 * h := by
  have heq : x - (x + s • Pi.single i (1 : ℝ) + t • Pi.single j (1 : ℝ)) =
      (-s) • Pi.single i (1 : ℝ) + (-t) • Pi.single j (1 : ℝ) := by
    ext k
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [heq]
  let v : E d := (-s) • Pi.single i (1 : ℝ)
  let w : E d := (-t) • Pi.single j (1 : ℝ)
  have hvw : radius (v + w) ≤ radius v + radius w := radius_add_le v w
  have hv : radius v = s := by
    dsimp only [v]
    rw [radius_smul_single, abs_neg, abs_of_nonneg hs.1]
  have hw : radius w = t := by
    dsimp only [w]
    rw [radius_smul_single, abs_neg, abs_of_nonneg ht.1]
  change radius (v + w) ≤ 2 * h
  linarith [hs.2, ht.2]

private theorem hasDerivAt_coord_of_contDiffOn (n i : Fin d) {f : E d → ℝ}
    (hf : ContDiffOn ℝ 1 f (halfSpace n)) {x : E d} (hx : x ∈ halfSpace n)
    {s : ℝ} (hs : 0 ≤ s) :
    HasDerivAt (fun t : ℝ => f (x + t • Pi.single i (1 : ℝ)))
      (partialDeriv i f (x + s • Pi.single i (1 : ℝ))) s := by
  have hopen : IsOpen (halfSpace n) := isOpen_lt continuous_const (continuous_apply n)
  have hf' := (hf.contDiffAt (hopen.mem_nhds (add_smul_single_mem_halfSpace n i hx hs))).differentiableAt
    (by norm_num)
  have hp : HasDerivAt (fun t : ℝ => x + t • Pi.single i (1 : ℝ)) (Pi.single i 1) s := by
    simpa using ((hasDerivAt_id' s).smul_const (Pi.single i (1 : ℝ))).const_add x
  exact hf'.hasFDerivAt.comp_hasDerivAt s hp

private theorem exists_partialDeriv_sub_eq_forward_slope (n i : Fin d) {f : E d → ℝ}
    (hf : ContDiffOn ℝ 1 f (halfSpace n)) {x y : E d} (hx : x ∈ halfSpace n)
    (hy : y ∈ halfSpace n) {h : ℝ} (hh : 0 < h) :
    ∃ s ∈ Ioo 0 h,
      partialDeriv i f (y + s • Pi.single i (1 : ℝ)) -
          partialDeriv i f (x + s • Pi.single i (1 : ℝ)) =
        ((f (y + h • Pi.single i (1 : ℝ)) - f (x + h • Pi.single i (1 : ℝ))) -
          (f y - f x)) / h := by
  have hcont (z : E d) (hz : z ∈ halfSpace n) :
      ContinuousOn (fun t : ℝ => f (z + t • Pi.single i (1 : ℝ))) (Icc 0 h) :=
    hf.continuousOn.comp (by fun_prop)
      (fun _ ht => add_smul_single_mem_halfSpace n i hz ht.1)
  have hd : ∀ t ∈ Ioo (0 : ℝ) h, HasDerivAt
      (fun t : ℝ => f (y + t • Pi.single i (1 : ℝ)) - f (x + t • Pi.single i (1 : ℝ)))
      (partialDeriv i f (y + t • Pi.single i (1 : ℝ)) -
        partialDeriv i f (x + t • Pi.single i (1 : ℝ))) t := by
    intro t ht
    exact (hasDerivAt_coord_of_contDiffOn n i hf hy ht.1.le).sub
      (hasDerivAt_coord_of_contDiffOn n i hf hx ht.1.le)
  obtain ⟨s, hs, he⟩ := exists_hasDerivAt_eq_slope _ _ hh ((hcont y hy).sub (hcont x hx)) hd
  exact ⟨s, hs, by simpa only [Pi.sub_apply, sub_zero, zero_smul, add_zero] using he⟩

/-- A Hölder increment bound for a Hessian component and a value bound control that component
at every point of the half-space. -/
theorem abs_secondPartial_le_of_halfSpace_increment (n i j : Fin d)
    {σ h U H : ℝ} (hσ : 0 < σ) (hh : 0 < h) (hH : 0 ≤ H)
    {u : E d → ℝ} (hu : ContDiffOn ℝ 2 u (halfSpace n))
    (hu0 : ∀ x ∈ halfSpace n, |u x| ≤ U)
    (hinc : ∀ x ∈ halfSpace n, ∀ y ∈ halfSpace n,
      |secondPartial i j u x - secondPartial i j u y| ≤ H * radius (x - y) ^ σ)
    {x : E d} (hx : x ∈ halfSpace n) :
    |secondPartial i j u x| ≤ 4 * U / h ^ 2 + H * (2 * h) ^ σ := by
  have hopen : IsOpen (halfSpace n) := isOpen_lt continuous_const (continuous_apply n)
  have hu1 : ContDiffOn ℝ 1 u (halfSpace n) := hu.of_le (by norm_num)
  have hdu : ContDiffOn ℝ 1 (partialDeriv i u) (halfSpace n) :=
    (hu.fderiv_of_isOpen hopen (by norm_num)).clm_apply contDiffOn_const
  let ei : E d := Pi.single i 1
  let ej : E d := Pi.single j 1
  have hxj : x + h • ej ∈ halfSpace n := add_smul_single_mem_halfSpace n j hx hh.le
  obtain ⟨s, hs, hslope⟩ := exists_partialDeriv_sub_eq_forward_slope n i hu1 hx hxj hh
  have hxs : x + s • ei ∈ halfSpace n := add_smul_single_mem_halfSpace n i hx hs.1.le
  obtain ⟨t, ht, htSlope⟩ := exists_partialDeriv_eq_forward_slope n j hdu hxs hh
  let z : E d := x + s • ei + t • ej
  have hz : z ∈ halfSpace n := add_smul_single_mem_halfSpace n j hxs ht.1.le
  have hlocal := hu.contDiffAt (hopen.mem_nhds hz)
  have hfd : DifferentiableAt ℝ (fderiv ℝ u) z :=
    (hlocal.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hshift : x + h • ej + s • ei = x + s • ei + h • ej := by abel
  have hslope' : partialDeriv i u (x + s • ei + h • ej) - partialDeriv i u (x + s • ei) =
      ((u (x + h • ej + h • ei) - u (x + h • ei)) - (u (x + h • ej) - u x)) / h := by
    simpa only [ei, ej, hshift] using hslope
  have hsecond : secondPartial i j u z =
      ((u (x + h • ej + h • ei) - u (x + h • ei)) - (u (x + h • ej) - u x)) / h ^ 2 := by
    change fderiv ℝ (partialDeriv i u) z (Pi.single j 1) = _ at htSlope
    rw [fderiv_partialDeriv_apply hfd i j, secondPartial_comm hlocal j i, hslope'] at htSlope
    simpa only [div_div, pow_two] using htSlope
  have hb0 := hu0 x hx
  have hb1 := hu0 (x + h • ei) (add_smul_single_mem_halfSpace n i hx hh.le)
  have hb2 := hu0 (x + h • ej) hxj
  have hb3 := hu0 (x + h • ej + h • ei) (add_smul_single_mem_halfSpace n i hxj hh.le)
  have hquad : |(u (x + h • ej + h • ei) - u (x + h • ei)) -
      (u (x + h • ej) - u x)| ≤ 4 * U := by
    have h1 := abs_sub (u (x + h • ej + h • ei)) (u (x + h • ei))
    have h2 := abs_sub (u (x + h • ej)) (u x)
    have h3 := abs_sub (u (x + h • ej + h • ei) - u (x + h • ei))
      (u (x + h • ej) - u x)
    linarith
  have hsecondBound : |secondPartial i j u z| ≤ 4 * U / h ^ 2 := by
    rw [hsecond, abs_div, abs_of_pos (sq_pos_of_pos hh)]
    exact div_le_div_of_nonneg_right hquad (sq_nonneg h)
  have hr : radius (x - z) ≤ 2 * h :=
    radius_sub_add_two_smul_single_le x i j ⟨hs.1.le, hs.2.le⟩ ⟨ht.1.le, ht.2.le⟩
  have hpow : radius (x - z) ^ σ ≤ (2 * h) ^ σ :=
    Real.rpow_le_rpow (radius_nonneg _) hr hσ.le
  calc |secondPartial i j u x| ≤
      |secondPartial i j u x - secondPartial i j u z| + |secondPartial i j u z| := by
        have h := abs_add_le (secondPartial i j u x - secondPartial i j u z) (secondPartial i j u z)
        simpa only [sub_add_cancel] using h
    _ ≤ H * radius (x - z) ^ σ + 4 * U / h ^ 2 :=
      add_le_add (hinc x hx z hz) hsecondBound
    _ ≤ 4 * U / h ^ 2 + H * (2 * h) ^ σ := by
      linarith [mul_le_mul_of_nonneg_left hpow hH]


/-- A value bound and a bound on one pure second derivative control the corresponding first
coordinate derivative in the half-space. -/
theorem abs_partialDeriv_le_of_halfSpace_bounds (n i : Fin d) {h U M : ℝ} (hh : 0 < h)
    {u : E d → ℝ} (hu : ContDiffOn ℝ 2 u (halfSpace n))
    (hu0 : ∀ x ∈ halfSpace n, |u x| ≤ U)
    (hu2 : ∀ x ∈ halfSpace n, |secondPartial i i u x| ≤ M)
    {x : E d} (hx : x ∈ halfSpace n) :
    |partialDeriv i u x| ≤ 2 * U / h + h * M := by
  have hopen : IsOpen (halfSpace n) := isOpen_lt continuous_const (continuous_apply n)
  have hu1 : ContDiffOn ℝ 1 u (halfSpace n) := hu.of_le (by norm_num)
  have hdu : ContDiffOn ℝ 1 (partialDeriv i u) (halfSpace n) :=
    (hu.fderiv_of_isOpen hopen (by norm_num)).clm_apply contDiffOn_const
  have hM : 0 ≤ M := (abs_nonneg _).trans (hu2 x hx)
  let ei : E d := Pi.single i 1
  obtain ⟨s, hs, hslope⟩ := exists_partialDeriv_eq_forward_slope n i hu1 hx hh
  have hbound : |partialDeriv i u (x + s • ei)| ≤ 2 * U / h := by
    rw [hslope, abs_div, abs_of_pos hh]
    apply div_le_div_of_nonneg_right _ hh.le
    have hb1 := hu0 (x + h • ei) (add_smul_single_mem_halfSpace n i hx hh.le)
    have hb0 := hu0 x hx
    have hab := abs_sub (u (x + h • ei)) (u x)
    linarith
  obtain ⟨t, ht, htSlope⟩ := exists_partialDeriv_eq_forward_slope n i hdu hx hs.1
  let z : E d := x + t • ei
  have hz : z ∈ halfSpace n := add_smul_single_mem_halfSpace n i hx ht.1.le
  have hlocal := hu.contDiffAt (hopen.mem_nhds hz)
  have hfd : DifferentiableAt ℝ (fderiv ℝ u) z :=
    (hlocal.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  change fderiv ℝ (partialDeriv i u) z (Pi.single i 1) = _ at htSlope
  rw [fderiv_partialDeriv_apply hfd i i] at htSlope
  have heq : partialDeriv i u (x + s • ei) - partialDeriv i u x =
      secondPartial i i u z * s := ((eq_div_iff hs.1.ne').mp htSlope).symm
  have hdiff : |partialDeriv i u (x + s • ei) - partialDeriv i u x| ≤ h * M := by
    rw [heq, abs_mul, abs_of_pos hs.1]
    calc |secondPartial i i u z| * s ≤ M * s :=
          mul_le_mul_of_nonneg_right (hu2 z hz) hs.1.le
      _ ≤ M * h := mul_le_mul_of_nonneg_left hs.2.le hM
      _ = h * M := mul_comm _ _
  calc |partialDeriv i u x| ≤
      |partialDeriv i u (x + s • ei)| +
        |partialDeriv i u (x + s • ei) - partialDeriv i u x| := by
        have h := abs_sub (partialDeriv i u (x + s • ei))
          (partialDeriv i u (x + s • ei) - partialDeriv i u x)
        simpa only [sub_sub_cancel] using h
    _ ≤ 2 * U / h + h * M := add_le_add hbound hdiff


end
end LatticeProb.Elliptic.HolderExtension
