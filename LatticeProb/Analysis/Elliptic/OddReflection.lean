import LatticeProb.Analysis.Elliptic.HolderReflection

/-!
# Odd reflection at a flat boundary

A zero-trace Hölder function admits a quantitative odd reflection. Compatible
second-order boundary jets give a twice continuously differentiable extension.
-/

namespace LatticeProb.Elliptic.HolderExtension

open Set LatticeProb.Euclidean.Lattice
open scoped ENNReal BigOperators

noncomputable section

/-- Odd reflection across the coordinate hyperplane. -/
def oddReflect {d : ℕ} (i : Fin d) (f : E d → ℝ) (x : E d) : ℝ :=
  if 0 ≤ x i then f x else -f (reflect i 1 x)

private theorem reflect_involutive {d : ℕ} (i : Fin d) (x : E d) :
    reflect i 1 (reflect i 1 x) = x := by
  ext j
  by_cases h : j = i
  · subst j
    simp [reflect]
  · simp [reflect, Function.update_of_ne h]

/-- Reflection in a coordinate hyperplane preserves Euclidean distances. -/
theorem radius_reflect_sub {d : ℕ} (i : Fin d) (x y : E d) :
    radius (reflect i 1 x - reflect i 1 y) = radius (x - y) := by
  simp only [radius]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : j = i
  · subst j
    simp only [reflect, Function.update_self, div_one, Pi.sub_apply]
    ring
  · simp [reflect, Function.update_of_ne h]

private theorem radius_projection {d : ℕ} (i : Fin d) (x : E d) :
    radius (x - Function.update x i 0) = |x i| := by
  apply (sq_eq_sq₀ (radius_nonneg _) (abs_nonneg _)).mp
  rw [radius_sq, sq_abs]
  calc
    _ = (x - Function.update x i 0) i ^ 2 := by
      apply Finset.sum_eq_single i
      · intro j _ hji
        simp [Function.update_of_ne hji]
      · simp
    _ = _ := by simp

private theorem radius_sub_comm {d : ℕ} (x y : E d) :
    radius (x - y) = radius (y - x) := by
  simp only [radius, Pi.sub_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem holderSeminorm_le_of_increment {d : ℕ} {S : Set (E d)}
    {g : E d → ℝ} {σ B : ℝ}
    (hg : ∀ x ∈ S, ∀ y ∈ S, |g x - g y| ≤ B * radius (x - y) ^ σ) :
    holderSeminorm σ S g ≤ ENNReal.ofReal B := by
  refine iSup_le fun x => iSup_le fun hx => iSup_le fun y => iSup_le fun hy =>
    iSup_le fun hxy => ENNReal.ofReal_le_ofReal ?_
  exact (div_le_iff₀ (Real.rpow_pos_of_pos (radius_pos (sub_ne_zero.mpr hxy)) σ)).mpr
    (hg x hx y hy)

/-- Zero-trace data extend oddly with at most twice the original Hölder norm. -/
theorem c0HolderNorm_oddReflect_le {d : ℕ} (i : Fin d) {σ : ℝ}
    (hσ : 0 < σ) (_hσ' : σ < 1) {S : Set (Fin d → ℝ)}
    (hS : ∀ x ∈ S, 0 ≤ x i ∧ Function.update x i 0 ∈ S)
    {f : (Fin d → ℝ) → ℝ} (hf : ∀ x ∈ S, x i = 0 → f x = 0) :
    c0HolderNorm σ (S ∪ (reflect i 1) '' S) (oddReflect i f) ≤
      2 * c0HolderNorm σ S f := by
  classical
  by_cases hn : c0HolderNorm σ S f = ⊤
  · simp [hn]
  have hn' : c0HolderNorm σ S f < ⊤ := lt_top_iff_ne_top.mpr hn
  let H := (holderSeminorm σ S f).toReal
  let A := (supNorm S f).toReal
  have hH : 0 ≤ H := ENNReal.toReal_nonneg
  have hfinH : holderSeminorm σ S f ≠ ⊤ := (lt_of_le_of_lt le_add_self hn').ne
  have hfinA : supNorm S f ≠ ⊤ := (lt_of_le_of_lt le_self_add hn').ne
  have hmem {x : E d} (hx : x ∈ S ∪ (reflect i 1) '' S) :
      (if 0 ≤ x i then x else reflect i 1 x) ∈ S := by
    rcases hx with hx | ⟨z, hz, rfl⟩
    · simp [hS x hx |>.1, hx]
    · by_cases hz0 : z i = 0
      · have he : reflect i 1 z = z := by simp [reflect, hz0]
        simp [he, (hS z hz).1, hz]
      · have hzpos : 0 < z i := lt_of_le_of_ne (hS z hz).1 (Ne.symm hz0)
        have hneg : ¬ 0 ≤ (reflect i 1 z) i := by simp [reflect, not_le, hzpos]
        simp [hneg, reflect_involutive, hz]
  let P : E d → E d := fun x => if 0 ≤ x i then x else reflect i 1 x
  have hbound (x : E d) (hx : x ∈ S ∪ (reflect i 1) '' S) :
      |oddReflect i f x| ≤ A := by
    have h := abs_le_supNorm_toReal_of_c0HolderNorm_lt_top hn' (hmem hx)
    by_cases hxi : 0 ≤ x i <;> simpa [oddReflect, P, hxi] using h
  have hcross (x y : E d) (hx : x ∈ S ∪ (reflect i 1) '' S)
      (hy : y ∈ S ∪ (reflect i 1) '' S) (hx0 : 0 ≤ x i) (hy0 : y i < 0) :
      |oddReflect i f x - oddReflect i f y| ≤ 2 * H * radius (x - y) ^ σ := by
    have hxS : x ∈ S := by simpa [hx0] using hmem hx
    have hyS : reflect i 1 y ∈ S := by simpa [not_le_of_gt hy0] using hmem hy
    have hz (z : E d) (hzS : z ∈ S) : |f z| ≤ H * |z i| ^ σ := by
      have h := abs_sub_le_holderSeminorm_toReal hn' hzS (hS z hzS).2
      rw [hf _ (hS z hzS).2 (by simp), sub_zero, radius_projection] at h
      exact h
    have hcoord : |x i - y i| ≤ radius (x - y) := by
      simpa only [Pi.sub_apply] using abs_coord_le_radius (x - y) i
    have hxrad : |x i| ≤ radius (x - y) := by
      rw [abs_of_nonneg hx0]
      have : 0 ≤ x i - y i := by linarith
      rw [abs_of_nonneg this] at hcoord
      linarith
    have hyrad : |(reflect i 1 y) i| ≤ radius (x - y) := by
      have hyref : (reflect i 1 y) i = -y i := by simp [reflect]
      rw [hyref, abs_of_nonneg (neg_nonneg.mpr hy0.le)]
      have : 0 ≤ x i - y i := by linarith
      rw [abs_of_nonneg this] at hcoord
      linarith
    have hb1 := (hz x hxS).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (abs_nonneg _) hxrad hσ.le) hH)
    have hb2 := (hz (reflect i 1 y) hyS).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (abs_nonneg _) hyrad hσ.le) hH)
    simp only [oddReflect, hx0, not_le_of_gt hy0, ↓reduceIte, sub_neg_eq_add]
    calc
      _ ≤ |f x| + |f (reflect i 1 y)| := abs_add_le _ _
      _ ≤ _ := by nlinarith
  have hinc (x : E d) (hx : x ∈ S ∪ (reflect i 1) '' S)
      (y : E d) (hy : y ∈ S ∪ (reflect i 1) '' S) :
      |oddReflect i f x - oddReflect i f y| ≤ 2 * H * radius (x - y) ^ σ := by
    by_cases hx0 : 0 ≤ x i <;> by_cases hy0 : 0 ≤ y i
    · have h := abs_sub_le_holderSeminorm_toReal hn' (by simpa [hx0] using hmem hx)
          (by simpa [hy0] using hmem hy)
      simp only [oddReflect, hx0, hy0, ↓reduceIte]
      nlinarith [mul_nonneg hH (Real.rpow_nonneg (radius_nonneg (x-y)) σ)]
    · exact hcross x y hx hy hx0 (lt_of_not_ge hy0)
    · simpa only [abs_sub_comm, radius_sub_comm y x] using
        hcross y x hy hx hy0 (lt_of_not_ge hx0)
    · have h := abs_sub_le_holderSeminorm_toReal hn' (by simpa [hx0] using hmem hx)
          (by simpa [hy0] using hmem hy)
      rw [radius_reflect_sub] at h
      simp only [oddReflect, hx0, hy0, ↓reduceIte]
      rw [show -f (reflect i 1 x) - -f (reflect i 1 y) =
        -(f (reflect i 1 x) - f (reflect i 1 y)) by ring, abs_neg]
      nlinarith [mul_nonneg hH (Real.rpow_nonneg (radius_nonneg (x-y)) σ)]
  have hs : supNorm (S ∪ (reflect i 1) '' S) (oddReflect i f) ≤ supNorm S f := by
    calc
      _ ≤ ENNReal.ofReal A := iSup_le fun x => iSup_le fun hx =>
        ENNReal.ofReal_le_ofReal (hbound x hx)
      _ = _ := ENNReal.ofReal_toReal hfinA
  have hh : holderSeminorm σ (S ∪ (reflect i 1) '' S) (oddReflect i f) ≤
      2 * holderSeminorm σ S f := by
    calc
      _ ≤ ENNReal.ofReal (2 * H) := holderSeminorm_le_of_increment hinc
      _ = _ := by rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_toReal hfinH]; norm_num
  unfold c0HolderNorm
  calc
    _ ≤ supNorm S f + 2 * holderSeminorm σ S f := add_le_add hs hh
    _ ≤ 2 * (supNorm S f + holderSeminorm σ S f) := by
      rw [mul_add]
      have hs2 : supNorm S f ≤ 2 * supNorm S f := by
        rw [two_mul]
        exact le_add_self
      exact add_le_add hs2 le_rfl

private def normalProjection {d : ℕ} (i : Fin d) : E d →L[ℝ] E d :=
  (ContinuousLinearMap.single ℝ (fun _ : Fin d => ℝ) i).comp (ContinuousLinearMap.proj i)

private def tangentialProjection {d : ℕ} (i : Fin d) : E d →L[ℝ] E d :=
  ContinuousLinearMap.id ℝ (E d) - normalProjection i

private def reflectionLinear {d : ℕ} (i : Fin d) : E d →L[ℝ] E d :=
  ContinuousLinearMap.id ℝ (E d) - (2 : ℝ) • normalProjection i

private theorem normalProjection_apply {d : ℕ} (i : Fin d) (v : E d) :
    normalProjection i v = v i • Pi.single i 1 := by
  ext j
  simp [normalProjection, Pi.single_apply]

private theorem tangentialProjection_coord {d : ℕ} (i : Fin d) (v : E d) :
    tangentialProjection i v i = 0 := by
  simp [tangentialProjection, normalProjection]

private theorem tangentialProjection_of_zero {d : ℕ} (i : Fin d) {v : E d} (hv : v i = 0) :
    tangentialProjection i v = v := by
  ext j
  simp [tangentialProjection, normalProjection, hv]

private theorem reflectionLinear_eq_reflect {d : ℕ} (i : Fin d) (v : E d) :
    reflectionLinear i v = reflect i 1 v := by
  ext j
  by_cases h : j = i
  · subst j
    simp [reflectionLinear, normalProjection, reflect]
    ring
  · simp [reflectionLinear, normalProjection, reflect, h]

private theorem tangential_jets {d : ℕ} (i : Fin d) {u : E d → ℝ}
    (hu : ContDiff ℝ 2 u) (hu0 : ∀ x, x i = 0 → u x = 0)
    {x : E d} (hx : x i = 0) :
    (∀ v, fderiv ℝ u x (tangentialProjection i v) = 0) ∧
    (∀ v w, fderiv ℝ (fderiv ℝ u) x
      (tangentialProjection i v) (tangentialProjection i w) = 0) := by
  have heq : u ∘ tangentialProjection i = fun _ => 0 := by
    funext v
    exact hu0 _ (tangentialProjection_coord i v)
  have hxT : tangentialProjection i x = x := tangentialProjection_of_zero i hx
  constructor
  · intro v
    have h := congrArg (fun L : E d →L[ℝ] ℝ => L v)
      ((hu.differentiable (by norm_num) (tangentialProjection i x)).hasFDerivAt.comp x
        (tangentialProjection i).hasFDerivAt).fderiv
    rw [heq] at h
    simpa [hxT] using h.symm
  · intro v w
    have h := congrArg (fun L => L ![v, w])
      ((tangentialProjection i).iteratedFDeriv_comp_right hu x (i := 2) (by norm_num))
    rw [heq] at h
    simpa [hxT, iteratedFDeriv_two_apply] using h.symm

private theorem compatible_jets {d : ℕ} (i : Fin d) {u : E d → ℝ}
    (hu : ContDiff ℝ 2 u) (hu0 : ∀ x, x i = 0 → u x = 0)
    (hu2 : ∀ x, x i = 0 → secondPartial i i u x = 0)
    {x : E d} (hx : x i = 0) :
    (∀ v, fderiv ℝ u x v = -fderiv ℝ u x (reflectionLinear i v)) ∧
    (∀ v w, fderiv ℝ (fderiv ℝ u) x v w =
      -fderiv ℝ (fderiv ℝ u) x (reflectionLinear i v) (reflectionLinear i w)) := by
  obtain ⟨hD, hB⟩ := tangential_jets i hu hu0 hx
  have hnn (v w : E d) :
      fderiv ℝ (fderiv ℝ u) x (normalProjection i v) (normalProjection i w) = 0 := by
    rw [normalProjection_apply, normalProjection_apply]
    simp only [map_smul, smul_apply, smul_eq_mul]
    have h := hu2 x hx
    simp only [secondPartial, iteratedFDeriv_two_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one] at h
    rw [h]
    ring
  constructor
  · intro v
    have h := hD v
    simp only [tangentialProjection, sub_apply, ContinuousLinearMap.id_apply, map_sub] at h
    simp only [reflectionLinear, sub_apply, ContinuousLinearMap.id_apply,
      smul_apply, map_sub, map_smul, smul_eq_mul]
    linarith
  · intro v w
    have h := hB v w
    have hnn' := hnn v w
    simp only [tangentialProjection, sub_apply, ContinuousLinearMap.id_apply,
      map_sub] at h
    simp only [reflectionLinear, sub_apply, ContinuousLinearMap.id_apply,
      smul_apply, map_sub, map_smul, smul_eq_mul]
    linarith

private def composeHessian {d : ℕ} (A : E d →L[ℝ] E d)
    (B : E d →L[ℝ] E d →L[ℝ] ℝ) : E d →L[ℝ] E d →L[ℝ] ℝ :=
  ((ContinuousLinearMap.compL ℝ (E d) (E d) ℝ).flip A).comp (B.comp A)

private theorem composeHessian_apply {d : ℕ} (A : E d →L[ℝ] E d)
    (B : E d →L[ℝ] E d →L[ℝ] ℝ) (v w : E d) :
    composeHessian A B v w = B (A v) (A w) := rfl

/-- Odd reflection of a twice continuously differentiable function with compatible traces. -/
theorem contDiff_oddReflect_of_zero_trace {d : ℕ} (i : Fin d) {u : E d → ℝ} (hu : ContDiff ℝ 2 u)
    (hu0 : ∀ x, x i = 0 → u x = 0)
    (hu2 : ∀ x, x i = 0 → secondPartial i i u x = 0) :
    ContDiff ℝ 2 (oddReflect i u) := by
  classical
  let S : Set (E d) := {x | 0 ≤ x i}
  let Tset : Set (E d) := {x | x i ≤ 0}
  let g : E d → ℝ := fun x => -u (reflectionLinear i x)
  let D : E d → E d →L[ℝ] ℝ := fun x => fderiv ℝ u x
  let B : E d → E d →L[ℝ] E d →L[ℝ] ℝ := fun x => fderiv ℝ (fderiv ℝ u) x
  let G : E d → E d →L[ℝ] ℝ := fun x => -(D (reflectionLinear i x)).comp (reflectionLinear i)
  let C : E d → E d →L[ℝ] E d →L[ℝ] ℝ := fun x =>
    -composeHessian (reflectionLinear i) (B (reflectionLinear i x))
  have hs : IsClosed S := isClosed_le continuous_const (continuous_apply i)
  have ht : IsClosed Tset := isClosed_le (continuous_apply i) continuous_const
  have hcover : S ∪ Tset = univ := by
    ext x
    simp only [mem_union, mem_univ, iff_true]
    exact le_total 0 (x i)
  have hboundary (x : E d) (hx : x ∈ S ∩ Tset) : x i = 0 := le_antisymm hx.2 hx.1
  have hRx (x : E d) (hx : x i = 0) : reflectionLinear i x = x := by
    rw [reflectionLinear_eq_reflect]
    simp [reflect, hx]
  have hfg (x : E d) (hx : x ∈ S ∩ Tset) : u x = g x := by
    have hz := hboundary x hx
    simp [g, hRx x hz, hu0 x hz]
  have hDG (x : E d) (hx : x ∈ S ∩ Tset) : D x = G x := by
    ext v
    have hz := hboundary x hx
    have hh := (compatible_jets i hu hu0 hu2 hz).1 v
    simpa [D, G, hRx x hz] using hh
  have hBC (x : E d) (hx : x ∈ S ∩ Tset) : B x = C x := by
    ext v w
    have hz := hboundary x hx
    have hh := (compatible_jets i hu hu0 hu2 hz).2 v w
    simpa [B, C, composeHessian_apply, hRx x hz] using hh
  have hD : ContDiff ℝ 1 D := hu.fderiv_right (by norm_num)
  have hB : Continuous B := (hD.fderiv_right (m := 0) (by norm_num)).continuous
  have hC : Continuous C := by
    unfold C composeHessian B
    fun_prop
  have hderivD (x : E d) : HasFDerivAt D (B x) x :=
    (hD.differentiable (by norm_num) x).hasFDerivAt
  have hderivG (x : E d) : HasFDerivAt G (C x) x := by
    have h := (hderivD (reflectionLinear i x)).comp x (reflectionLinear i).hasFDerivAt
    have h' := (((ContinuousLinearMap.compL ℝ (E d) (E d) ℝ).flip
      (reflectionLinear i)).hasFDerivAt.comp x h).neg
    convert h' using 1 <;> ext v w <;> simp [G, C, composeHessian]
  have hfirst : ContDiff ℝ 1 (S.piecewise D G) :=
    contDiff_one_piecewise_of_closed_cover hcover hs ht hDG hBC
      hB.continuousOn hC.continuousOn
      (fun x _ => (hderivD x).hasFDerivWithinAt)
      (fun x _ => (hderivG x).hasFDerivWithinAt)
  have hresult : ContDiff ℝ 2 (S.piecewise u g) := by
    apply contDiff_succ_piecewise_of_closed_cover (n := 1) hcover hs ht hfg hDG hfirst
    · intro x hx
      exact (hu.differentiable (by norm_num) x).hasFDerivAt.hasFDerivWithinAt
    · intro x hx
      exact (((hu.differentiable (by norm_num) (reflectionLinear i x)).hasFDerivAt.comp x
        (reflectionLinear i).hasFDerivAt).neg).hasFDerivWithinAt
  convert hresult using 1
  funext x
  by_cases hx : 0 ≤ x i
  · simp [oddReflect, S, hx]
  · simp [oddReflect, S, hx, g, reflectionLinear_eq_reflect]

/-- On the zero-trace face, the Laplacian is the normal second partial. -/
theorem secondPartial_normal_eq_laplacian_of_zero_trace {d : ℕ} (i : Fin d)
    {u : E d → ℝ} (hu : ContDiff ℝ 2 u) (hu0 : ∀ x, x i = 0 → u x = 0)
    {x : E d} (hx : x i = 0) :
    secondPartial i i u x = laplacian u x := by
  classical
  have hz (j : Fin d) (hji : j ≠ i) : secondPartial j j u x = 0 := by
    have hproj : tangentialProjection i (Pi.single j (1 : ℝ)) = Pi.single j 1 := by
      apply tangentialProjection_of_zero
      simp [Ne.symm hji]
    have h := (tangential_jets i hu hu0 hx).2 (Pi.single j 1) (Pi.single j 1)
    rw [hproj] at h
    simpa only [secondPartial, iteratedFDeriv_two_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one] using h
  unfold laplacian
  symm
  apply Finset.sum_eq_single i
  · intro j _ hji
    exact hz j hji
  · simp

private theorem reflectionLinear_single {d : ℕ} (i j : Fin d) :
    reflectionLinear i (Pi.single j (1 : ℝ)) =
      (if j = i then (-1 : ℝ) else 1) • Pi.single j 1 := by
  ext k
  by_cases hji : j = i <;> by_cases hki : k = i <;> by_cases hkj : k = j <;>
    simp [reflectionLinear, normalProjection, hji, hki, hkj] at *; norm_num

private theorem secondPartial_neg_reflection {d : ℕ} (i j : Fin d)
    {u : E d → ℝ} (hu : ContDiff ℝ 2 u) (x : E d) :
    secondPartial j j (fun y => -u (reflectionLinear i y)) x =
      -secondPartial j j u (reflectionLinear i x) := by
  have hcomp := (reflectionLinear i).iteratedFDeriv_comp_right hu x (i := 2) (by norm_num)
  unfold secondPartial
  change iteratedFDeriv ℝ 2 (-(u ∘ reflectionLinear i)) x
    ![Pi.single j 1, Pi.single j 1] = _
  rw [iteratedFDeriv_neg_apply]
  simp only [neg_apply]
  rw [hcomp]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply]
  rw [iteratedFDeriv_two_apply, iteratedFDeriv_two_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, reflectionLinear_single]
  split_ifs <;> simp

/-- Odd reflection commutes with the Laplacian when its boundary trace vanishes. -/
theorem laplacian_oddReflect {d : ℕ} (i : Fin d)
    {u : E d → ℝ} (hu : ContDiff ℝ 2 u) (hu0 : ∀ x, x i = 0 → u x = 0)
    (huΔ : ∀ x, x i = 0 → laplacian u x = 0) :
    laplacian (oddReflect i u) = oddReflect i (laplacian u) := by
  classical
  have hu2 (x : E d) (hx : x i = 0) : secondPartial i i u x = 0 := by
    rw [secondPartial_normal_eq_laplacian_of_zero_trace i hu hu0 hx, huΔ x hx]
  have hv : ContDiff ℝ 2 (oddReflect i u) := contDiff_oddReflect_of_zero_trace i hu hu0 hu2
  have hlap (f : E d → ℝ) (hf : ContDiff ℝ 2 f) : Continuous (laplacian f) := by
    unfold laplacian secondPartial
    apply continuous_finsetSum
    intro j _
    exact hf.continuous_iteratedFDeriv'.eval continuous_const
  have heqClosed : IsClosed {x : E d | laplacian (oddReflect i u) x = laplacian u x} :=
    isClosed_eq (hlap _ hv) (hlap _ hu)
  have hpos : halfSpace i ⊆ {x : E d | laplacian (oddReflect i u) x = laplacian u x} := by
    intro x hx
    have hopen : IsOpen (halfSpace i) := isOpen_lt continuous_const (continuous_apply i)
    have heq : oddReflect i u =ᶠ[nhds x] u := by
      filter_upwards [hopen.mem_nhds hx] with y hy
      simp [oddReflect, (show 0 ≤ y i from le_of_lt hy)]
    change laplacian (oddReflect i u) x = laplacian u x
    simp only [laplacian, secondPartial, (heq.iteratedFDeriv ℝ 2).eq_of_nhds]
  have hclosure : closure (halfSpace i) = {x : E d | 0 ≤ x i} := by
    change closure ((fun x : E d => x i) ⁻¹' Ioi (0 : ℝ)) = _
    rw [← (isOpenMap_eval i).preimage_closure_eq_closure_preimage (continuous_apply i),
      closure_Ioi]
    rfl
  funext x
  by_cases hx : 0 ≤ x i
  · have hh := heqClosed.closure_subset_iff.mpr hpos
    have hx' : x ∈ closure (halfSpace i) := by rw [hclosure]; exact hx
    simpa [oddReflect, hx] using hh hx'
  · have hxneg : x i < 0 := lt_of_not_ge hx
    let g : E d → ℝ := fun y => -u (reflectionLinear i y)
    have hopen : IsOpen {y : E d | y i < 0} := isOpen_lt (continuous_apply i) continuous_const
    have heq : oddReflect i u =ᶠ[nhds x] g := by
      filter_upwards [hopen.mem_nhds hxneg] with y hy
      simp [oddReflect, not_le_of_gt hy, g, reflectionLinear_eq_reflect]
    have heqLap : laplacian (oddReflect i u) x = laplacian g x := by
      simp only [laplacian, secondPartial, (heq.iteratedFDeriv ℝ 2).eq_of_nhds]
    rw [heqLap]
    simp only [oddReflect, hx, ↓reduceIte, ← reflectionLinear_eq_reflect]
    unfold laplacian
    simp only [g, secondPartial_neg_reflection i _ hu, Finset.sum_neg_distrib]

end
end LatticeProb.Elliptic.HolderExtension
