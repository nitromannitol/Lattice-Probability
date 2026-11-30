/- Adapted from Leonardo Bonanno's lean-formalizations (https://github.com/leobon12/lean-formalizations),
   source module SupercriticalLQGUniqueness.B2.DG20Conc.LaneCInwardPush at commit fdb5cad; only the module paths of local imports are changed.
   Declarations, examples and checks that the copied results do not use are omitted. -/
import LatticeProb.LQG.Supercritical.Uniqueness.B2.DG20Conc.PartC.Annuli

 









set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace SupercriticalLQGUniqueness.B2.DG20Conc

private def partCPushWeight (d q : ℝ) : ℝ := 1 + d * (5 - q)

 


theorem partC_push_radius {d r q : ℝ}
    (hd : 0 < d) (hdsmall : d ≤ 1 / 1000)
    (hrlo : 3 / 2 ≤ r) (hrhi : r ≤ 5 / 2)
    (hqlo : r ^ 2 ≤ q) (hqhi : q ≤ 2 * r ^ 2) :
    3 / 2 < partCPushWeight d q * r ∧
      partCPushWeight d q * r < 5 / 2 := by
  have hr0 : 0 ≤ r := by linarith
  have hr2 : r ^ 2 ≤ (5 / 2 : ℝ) ^ 2 := by nlinarith
  have hqmax : q ≤ 25 / 2 := by nlinarith
  have hq0 : 0 ≤ q := by nlinarith
  have hwpos : 0 < partCPushWeight d q := by
    unfold partCPushWeight
    by_cases h : q ≤ 5
    · nlinarith [mul_nonneg (le_of_lt hd) (sub_nonneg.2 h)]
    · have hprod : d * (q - 5) ≤ (1 / 1000 : ℝ) * (25 / 2 - 5) := by
        have h1 : d * (q - 5) ≤ (1 / 1000 : ℝ) * (q - 5) :=
          mul_le_mul_of_nonneg_right hdsmall (by linarith)
        have h2 : (1 / 1000 : ℝ) * (q - 5) ≤
            (1 / 1000 : ℝ) * (25 / 2 - 5) :=
          mul_le_mul_of_nonneg_left (by linarith) (by norm_num)
        exact h1.trans h2
      nlinarith
  constructor
  · by_cases hq5 : q ≤ 5
    · have hwge : 1 ≤ partCPushWeight d q := by
        unfold partCPushWeight
        nlinarith [mul_nonneg (le_of_lt hd) (sub_nonneg.2 hq5)]
      by_cases hrstrict : 3 / 2 < r
      · nlinarith [mul_nonneg (sub_nonneg.2 hwge) hr0]
      · have hre : r = 3 / 2 := by linarith
        subst r
        have hqstrict : q < 5 := by nlinarith [hqhi]
        have hprod : 0 < d * (5 - q) := mul_pos hd (by linarith)
        unfold partCPushWeight
        nlinarith
    · have hrstrict : 31 / 20 < r := by
        by_contra h
        have hrbound : r ≤ 31 / 20 := by linarith
        have hr2bound : r ^ 2 ≤ (31 / 20 : ℝ) ^ 2 := by nlinarith
        nlinarith [hqhi]
      have hprod : d * (q - 5) ≤ (1 / 1000 : ℝ) * (25 / 2 - 5) := by
        have h1 : d * (q - 5) ≤ (1 / 1000 : ℝ) * (q - 5) :=
          mul_le_mul_of_nonneg_right hdsmall (by linarith)
        have h2 : (1 / 1000 : ℝ) * (q - 5) ≤
            (1 / 1000 : ℝ) * (25 / 2 - 5) :=
          mul_le_mul_of_nonneg_left (by linarith) (by norm_num)
        exact h1.trans h2
      have hwge : 397 / 400 ≤ partCPushWeight d q := by
        unfold partCPushWeight
        nlinarith
      have hscale : (397 / 400 : ℝ) * r ≤ partCPushWeight d q * r :=
        mul_le_mul_of_nonneg_right hwge hr0
      nlinarith
  · by_cases hq5 : 5 ≤ q
    · have hwle : partCPushWeight d q ≤ 1 := by
        unfold partCPushWeight
        nlinarith [mul_nonpos_of_nonneg_of_nonpos (le_of_lt hd) (by linarith : 5 - q ≤ 0)]
      by_cases hrstrict : r < 5 / 2
      · nlinarith [mul_nonneg (sub_nonneg.2 hwpos.le) hr0,
          mul_le_mul_of_nonneg_right hwle hr0]
      · have hre : r = 5 / 2 := by linarith
        subst r
        have hqstrict : 5 < q := by nlinarith [hqlo]
        have hprod : d * (5 - q) < 0 := mul_neg_of_pos_of_neg hd (by linarith)
        unfold partCPushWeight
        nlinarith
    · have hrstrict : r < 23 / 10 := by
        by_contra h
        have hrbound : 23 / 10 ≤ r := by linarith
        have hr2bound : (23 / 10 : ℝ) ^ 2 ≤ r ^ 2 := by nlinarith
        nlinarith [hqlo]
      have hwle : partCPushWeight d q ≤ 201 / 200 := by
        unfold partCPushWeight
        have h1 : d * (5 - q) ≤ (1 / 1000 : ℝ) * (5 - q) :=
          mul_le_mul_of_nonneg_right hdsmall (by linarith)
        have h2 : (1 / 1000 : ℝ) * (5 - q) ≤ (1 / 1000 : ℝ) * 5 :=
          mul_le_mul_of_nonneg_left (by linarith) (by norm_num)
        nlinarith [h1.trans h2]
      have hscale : partCPushWeight d q * r ≤ (201 / 200 : ℝ) * r :=
        mul_le_mul_of_nonneg_right hwle hr0
      nlinarith

 
def partCSquareX (z : ℂ) : ℝ := z.re - 1 / 2
def partCSquareY (z : ℂ) : ℝ := z.im - 1 / 2
def partCSquareRadius (z : ℂ) : ℝ := max |partCSquareX z| |partCSquareY z|
def partCSquareNormSq (z : ℂ) : ℝ := partCSquareX z ^ 2 + partCSquareY z ^ 2
def partCSquareCenter : ℂ := ⟨1 / 2, 1 / 2⟩

 
def partCInwardPush (d : ℝ) (z : ℂ) : ℂ :=
  let w := partCPushWeight d (partCSquareNormSq z)
  ⟨1 / 2 + w * partCSquareX z, 1 / 2 + w * partCSquareY z⟩

theorem partC_inwardPush_continuous (d : ℝ) : Continuous (partCInwardPush d) := by
  unfold partCInwardPush partCPushWeight partCSquareNormSq partCSquareX partCSquareY
  simp_rw [Complex.mk_eq_add_mul_I]
  fun_prop

theorem partC_inwardPush_contDiff (d : ℝ) : ContDiff ℝ 1 (partCInwardPush d) := by
  let a : ℂ → ℝ := fun z =>
    1 / 2 + partCPushWeight d (partCSquareNormSq z) * partCSquareX z
  let b : ℂ → ℝ := fun z =>
    1 / 2 + partCPushWeight d (partCSquareNormSq z) * partCSquareY z
  have hre : ContDiff ℝ 1 (fun z : ℂ => z.re) := Complex.reCLM.contDiff
  have him : ContDiff ℝ 1 (fun z : ℂ => z.im) := Complex.imCLM.contDiff
  have ha : ContDiff ℝ 1 a := by
    dsimp [a, partCPushWeight, partCSquareNormSq, partCSquareX, partCSquareY]
    fun_prop
  have hb : ContDiff ℝ 1 b := by
    dsimp [b, partCPushWeight, partCSquareNormSq, partCSquareX, partCSquareY]
    fun_prop
  have hc : ContDiff ℝ 1 (fun z : ℂ => (a z : ℂ) + (b z : ℂ) * Complex.I) :=
    (Complex.ofRealCLM.contDiff.comp ha).add
      ((Complex.ofRealCLM.contDiff.comp hb).mul contDiff_const)
  convert hc using 1
  funext z
  exact Complex.mk_eq_add_mul_I (a z) (b z)

theorem partC_inwardPush_zero (z : ℂ) : partCInwardPush 0 z = z := by
  apply Complex.ext <;>
    simp [partCInwardPush, partCPushWeight, partCSquareNormSq,
      partCSquareX, partCSquareY]

theorem partC_inwardPush_tendsto (z : ℂ) :
    Filter.Tendsto (fun d : ℝ => partCInwardPush d z) (nhds 0) (nhds z) := by
  have hc : Continuous (fun d : ℝ => partCInwardPush d z) := by
    unfold partCInwardPush partCPushWeight
    simp_rw [Complex.mk_eq_add_mul_I]
    fun_prop
  simpa only [partC_inwardPush_zero] using (hc.tendsto (0 : ℝ))

 
theorem partC_closed_ring_radius (z : ℂ) (hz : z ∈ partCDoublePrimeCross) :
    3 / 2 ≤ partCSquareRadius z ∧ partCSquareRadius z ≤ 5 / 2 ∧
      partCSquareRadius z ^ 2 ≤ partCSquareNormSq z ∧
      partCSquareNormSq z ≤ 2 * partCSquareRadius z ^ 2 := by
  have hinner : interior partCInnerCluster =
      Set.Ioo (-1 : ℝ) 2 ×ℂ Set.Ioo (-1 : ℝ) 2 := by
    simp [partCInnerCluster, Complex.interior_reProdIm, interior_Icc]
  obtain ⟨houter, hnot⟩ := hz
  simp only [partCOuterCluster, Complex.mem_reProdIm, Set.mem_Icc] at houter
  rw [hinner] at hnot
  simp only [Complex.mem_reProdIm, Set.mem_Ioo, not_and] at hnot
  let x := partCSquareX z
  let y := partCSquareY z
  let r := partCSquareRadius z
  have hxabs : |x| ≤ 5 / 2 := abs_le.mpr
    ⟨by dsimp [x, partCSquareX]; linarith [houter.1.1],
      by dsimp [x, partCSquareX]; linarith [houter.1.2]⟩
  have hyabs : |y| ≤ 5 / 2 := abs_le.mpr
    ⟨by dsimp [y, partCSquareY]; linarith [houter.2.1],
      by dsimp [y, partCSquareY]; linarith [houter.2.2]⟩
  have hrhi : r ≤ 5 / 2 := by
    dsimp [r, partCSquareRadius]
    exact max_le hxabs hyabs
  have hrlo : 3 / 2 ≤ r := by
    by_contra h
    have hrlt : r < 3 / 2 := lt_of_not_ge h
    have hxlt : |x| < 3 / 2 :=
      (le_max_left (|x|) (|y|)).trans_lt (by simpa [r, partCSquareRadius] using hrlt)
    have hylt : |y| < 3 / 2 :=
      (le_max_right (|x|) (|y|)).trans_lt (by simpa [r, partCSquareRadius] using hrlt)
    have hxlo := (abs_lt.mp hxlt).1
    have hxhi := (abs_lt.mp hxlt).2
    have hylo := (abs_lt.mp hylt).1
    have hyhi := (abs_lt.mp hylt).2
    dsimp [x, y, partCSquareX, partCSquareY] at hxlo hxhi hylo hyhi
    exact hnot ⟨by linarith, by linarith⟩ (by linarith) (by linarith)
  have hxle : |x| ≤ r := by
    dsimp [r, partCSquareRadius]
    exact le_max_left _ _
  have hyle : |y| ≤ r := by
    dsimp [r, partCSquareRadius]
    exact le_max_right _ _
  have hr0 : 0 ≤ r := by linarith
  have hx2 : x ^ 2 ≤ r ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.2 hxle)
      (add_nonneg hr0 (abs_nonneg x)), sq_abs x]
  have hy2 : y ^ 2 ≤ r ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.2 hyle)
      (add_nonneg hr0 (abs_nonneg y)), sq_abs y]
  have hqhi : partCSquareNormSq z ≤ 2 * r ^ 2 := by
    dsimp [partCSquareNormSq]
    nlinarith
  have hqlo : r ^ 2 ≤ partCSquareNormSq z := by
    by_cases hxy : |x| ≤ |y|
    · have hre : r = |y| := by
        change max |x| |y| = |y|
        exact max_eq_right hxy
      rw [hre]
      dsimp [partCSquareNormSq]
      nlinarith [sq_nonneg x, sq_abs y]
    · have hre : r = |x| := by
        change max |x| |y| = |x|
        exact max_eq_left (le_of_lt (lt_of_not_ge hxy))
      rw [hre]
      dsimp [partCSquareNormSq]
      nlinarith [sq_nonneg y, sq_abs x]
  exact ⟨hrlo, hrhi, hqlo, hqhi⟩

 

theorem partC_inwardPush_mem_open {d : ℝ} (hd : 0 < d)
    (hdsmall : d ≤ 1 / 1000) {z : ℂ} (hz : z ∈ partCDoublePrimeCross) :
    partCInwardPush d z ∈ partCDoublePrimeAround := by
  let x := partCSquareX z
  let y := partCSquareY z
  let r := partCSquareRadius z
  let w := partCPushWeight d (partCSquareNormSq z)
  obtain ⟨hrlo, hrhi, hqlo, hqhi⟩ := partC_closed_ring_radius z hz
  have hpr := partC_push_radius hd hdsmall hrlo hrhi hqlo hqhi
  have hr0 : 0 ≤ r := by linarith
  have hw : 0 < w := by
    by_contra h
    have hwr := mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt h) hr0
    linarith [hpr.1]
  have hxle : |x| ≤ r := by
    dsimp [r, partCSquareRadius]
    exact le_max_left _ _
  have hyle : |y| ≤ r := by
    dsimp [r, partCSquareRadius]
    exact le_max_right _ _
  have hxout : |w * x| < 5 / 2 := by
    rw [abs_mul, abs_of_pos hw]
    exact (mul_le_mul_of_nonneg_left hxle hw.le).trans_lt hpr.2
  have hyout : |w * y| < 5 / 2 := by
    rw [abs_mul, abs_of_pos hw]
    exact (mul_le_mul_of_nonneg_left hyle hw.le).trans_lt hpr.2
  have hinside : 3 / 2 < |w * x| ∨ 3 / 2 < |w * y| := by
    by_cases hxy : |x| ≤ |y|
    · right
      have hre : r = |y| := by
        change max |x| |y| = |y|
        exact max_eq_right hxy
      rw [abs_mul, abs_of_pos hw, ← hre]
      exact hpr.1
    · left
      have hre : r = |x| := by
        change max |x| |y| = |x|
        exact max_eq_left (le_of_lt (lt_of_not_ge hxy))
      rw [abs_mul, abs_of_pos hw, ← hre]
      exact hpr.1
  have hre : (partCInwardPush d z).re = 1 / 2 + w * x := rfl
  have him : (partCInwardPush d z).im = 1 / 2 + w * y := rfl
  have houter : partCInwardPush d z ∈ interior partCOuterCluster := by
    have hxa := abs_lt.mp hxout
    have hya := abs_lt.mp hyout
    simp only [partCOuterCluster, Complex.interior_reProdIm, interior_Icc,
      Complex.mem_reProdIm, Set.mem_Ioo]
    rw [hre, him]
    exact ⟨⟨by linarith [hxa.1], by linarith [hxa.2]⟩,
      ⟨by linarith [hya.1], by linarith [hya.2]⟩⟩
  have hnot : partCInwardPush d z ∉ partCInnerCluster := by
    intro hzinner
    simp only [partCInnerCluster, Complex.mem_reProdIm, Set.mem_Icc] at hzinner
    rw [hre, him] at hzinner
    rcases hinside with h | h
    · have habs : |w * x| ≤ 3 / 2 := abs_le.mpr ⟨by linarith [hzinner.1.1],
        by linarith [hzinner.1.2]⟩
      linarith
    · have habs : |w * y| ≤ 3 / 2 := abs_le.mpr ⟨by linarith [hzinner.2.1],
        by linarith [hzinner.2.2]⟩
      linarith
  exact ⟨houter, hnot⟩

 
theorem partC_inwardPush_piecewise (d : ℝ) {γ : ℝ → ℂ} {z₀ z₁ : ℂ}
    (hγ : LQGMetric.IsPiecewiseC1Path γ z₀ z₁) :
    LQGMetric.IsPiecewiseC1Path (partCInwardPush d ∘ γ)
      (partCInwardPush d z₀) (partCInwardPush d z₁) := by
  obtain ⟨F, hF⟩ := hγ.exists_pcwC1
  refine LQGMetric.IsPiecewiseC1Path.of_pcwC1 (F := F)
    (by simp [Function.comp, hγ.source]) (by simp [Function.comp, hγ.target])
    ((partC_inwardPush_continuous d).comp_continuousOn hγ.continuousOn) ?_
  intro a b ha hab hb hFb
  exact (partC_inwardPush_contDiff d).contDiffOn.comp (hF a b ha hab hb hFb)
    (fun _ _ => Set.mem_univ _)

 
theorem partC_inwardPush_path_open {d : ℝ} (hd : 0 < d)
    (hdsmall : d ≤ 1 / 1000) {γ : ℝ → ℂ}
    (hγ : Set.MapsTo γ (Set.Icc (0 : ℝ) 1) partCDoublePrimeCross) :
    Set.MapsTo (partCInwardPush d ∘ γ) (Set.Icc (0 : ℝ) 1)
      partCDoublePrimeAround := by
  intro t ht
  exact partC_inwardPush_mem_open hd hdsmall (hγ ht)

 

end SupercriticalLQGUniqueness.B2.DG20Conc
