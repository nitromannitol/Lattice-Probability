import LatticeProb.Walk.ReflectedGMS.GMS.GoodCellCurveLaw
import LatticeProb.Walk.ReflectedGMS.GMS.UniformStartWindow
import LatticeProb.Walk.ReflectedGMS.GMS.WindowBadArea
import LatticeProb.Walk.ReflectedGMS.GMS.WindowDiamSqDegreeSum
import LatticeProb.Walk.ReflectedGMS.GMS.Theorem116
import LatticeProb.Walk.ReflectedGMS.GMS.Theorem310Statement
import LatticeProb.Walk.ReflectedGMS.GMS.WalkLeavesBoundedSets
import LatticeProb.Prob.CellConfigurations.GMSRealMeshDiameter
import LatticeProb.Prob.CellConfigurations.CellConfigWalkMeasurable

/-!
# Gwynne–Miller–Sheffield, Theorem 3.10

This module proves `Theorem3_10` (Gwynne–Miller–Sheffield, arXiv:1807.07515, Theorem 3.10): under
the hypotheses of Theorem 1.16, almost surely, the law of the rescaled walk `ε Ŷ` modulo time
parametrization from every cell containing `ε⁻¹ z` is uniformly close, over `z` in a compact set
and for all small `ε`, to the law modulo time parametrization of Brownian motion with the
covariance of Theorem 1.16 started from `z`.

The proof follows the written proof of the uniform-start step ("Uniform starting points for the GMS
invariance principle", section "From area fraction to all graph starts"). Let `S_k` be the squares
of an independent uniform dyadic system containing the origin, of side `L_k`, and pick `k` with
`L_k ≤ ε⁻¹ < 2 L_k`. Around the start `ε⁻¹ z`, at the radius `a = a_r / ε`, the window bounds hold
for all large `k`: the mesh (`ae_scaled_cell_diam_lt`), the diameter-squared degree sums (the bound
(1), `exists_ae_ae_eventually_window_diamSqDegreeSum_le`) and the area of the bad starts
(`ae_ae_eventually_window_badStartArea_le`). The walk then hits a good cell near the start before a
macroscopic displacement (`levyProkhorovEDist_walkCurveLaw_le_of_window`); from a good cell the
walk curve law is close to the Brownian curve law from the rescaled cell
(`exists_levyProkhorovEDist_walkCurveLaw_le_of_centered`), and the Brownian curve laws depend
uniformly continuously on the start (`exists_pos_levyProkhorovEDist_brownianCurveLaw_le`).

## Main results

* `exists_int_ge_rpow_le_inv_lt`: the dyadic scale `L_k ≤ ε⁻¹ < 2 L_k` of `ε`.
* `exists_pos_forall_levyProkhorovEDist_walkCurveLaw_lt`: the deterministic step for one
  configuration carrying the window bounds.
* `theorem3_10`: GMS Theorem 3.10.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal

namespace ReflectedGMS.GMS

open LatticeProb LatticeProb.UnboundedRayIntervalIntegrand LatticeProb.UnboundedRayCurveSpace
open MatedCRTHarmonic.Markov MatedCRTHarmonic.HarmonicInfinity LatticeProb.CellConfigCappedSquare
open LatticeProb.DyadicOffset StatementIngredients
open LatticeProb.CellConfigLabelTransition (cellLabel)

noncomputable section

local instance theorem310CurveMeasurableSpace :
    MeasurableSpace (UnboundedRayCurveSpace 2) := borel _

local instance theorem310CurveBorelSpace : BorelSpace (UnboundedRayCurveSpace 2) := ⟨rfl⟩

attribute [local instance] LatticeProb.dUnifMetricSpace

private theorem theorem310_planeCoord_zero (w : ℂ) : planeCoord w 0 = w.re := by
  show (Complex.orthonormalBasisOneI.repr w).ofLp 0 = w.re
  rw [Complex.orthonormalBasisOneI_repr_apply]
  rfl

private theorem theorem310_planeCoord_one (w : ℂ) : planeCoord w 1 = w.im := by
  show (Complex.orthonormalBasisOneI.repr w).ofLp 1 = w.im
  rw [Complex.orthonormalBasisOneI_repr_apply]
  rfl

/-- The sup-norm distance between `planeCoord v` and `planeCoord w` bounds the distances of the
real and of the imaginary parts. -/
theorem abs_re_sub_le_boxRadius (v w : ℂ) :
    |w.re - v.re| ≤ boxRadius (planeCoord v) (planeCoord w) ∧
      |w.im - v.im| ≤ boxRadius (planeCoord v) (planeCoord w) := by
  rw [boxRadius, theorem310_planeCoord_zero, theorem310_planeCoord_zero,
    theorem310_planeCoord_one, theorem310_planeCoord_one]
  exact ⟨le_max_left _ _, le_max_right _ _⟩

/-- **The dyadic scale of `ε`**: if `2 ^ (s + k₀) < ε⁻¹`, there is `k ≥ k₀` with
`2 ^ (s + k) ≤ ε⁻¹ < 2 · 2 ^ (s + k)`. -/
theorem exists_int_ge_rpow_le_inv_lt (s : ℝ) {ε : ℝ} (hε : 0 < ε) {k₀ : ℤ}
    (h : (2 : ℝ) ^ (s + (k₀ : ℝ)) < ε⁻¹) :
    ∃ k : ℤ, k₀ ≤ k ∧ (2 : ℝ) ^ (s + (k : ℝ)) ≤ ε⁻¹ ∧
      ε⁻¹ < 2 * (2 : ℝ) ^ (s + (k : ℝ)) := by
  have hε' : 0 < ε⁻¹ := inv_pos.2 hε
  have hlog : (2 : ℝ) ^ Real.logb 2 ε⁻¹ = ε⁻¹ := Real.rpow_logb (by norm_num) (by norm_num) hε'
  refine ⟨⌊Real.logb 2 ε⁻¹ - s⌋, ?_, ?_, ?_⟩
  · rw [Int.le_floor]
    by_contra hcon
    rw [not_le] at hcon
    have h1 : (2 : ℝ) ^ Real.logb 2 ε⁻¹ < (2 : ℝ) ^ (s + (k₀ : ℝ)) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
    rw [hlog] at h1
    linarith
  · have h1 : ((⌊Real.logb 2 ε⁻¹ - s⌋ : ℤ) : ℝ) ≤ Real.logb 2 ε⁻¹ - s := Int.floor_le _
    calc (2 : ℝ) ^ (s + ((⌊Real.logb 2 ε⁻¹ - s⌋ : ℤ) : ℝ)) ≤ (2 : ℝ) ^ Real.logb 2 ε⁻¹ :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = ε⁻¹ := hlog
  · have h1 : Real.logb 2 ε⁻¹ - s < ((⌊Real.logb 2 ε⁻¹ - s⌋ : ℤ) : ℝ) + 1 :=
      Int.lt_floor_add_one _
    calc ε⁻¹ = (2 : ℝ) ^ Real.logb 2 ε⁻¹ := hlog.symm
      _ < (2 : ℝ) ^ (s + ((⌊Real.logb 2 ε⁻¹ - s⌋ : ℤ) : ℝ) + 1) :=
          Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
      _ = 2 * (2 : ℝ) ^ (s + ((⌊Real.logb 2 ε⁻¹ - s⌋ : ℤ) : ℝ)) := by
          rw [Real.rpow_add (by norm_num), Real.rpow_one, mul_comm]

open scoped Classical in
/-- **The deterministic step of GMS Theorem 3.10** (written proof of the uniform-start step of GMS
Theorem 3.10, arXiv:1807.07515, "Uniform starting points for the GMS invariance principle", section
"From area fraction to all graph starts"). Let `H` be a configuration with positive holding times,
recurrent, connected along lines, whose walk leaves bounded sets and whose cells all have a
neighbour, with mesh tending to `0` under rescaling, and let `L_k = 2 ^ (s + k)`. Assume the window
bounds of the written proof for all large `k`: the diameter-squared degree sums (1) with the
constant `1024 C₀`, and for every tolerance `1 / (j + 1)` the bad-start area bound. Then for every
choice of points `p K ∈ K`, every compact `A` and every `δ > 0`, for all small `ε > 0`, for every
`z ∈ A`, every cell `K` containing `ε⁻¹ z` and every law `Q` of the walk from `K`, the walk curve
law of `ε Ŷ` is within `δ` of the Brownian curve law from `z`. -/
theorem exists_pos_forall_levyProkhorovEDist_walkCurveLaw_lt {H : GMSSpace}
    [Countable H.1.cells] (hpos : ∀ K : H.1.cells, 0 < H.1.holding K) (hrec : H.1.Recurrent)
    (hL : H.1.LineConnected) (hLB : H.1.LeavesBoundedSets)
    (hne : ∀ K : H.1.cells, ∃ K' : H.1.cells, H.1.Adj K K')
    (target : AnisotropicBrownianTarget)
    (hmeshH : ∀ R : ℝ, ∀ η > 0, ∃ ε₀ > 0, ∀ ε, 0 < ε → ε < ε₀ →
      ∀ z ∈ Metric.closedBall (0 : Plane) R, ∀ (K : Cell), K ∈ H.1.cells →
        ε⁻¹ • z ∈ (K : Set Plane) → ε * Metric.diam (K : Set Plane) < η)
    (s : ℝ) {C₀ : ℝ} (hC₀ : 0 < C₀)
    (hsumH : ∀ n : ℕ, ∀ᶠ k : ℤ in atTop,
      ∀ w : ℂ, |w.re| ≤ n * (2 : ℝ) ^ (s + (k : ℝ)) →
        |w.im| ≤ n * (2 : ℝ) ^ (s + (k : ℝ)) →
      ∀ r : ℝ, (2 : ℝ) ^ (s + (k : ℝ)) / (n + 1) ≤ r → r ≤ n * (2 : ℝ) ^ (s + (k : ℝ)) →
        (∀ K : H.1.cells,
          (complexCells H.1 K ∩ cornerSquare (w.re - r) (w.im - r) (2 * r)).Nonempty →
            Metric.diam (K.1 : Set Plane) ≤ r) →
        diamSqDegreeSum H.1 (cornerSquare (w.re - r) (w.im - r) (2 * r)) ≤
          ENNReal.ofReal (1024 * C₀ * r ^ 2))
    (hbadH : ∀ j n : ℕ, ∀ θ : ℝ, 0 < θ → ∀ᶠ k : ℤ in atTop,
      volume {z : ℂ | |z.re| ≤ n * (2 : ℝ) ^ (s + (k : ℝ)) ∧
          |z.im| ≤ n * (2 : ℝ) ^ (s + (k : ℝ)) ∧
          ¬ GoodPathStartAt target (1 / ((j : ℝ) + 1)) ((2 : ℝ) ^ (s + (k : ℝ))) H
            (planeCoord z)} ≤
        ENNReal.ofReal (θ * ((2 : ℝ) ^ (s + (k : ℝ))) ^ 2))
    (p : H.1.cells → Plane) (hp : ∀ K : H.1.cells, p K ∈ ((K : Cell) : Set Plane))
    {A : Set Plane} (hA : IsCompact A) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∀ z ∈ A, ∀ K : H.1.cells, ε⁻¹ • z ∈ ((K : Cell) : Set Plane) →
        ∀ Q : Measure (ℕ → H.1.cells), H.1.IsSRWLaw K Q →
          levyProkhorovEDist (H.1.walkCurveLaw p ε Q) (brownianCurveLaw target z) <
            ENNReal.ofReal δ := by
  obtain ⟨RA, hRA⟩ := hA.isBounded.exists_norm_le
  have hBCp : ∀ c : Plane, IsProbabilityMeasure (brownianCurveLaw target c) := fun c => by
    unfold brownianCurveLaw
    infer_instance
  -- the tolerance `θ = δ / 16`
  set θ : ℝ≥0 := (δ / 16).toNNReal
  have hθ : 0 < θ := Real.toNNReal_pos.2 (by positivity)
  have hθe : (θ : ℝ≥0∞) = ENNReal.ofReal (δ / 16) := rfl
  have h2θ : 2 * (θ : ℝ≥0∞) = ENNReal.ofReal (δ / 8) := by
    rw [hθe, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    ring
  -- the good-cell bound and the continuity of the Brownian curve laws on `C = A¹`
  set Cc : Set Plane := Metric.cthickening 1 A
  have hCc : IsCompact Cc := hA.cthickening
  have hACc : A ⊆ Cc := Metric.self_subset_cthickening A
  obtain ⟨η, hη, R, m, hm, hGC⟩ :=
    exists_levyProkhorovEDist_walkCurveLaw_le_of_centered hpos hrec hLB hne target hCc hθ
  obtain ⟨ρ, hρ, hBC⟩ := exists_pos_levyProkhorovEDist_brownianCurveLaw_le target hCc hθ
  -- the good-start tolerance `1 / (j + 1) ≤ η`
  obtain ⟨j, hj⟩ : ∃ j : ℕ, 1 / ((j : ℝ) + 1) ≤ η := by
    refine ⟨⌈1 / η⌉₊, ?_⟩
    have h1 : 1 / η ≤ (⌈1 / η⌉₊ : ℝ) := Nat.le_ceil _
    rw [div_le_iff₀ hη] at h1
    rw [div_le_iff₀ (by positivity)]
    linarith only [h1, hη]
  -- the depth `J` of the window
  obtain ⟨J, hJ, hCt⟩ : ∃ J : ℕ, 0 < J ∧ 64 * (1024 * C₀) ≤ δ / 8 * Real.sqrt J := by
    have hX : 0 ≤ 64 * (1024 * C₀) / (δ / 8) := by positivity
    set N : ℕ := ⌈(64 * (1024 * C₀) / (δ / 8)) ^ 2⌉₊ + 1 with hNdef
    refine ⟨N, Nat.succ_pos _, ?_⟩
    have h1 : 64 * (1024 * C₀) / (δ / 8) ≤ Real.sqrt (N : ℝ) := by
      calc 64 * (1024 * C₀) / (δ / 8) = Real.sqrt ((64 * (1024 * C₀) / (δ / 8)) ^ 2) :=
            (Real.sqrt_sq hX).symm
        _ ≤ Real.sqrt (N : ℝ) := by
            refine Real.sqrt_le_sqrt ?_
            rw [hNdef]
            push_cast
            linarith [Nat.le_ceil ((64 * (1024 * C₀) / (δ / 8)) ^ 2)]
    calc 64 * (1024 * C₀) = 64 * (1024 * C₀) / (δ / 8) * (δ / 8) :=
          (div_mul_cancel₀ _ (by positivity)).symm
      _ ≤ Real.sqrt (N : ℝ) * (δ / 8) := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = δ / 8 * Real.sqrt (N : ℝ) := mul_comm _ _
  -- the rescaled window radius `a_r` and the rescaled inner scale `b = a_r 8^{-J}`
  obtain ⟨ar, har, harρ, har1, harδ⟩ :
      ∃ ar : ℝ, 0 < ar ∧ ar ≤ ρ / 4 ∧ ar ≤ 1 / 2 ∧ ar ≤ δ / 56 :=
    ⟨min (min (ρ / 4) (1 / 2)) (δ / 56), by positivity,
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      min_le_right _ _⟩
  have hb : 0 < ar / 8 ^ J := by positivity
  have hbar : ar / 8 ^ J ≤ ar := div_le_self har.le (one_le_pow₀ (by norm_num))
  set b : ℝ := ar / 8 ^ J with hbdef
  -- the mesh near `A`
  obtain ⟨ε₁, hε₁, hmesh₁⟩ :=
    hmeshH (|RA| + |R| + 4) (min m (b / 2)) (lt_min hm (half_pos hb))
  -- the box size `n`
  obtain ⟨n, hn1, hn2, hn3⟩ : ∃ n : ℕ, 2 * (|RA| + 1) ≤ n ∧ 1 / (2 * b) ≤ (n : ℝ) + 1 ∧
      (2 : ℝ) ≤ n := by
    have h0 : (0 : ℝ) ≤ 1 / (2 * b) := by positivity
    refine ⟨⌈2 * (|RA| + 1) + 1 / (2 * b)⌉₊ + 2, ?_, ?_, ?_⟩ <;> push_cast <;>
      linarith [Nat.le_ceil (2 * (|RA| + 1) + 1 / (2 * b)), abs_nonneg RA]
  -- the window bounds hold from the generation `k₀` on
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 ((hsumH n).and (hbadH j n (b ^ 2 / 2) (by positivity)))
  refine ⟨min ε₁ ((2 : ℝ) ^ (s + (k₀ : ℝ)))⁻¹, lt_min hε₁ (by positivity),
    fun ε hε hεlt z hz K hK Q hQ => ?_⟩
  have hεε₁ : ε < ε₁ := hεlt.trans_le (min_le_left _ _)
  have hk₀ε : (2 : ℝ) ^ (s + (k₀ : ℝ)) < ε⁻¹ :=
    (lt_inv_comm₀ hε (by positivity)).1 (hεlt.trans_le (min_le_right _ _))
  obtain ⟨k, hkk₀, hLle, hLlt⟩ := exists_int_ge_rpow_le_inv_lt s hε hk₀ε
  obtain ⟨hsumk, hbadk⟩ := hk₀ k hkk₀
  have hL0 : 0 < (2 : ℝ) ^ (s + (k : ℝ)) := by positivity
  set L : ℝ := (2 : ℝ) ^ (s + (k : ℝ))
  lift ε to ℝ≥0 using hε.le
  have hε0 : (ε : ℝ) ≠ 0 := hε.ne'
  have hεinv : 0 < (ε : ℝ)⁻¹ := inv_pos.2 hε
  have hεa : (ε : ℝ) * (ar / ε) = ar := by field_simp
  -- the start `v` in complex coordinates
  obtain ⟨v, hpv⟩ : ∃ v : ℂ, planeCoord v = (ε : ℝ)⁻¹ • z :=
    ⟨planeCoord.symm _, LinearIsometryEquiv.apply_symm_apply _ _⟩
  have hzv : (ε : ℝ) • planeCoord v = z := by rw [hpv, smul_inv_smul₀ hε0]
  have hKv : planeCoord v ∈ ((K : Cell) : Set Plane) := by rw [hpv]; exact hK
  have hzRA : ‖z‖ ≤ |RA| := (hRA z hz).trans (le_abs_self _)
  have hvn : ‖v‖ ≤ (ε : ℝ)⁻¹ * |RA| := by
    rw [← LinearIsometryEquiv.norm_map planeCoord v, hpv, norm_smul,
      Real.norm_of_nonneg hεinv.le]
    exact mul_le_mul_of_nonneg_left hzRA hεinv.le
  have hnL : (ε : ℝ)⁻¹ * (|RA| + 1) ≤ n * L := by
    calc (ε : ℝ)⁻¹ * (|RA| + 1) ≤ 2 * L * (|RA| + 1) :=
          mul_le_mul_of_nonneg_right hLlt.le (by positivity)
      _ = L * (2 * (|RA| + 1)) := by ring
      _ ≤ L * n := mul_le_mul_of_nonneg_left hn1 hL0.le
      _ = n * L := mul_comm _ _
  have hvre : |v.re| ≤ n * L := by linarith [Complex.abs_re_le_norm v]
  have hvim : |v.im| ≤ n * L := by linarith [Complex.abs_im_le_norm v]
  -- distances and diameters after rescaling
  have hdistv : ∀ x : Plane, dist ((ε : ℝ) • x) z = (ε : ℝ) * dist x (planeCoord v) :=
    fun x => by rw [← hzv, dist_smul₀, Real.norm_of_nonneg hε.le]
  have hnorm : ∀ x : Plane, dist ((ε : ℝ) • x) 0 ≤ dist ((ε : ℝ) • x) z + |RA| := fun x => by
    calc dist ((ε : ℝ) • x) 0 ≤ dist ((ε : ℝ) • x) z + dist z 0 := dist_triangle _ _ _
      _ ≤ _ := by rw [dist_zero_right]; linarith
  have hcell : ∀ K' : H.1.cells, ∀ x ∈ ((K' : Cell) : Set Plane),
      dist ((ε : ℝ) • x) 0 ≤ |RA| + |R| + 4 →
        (ε : ℝ) * Metric.diam ((K' : Cell) : Set Plane) < min m (b / 2) := fun K' x hx hle =>
    hmesh₁ ε hε hεε₁ ((ε : ℝ) • x) (Metric.mem_closedBall.2 hle) K'.1 K'.2
      (by rw [inv_smul_smul₀ hε0]; exact hx)
  have hscale : ∀ K' : H.1.cells, ∀ y ∈ ((K' : Cell) : Set Plane),
      ∀ y' ∈ ((K' : Cell) : Set Plane),
        dist ((ε : ℝ) • y) ((ε : ℝ) • y') ≤ (ε : ℝ) * Metric.diam ((K' : Cell) : Set Plane) :=
    fun K' y hy y' hy' => by
      rw [dist_smul₀, Real.norm_of_nonneg hε.le]
      exact mul_le_mul_of_nonneg_left
        (Metric.dist_le_diam_of_mem (K' : Cell).isCompact.isBounded hy hy') hε.le
  -- the mesh bound of the window
  have hmeshW : ∀ K' : H.1.cells,
      (∃ x ∈ ((K' : Cell) : Set Plane), boxRadius (planeCoord v) x ≤ 2 * (ar / ε)) →
        Metric.diam ((K' : Cell) : Set Plane) < ar / ε / 8 ^ J / 2 := by
    rintro K' ⟨x, hx, hxr⟩
    have hd : dist ((ε : ℝ) • x) z ≤ 4 * ar := by
      rw [hdistv, dist_comm]
      have h2 := dist_le_two_mul_boxRadius (planeCoord v) x
      calc (ε : ℝ) * dist (planeCoord v) x ≤ (ε : ℝ) * (2 * (2 * (ar / ε))) :=
            mul_le_mul_of_nonneg_left (h2.trans (by linarith)) hε.le
        _ = 4 * ((ε : ℝ) * (ar / ε)) := by ring
        _ = 4 * ar := by rw [hεa]
    have hc := hcell K' x hx (by linarith [hnorm x, abs_nonneg R])
    have he : ar / ε / 8 ^ J / 2 = b / 2 / ε := by rw [hbdef]; ring
    rw [he, lt_div_iff₀ hε]
    linarith [min_le_right m (b / 2)]
  -- the bound (1) of the window
  have hsumW : ∀ r : ℝ, 2 * (ar / ε / 8 ^ J) ≤ r → r ≤ 2 * (ar / ε) →
      diamSqDegreeSum H.1 (cornerSquare (v.re - r) (v.im - r) (2 * r)) ≤
        ENNReal.ofReal (1024 * C₀ * r ^ 2) := by
    intro r hr1 hr2
    have he : ar / ε / 8 ^ J = b * (ε : ℝ)⁻¹ := by rw [hbdef]; ring
    have hεa' : ar / ε = ar * (ε : ℝ)⁻¹ := div_eq_mul_inv _ _
    refine hsumk v hvre hvim r ?_ ?_ ?_
    · have h2b : 1 ≤ ((n : ℝ) + 1) * (2 * b) := (div_le_iff₀ (by positivity)).1 hn2
      rw [div_le_iff₀ (by positivity)]
      rw [he] at hr1
      linarith only [mul_le_mul_of_nonneg_left h2b hεinv.le,
        mul_le_mul_of_nonneg_right hr1 (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1), hLle]
    · rw [hεa'] at hr2
      linarith only [mul_le_mul_of_nonneg_right har1 hεinv.le,
        mul_le_mul_of_nonneg_right hn3 hL0.le, hr2, hLlt]
    · intro K' hK'
      obtain ⟨x, hx, hxr⟩ := (CellConfig.complexCells_inter_cornerSquare_nonempty_iff K' v r).1 hK'
      have h1 := hmeshW K' ⟨x, hx, hxr.trans hr2⟩
      have hpos' : 0 < ar / ε / 8 ^ J := by positivity
      exact h1.le.trans (by linarith)
  -- the bad area of the window
  set G : Plane → Prop := fun x => GoodPathStartAt target (1 / ((j : ℝ) + 1)) L H x
  have hbadW : volume {w : ℂ | boxRadius (planeCoord v) (planeCoord w) ≤ ar / ε / 4 ∧
      ¬ G (planeCoord w)} < ENNReal.ofReal ((ar / ε / 8 ^ J) ^ 2) := by
    have h4 : ar / ε / 4 ≤ (ε : ℝ)⁻¹ := by
      have e : ar / ε / 4 = ar * (ε : ℝ)⁻¹ / 4 := by ring
      rw [e]
      linarith only [mul_le_mul_of_nonneg_right har1 hεinv.le, hεinv]
    have hsub : {w : ℂ | boxRadius (planeCoord v) (planeCoord w) ≤ ar / ε / 4 ∧
        ¬ G (planeCoord w)} ⊆ {z : ℂ | |z.re| ≤ n * L ∧ |z.im| ≤ n * L ∧
          ¬ GoodPathStartAt target (1 / ((j : ℝ) + 1)) L H (planeCoord z)} := by
      rintro w ⟨hw, hwG⟩
      obtain ⟨h1, h2⟩ := abs_re_sub_le_boxRadius v w
      refine ⟨?_, ?_, hwG⟩
      · linarith [abs_sub_abs_le_abs_sub w.re v.re, Complex.abs_re_le_norm v]
      · linarith [abs_sub_abs_le_abs_sub w.im v.im, Complex.abs_im_le_norm v]
    refine (measure_mono hsub).trans_lt (hbadk.trans_lt ?_)
    rw [ENNReal.ofReal_lt_ofReal_iff (by positivity)]
    have he : ar / ε / 8 ^ J = b * (ε : ℝ)⁻¹ := by rw [hbdef]; ring
    rw [he, mul_pow]
    have hL2 : L ^ 2 ≤ ((ε : ℝ)⁻¹) ^ 2 := pow_le_pow_left₀ hL0.le hLle 2
    have hp2 : 0 < b ^ 2 * ((ε : ℝ)⁻¹) ^ 2 := by positivity
    calc b ^ 2 / 2 * L ^ 2 ≤ b ^ 2 / 2 * ((ε : ℝ)⁻¹) ^ 2 :=
          mul_le_mul_of_nonneg_left hL2 (by positivity)
      _ < b ^ 2 * ((ε : ℝ)⁻¹) ^ 2 := by linarith only [hp2]
  -- the scale of the good cells
  have hLε1 : L * ε ≤ 1 := by
    have h1 := mul_le_mul_of_nonneg_right hLle hε.le
    rwa [inv_mul_cancel₀ hε0] at h1
  have hLε2 : 1 < 2 * (L * ε) := by
    have h1 := mul_lt_mul_of_pos_right hLlt hε
    rw [inv_mul_cancel₀ hε0] at h1
    linarith
  have hratio : L⁻¹ / (ε : ℝ) = 1 / (L * ε) := by rw [one_div, mul_inv, div_eq_mul_inv]
  have hr1 : 2⁻¹ ≤ L⁻¹ / (ε : ℝ) := by
    rw [hratio, le_div_iff₀ (by positivity)]
    linarith
  have hr2 : L⁻¹ / (ε : ℝ) ≤ 2 := by
    rw [hratio, div_le_iff₀ (by positivity)]
    linarith
  -- the walk curve laws from the good cells near the start
  have hgoodW : ∀ K' : H.1.cells,
      (∃ Q₀ : Measure (ℕ → H.1.cells), H.1.IsSRWLaw K' Q₀ ∧
        levyProkhorovEDist (Q₀.map fun ω => centeredLabelPath (L⁻¹).toNNReal H
            (fun i => cellLabel H (ω i)))
          (target.pathLaw : Measure (BouRabeeGwynne.BrownianPath 2)) <
            ENNReal.ofReal (1 / ((j : ℝ) + 1))) →
      boxRadius (planeCoord v) (p K') ≤ ar / ε / 2 →
      ∀ Q' : Measure (ℕ → H.1.cells), H.1.IsSRWLaw K' Q' →
        levyProkhorovEDist (H.1.walkCurveLaw p ε Q') (brownianCurveLaw target z) ≤
          2 * (θ : ℝ≥0∞) + 2 * θ := by
    rintro K' ⟨Q₀, hQ₀, hlt⟩ hK'r Q' hQ'
    rw [← hQ₀.unique hQ']
    set c : Plane := (ε : ℝ) • InvarianceAssembly.lexMin (K' : Cell)
    have hpz : dist ((ε : ℝ) • p K') z ≤ ar := by
      rw [hdistv, dist_comm]
      calc (ε : ℝ) * dist (planeCoord v) (p K') ≤ (ε : ℝ) * (2 * (ar / ε / 2)) :=
            mul_le_mul_of_nonneg_left
              ((dist_le_two_mul_boxRadius _ _).trans (by linarith)) hε.le
        _ = (ε : ℝ) * (ar / ε) := by ring
        _ = ar := hεa
    have hpd := hcell K' (p K') (hp K') (by linarith [hnorm (p K'), abs_nonneg R])
    have hcp : dist c ((ε : ℝ) • p K') ≤ (ε : ℝ) * Metric.diam ((K' : Cell) : Set Plane) :=
      hscale K' _ (InvarianceAssembly.lexMin_mem (K' : Cell)) _ (hp K')
    have hcz : dist c z ≤ b / 2 + ar := by
      have h1 := dist_triangle c ((ε : ℝ) • p K') z
      linarith [min_le_right m (b / 2)]
    have hcz' : dist c z < ρ := by linarith
    have hcC : c ∈ Cc := Metric.mem_cthickening_of_dist_le c z 1 A hz (by linarith)
    have hmeshGC : ∀ K'' : H.1.cells, ∀ x ∈ ((K'' : Cell) : Set Plane),
        dist ((ε : ℝ) • x) c ≤ R + 1 →
        ∀ y ∈ ((K'' : Cell) : Set Plane), ∀ y' ∈ ((K'' : Cell) : Set Plane),
          dist ((ε : ℝ) • y) ((ε : ℝ) • y') ≤ m := by
      intro K'' x hx hxc y hy y' hy'
      have h0 : dist ((ε : ℝ) • x) z ≤ R + 1 + (b / 2 + ar) := by
        linarith [dist_triangle ((ε : ℝ) • x) c z]
      have hc := hcell K'' x hx (by linarith [hnorm x, le_abs_self R])
      exact (hscale K'' y hy y' hy').trans (by linarith [min_le_left m (b / 2)])
    have hGCK := hGC p hp ε L (NNReal.coe_pos.1 hε) hL0 hr1 hr2 K' hcC hmeshGC Q₀ hQ₀
      (hlt.trans_le (ENNReal.ofReal_le_ofReal hj))
    have hBCK := hBC z (hACc hz) c hcz'
    have := hBCp c
    exact (levyProkhorovEDist_triangle _ (brownianCurveLaw target c) _).trans
      (add_le_add hGCK hBCK)
  -- the window step
  have := hBCp z
  have hW := levyProkhorovEDist_walkCurveLaw_le_of_window hL hLB p hp hε v
    (a := ar / ε) (by positivity) hJ hmeshW (C := 1024 * C₀) (by positivity) hsumW
    (fun K' => ∃ Q₀ : Measure (ℕ → H.1.cells), H.1.IsSRWLaw K' Q₀ ∧
      levyProkhorovEDist (Q₀.map fun ω => centeredLabelPath (L⁻¹).toNNReal H
          (fun i => cellLabel H (ω i)))
        (target.pathLaw : Measure (BouRabeeGwynne.BrownianPath 2)) <
          ENNReal.ofReal (1 / ((j : ℝ) + 1)))
    (fun K' hK' => by
      obtain ⟨Q₀, hQ₀, -⟩ := hK'
      exact LatticeProb.CellConfigSRW.pi_pos_of_isSRWLaw H.1 H.2 hQ₀)
    G (fun x hx => by
      obtain ⟨K', hxK', Q₀, hQ₀, hlt⟩ := hx
      exact ⟨K', hxK', Q₀, hQ₀, hlt⟩)
    hbadW (t := δ / 8) (by positivity) hCt (brownianCurveLaw target z) hgoodW hKv hQ
  refine hW.trans_lt ?_
  rw [h2θ, ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_lt_ofReal_iff hδ, hεa]
  linarith

/-- **Gwynne–Miller–Sheffield, Theorem 3.10** (arXiv:1807.07515; the uniform-start step follows
the written proof "Uniform starting points for the GMS invariance principle"). Under the hypotheses
of Theorem 1.16, with the Brownian covariance of Theorem 1.16, almost surely: for every choice of
points `p K ∈ K`, every compact set `A` and every `δ > 0`, for all small `ε > 0`, for every `z ∈ A`,
every cell `K` containing `ε⁻¹ z` and every law `Q` of the simple random walk from `K`, the
Lévy–Prokhorov distance between the law of `ε Ŷ` modulo time parametrization and the law of
Brownian motion with covariance `Σ` from `z` modulo time parametrization is less than `δ`. -/
theorem theorem3_10 : Theorem3_10 := by
  intro μ _ hMT herg hFE hCL
  obtain ⟨target, hconv, hrec, -⟩ := theorem1_16 μ hMT herg hFE hCL
  refine ⟨target, hconv, ?_⟩
  obtain ⟨C₀, hC₀, hsum⟩ := exists_ae_ae_eventually_window_diamSqDegreeSum_le hMT herg hFE
  have hbad := ae_all_iff.2 fun j : ℕ =>
    ae_ae_eventually_window_badStartArea_le hMT hCL hconv hrec
      (η := 1 / ((j : ℝ) + 1)) (by positivity)
  have hU : IsProbabilityMeasure (unifIco 1) := isProbabilityMeasure_unifIco one_pos
  filter_upwards [hsum, hbad, hrec, hCL, ae_leavesBoundedSets hCL,
    LatticeProb.CellConfigWalk.ae_forall_exists_adj hCL,
    LatticeProb.GMSRealMeshDiameter.ae_scaled_cell_diam_lt hCL hMT hFE]
    with H hHs hHb hHr hHL hHLB hHa hHm
  have : Countable H.1.cells :=
    LatticeProb.CellConfigWalk.countable_cells_of_locallyFinite H.2.locallyFinite
  have hpos := LatticeProb.CellConfigWalk.holding_pos_of_forall_exists_adj H.2 hHa
  obtain ⟨q, hq1, hq2⟩ := (hHs.and (ae_all_iff.2 hHb)).exists
  intro p hp A hA δ hδ
  exact exists_pos_forall_levyProkhorovEDist_walkCurveLaw_lt hpos hHr hHL hHLB hHa target hHm
    q.1 hC₀ hq1 (fun j => hq2 j) p hp hA hδ

end

end ReflectedGMS.GMS
