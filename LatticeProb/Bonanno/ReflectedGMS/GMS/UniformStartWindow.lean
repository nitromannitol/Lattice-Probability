import LatticeProb.Bonanno.ReflectedGMS.GMS.TimedStepCurveLaw
import LatticeProb.Bonanno.ReflectedGMS.GMS.WalkTailCoupling
import LatticeProb.Bonanno.ReflectedGMS.GMS.WindowHitGoodCell

/-!
# The walk curve law from any start of a window

One window of the written proof of the uniform-start step of Gwynne–Miller–Sheffield Theorem 3.10
(arXiv:1807.07515; "Uniform starting points for the GMS invariance principle", section "From area
fraction to all graph starts"): around a start `w` and at a radius `a`, the window bounds (the
mesh, the square sums (1) and the bad area) make the walk from any cell containing `w` hit a good
cell near `w` before the sup-norm distance `a` with probability at most `t`
(`CellConfig.isSRWLaw_hitEvent_le_of_window`); the strong Markov property at that hit and the
prefix bound (`levyProkhorovEDist_walkCurveLaw_le_of_firstHit`) then bound the walk curve law from
any cell containing `w` by the curve laws from the good cells.

## Main results

* `dist_le_two_mul_boxRadius`: the Euclidean distance is at most twice the sup-norm distance.
* `levyProkhorovEDist_walkCurveLaw_le_of_window`: the walk curve law of `ε Ŷ` from any cell
  containing `w` is within `14 ε a + 2t + γ` of `ν` when the curve laws from the good cells near `w`
  are within `γ` of `ν`.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal

namespace ReflectedGMS.GMS

open LatticeProb LatticeProb.UnboundedRayIntervalIntegrand LatticeProb.UnboundedRayCurveSpace
open MatedCRTHarmonic.Markov MatedCRTHarmonic.HarmonicInfinity LatticeProb.CellConfigCappedSquare
open LatticeProb.DyadicOffset

noncomputable section

local instance uniformStartWindowMeasurableSpace :
    MeasurableSpace (UnboundedRayCurveSpace 2) := borel _

/-- The Euclidean distance is at most twice the sup-norm distance. -/
theorem dist_le_two_mul_boxRadius (z x : Plane) : dist z x ≤ 2 * boxRadius z x := by
  have h0 : |z 0 - x 0| ≤ boxRadius z x := by rw [abs_sub_comm]; exact le_max_left _ _
  have h1 : |z 1 - x 1| ≤ boxRadius z x := by rw [abs_sub_comm]; exact le_max_right _ _
  have hb := boxRadius_nonneg z x
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq]
  calc Real.sqrt (|z 0 - x 0| ^ 2 + |z 1 - x 1| ^ 2) ≤ Real.sqrt ((2 * boxRadius z x) ^ 2) := by
        refine Real.sqrt_le_sqrt ?_
        nlinarith [mul_self_le_mul_self (abs_nonneg _) h0, mul_self_le_mul_self (abs_nonneg _) h1]
    _ = 2 * boxRadius z x := Real.sqrt_sq (by linarith)

open scoped Classical in
/-- **The walk curve law from any start of a window** (one window of the written proof of the
uniform-start step of GMS Theorem 3.10, arXiv:1807.07515, "Uniform starting points for the GMS
invariance principle", section "From area fraction to all graph starts": "Thus for large `k` one
can choose `s ∈ [r, 2r]` with a good cell on the perimeter ... This proves uniform hitting of a good
cell while the initial path stays in `Q_a`. At the hitting step the strong Markov property gives a
future path law within `η` of Brownian motion after centering."). Let `ρ` be the sup-norm distance
to `w = v`, and let the window bounds of `CellConfig.isSRWLaw_hitEvent_le_of_window` hold at the
radius `a`. If the walk curve law of `ε Ŷ` from every good cell `K'` with `ρ(p(K')) ≤ a / 2` is within
`γ` of `ν`, then so is the walk curve law from every cell containing `w`, up to `14 ε a + 2t`. -/
theorem levyProkhorovEDist_walkCurveLaw_le_of_window {H : GMSSpace} [Countable H.1.cells]
    (hL : H.1.LineConnected) (hLB : H.1.LeavesBoundedSets)
    (p : H.1.cells → Plane) (hp : ∀ K : H.1.cells, p K ∈ ((K : Cell) : Set Plane))
    {ε : ℝ} (hε : 0 < ε) (v : ℂ) {a : ℝ} (ha : 0 < a) {J : ℕ} (hJ : 0 < J)
    (hmesh : ∀ K : H.1.cells,
      (∃ x ∈ ((K : Cell) : Set Plane), boxRadius (planeCoord v) x ≤ 2 * a) →
        Metric.diam ((K : Cell) : Set Plane) < a / 8 ^ J / 2)
    {C : ℝ} (hC : 0 ≤ C)
    (hsum : ∀ r : ℝ, 2 * (a / 8 ^ J) ≤ r → r ≤ 2 * a →
      diamSqDegreeSum H.1 (cornerSquare (v.re - r) (v.im - r) (2 * r)) ≤
        ENNReal.ofReal (C * r ^ 2))
    (good : H.1.cells → Prop) (hgoodpi : ∀ K : H.1.cells, good K → 0 < H.1.pi K)
    (G : Plane → Prop) (hG : ∀ x, G x → ∃ K : H.1.cells, x ∈ ((K : Cell) : Set Plane) ∧ good K)
    (hbad : volume {w : ℂ | boxRadius (planeCoord v) (planeCoord w) ≤ a / 4 ∧
        ¬ G (planeCoord w)} < ENNReal.ofReal ((a / 8 ^ J) ^ 2))
    {t : ℝ} (ht : 0 < t) (hCt : 64 * C ≤ t * Real.sqrt J)
    (ν : Measure (UnboundedRayCurveSpace 2)) [IsProbabilityMeasure ν] {γ : ℝ≥0∞}
    (hgood : ∀ K : H.1.cells, good K → boxRadius (planeCoord v) (p K) ≤ a / 2 →
      ∀ Q : Measure (ℕ → H.1.cells), H.1.IsSRWLaw K Q →
        levyProkhorovEDist (H.1.walkCurveLaw p ε Q) ν ≤ γ)
    {K : H.1.cells} (hK : planeCoord v ∈ ((K : Cell) : Set Plane))
    {Q : Measure (ℕ → H.1.cells)} (hQ : H.1.IsSRWLaw K Q) :
    levyProkhorovEDist (H.1.walkCurveLaw p ε Q) ν ≤
      ENNReal.ofReal (7 * (2 * (ε * a))) + ENNReal.ofReal t + (ENNReal.ofReal t + γ) := by
  have hW := CellConfig.isSRWLaw_hitEvent_le_of_window H.2 hL v ha p hp hJ hmesh hC hsum good G
    hG hbad ht hCt hK hQ
  -- the rescaled distances
  have hdist : ∀ K' : H.1.cells, dist (ε • p K') (ε • planeCoord v) ≤
      ε * (2 * boxRadius (planeCoord v) (p K')) := fun K' => by
    rw [dist_smul₀, Real.norm_of_nonneg hε.le, dist_comm]
    exact mul_le_mul_of_nonneg_left (dist_le_two_mul_boxRadius _ _) hε.le
  -- the walk visits the cells with `ρ(p) ≥ a`
  have hhit : ∀ᵐ ω ∂Q, hitTime ({K' : H.1.cells | good K' ∧
      boxRadius (planeCoord v) (p K') ≤ a / 2} ∪
        {K' : H.1.cells | a ≤ boxRadius (planeCoord v) (p K')}) ω < ⊤ := by
    filter_upwards [hLB K Q hQ (Metric.closedBall (planeCoord v) (2 * a))
      Metric.isBounded_closedBall] with ω hω
    obtain ⟨n, hn⟩ := hω
    refine hitTime_lt_top_iff.2 ⟨n, Or.inr ?_⟩
    have hnot : p (ω n) ∉ Metric.closedBall (planeCoord v) (2 * a) :=
      Set.disjoint_left.1 hn (hp (ω n))
    rw [Metric.mem_closedBall, not_le, dist_comm] at hnot
    have h2 := dist_le_two_mul_boxRadius (planeCoord v) (p (ω n))
    show a ≤ boxRadius (planeCoord v) (p (ω n))
    linarith
  refine levyProkhorovEDist_walkCurveLaw_le_of_firstHit H.1 H.2 p ε
    (fun K₀ Q₀ hQ₀ => CellConfig.ae_unbounded_scaledStepPath hLB hp hε.ne' hQ₀) ν
    (A₀ := {K' : H.1.cells | good K' ∧ boxRadius (planeCoord v) (p K') ≤ a / 2})
    (ε • planeCoord v) (by positivity) (fun K' hK' => ?_) (fun K' hK' => ?_)
    (fun K' hK' Q' hQ' => hgood K' hK'.1 hK'.2 Q' hQ') hQ hhit (β := t.toNNReal) ?_
  · -- the cells off the hit set are within `2 ε a`
    have hlt : boxRadius (planeCoord v) (p K') < a := by
      by_contra hcon
      exact hK' (Or.inr (not_lt.1 hcon))
    refine (hdist K').trans ?_
    nlinarith
  · -- the good cells near `w`
    refine ⟨(hdist K').trans ?_, hgoodpi K' hK'.1⟩
    have h2 := hK'.2
    nlinarith
  · -- the walk first hits the cells with `ρ(p) ≥ a` with probability at most `t`
    refine le_trans (measure_mono_ae ?_) hW
    filter_upwards [hhit] with ω hω hns
    have hmem := stopState_hitTime_mem hω.ne
    refine ⟨hω.ne, ?_⟩
    rcases hmem with h0 | h1
    · exact absurd h0 hns
    · exact h1

end

end ReflectedGMS.GMS
