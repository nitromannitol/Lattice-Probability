import LatticeProb.Analysis.Elliptic.DirichletHolderLimit
import LatticeProb.Analysis.Elliptic.EuclideanBallDomain
import LatticeProb.Analysis.Elliptic.GraphShearHolder
import LatticeProb.Analysis.Elliptic.HolderCutoffV2
import LatticeProb.Analysis.Elliptic.LinearEllipticBoundaryStability
import LatticeProb.Analysis.Elliptic.SmoothBoundaryApproximation

/-!
# Passage from smooth boundary data to a classical solution on a ball

A local homogeneous estimate makes differences of localized smooth
approximants Cauchy in the full Hölder norm. Control of the boundary
values identifies their limit with the given classical solution.
-/

namespace LatticeProb.Analysis.Schauder

open Set Filter Metric LatticeProb.Elliptic LatticeProb.Elliptic.HolderExtension
open LatticeProb.Elliptic.HolderExtension.PatchAssembly LatticeProb.Euclidean.Lattice
open scoped ENNReal Topology ContDiff

set_option maxHeartbeats 400000

variable {d : ℕ} {ι : Type*} [Fintype ι]
private abbrev E (d : ℕ) := Fin d → ℝ
private abbrev Ball (d : ℕ) := {x : E d | radius x < 1}

private theorem c2HolderNorm_sub_lt_top {σ : ℝ} {u v : E d → ℝ}
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v)
    (hun : c2HolderNorm σ univ u < ⊤) (hvn : c2HolderNorm σ univ v < ⊤) :
    c2HolderNorm σ univ (u - v) < ⊤ := by
  have heq : u - v = u + (-1 : ℝ) • v := by ext x; simp [sub_eq_add_neg]
  rw [heq]
  have hvc : ContDiff ℝ 2 ((-1 : ℝ) • v) := hv.const_smul (-1 : ℝ)
  have hvn' : c2HolderNorm σ univ ((-1 : ℝ) • v) < ⊤ := by
    simpa only [c2HolderNorm_smul hv, abs_neg, abs_one, ENNReal.ofReal_one, one_mul] using hvn
  exact (c2HolderNorm_add_le σ univ hu hvc).trans_lt (ENNReal.add_lt_top.mpr ⟨hun, hvn'⟩)

private theorem toReal_eventually_lt_of_pairwise_bound {C : ℝ} (hC : 0 ≤ C)
    {e : ℕ → ℝ} (he : ∀ n, 0 < e n) (hez : Tendsto e atTop (𝓝 0))
    {a : ℕ → ℕ → ℝ≥0∞} (hbound : ∀ n m, a n m ≤ ENNReal.ofReal (C * (e n + e m))) :
    ∀ ε > (0 : ℝ), ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N, (a n m).toReal < ε := by
  intro ε hε
  have hε' : 0 < ε / (2 * (C + 1)) := by positivity
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hez) _ hε'
  refine ⟨N, fun n hn m hm => ?_⟩
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hbound n m)
  rw [ENNReal.toReal_ofReal (mul_nonneg hC (add_nonneg (he n).le (he m).le))] at h
  have hsmall (k : ℕ) (hk : N ≤ k) : e k < ε / (2 * (C + 1)) := by
    simpa only [Real.dist_eq, sub_zero, abs_of_pos (he k)] using hN k hk
  refine h.trans_lt ?_
  have hh := add_lt_add (hsmall n hn) (hsmall m hm)
  have he' : ε / (2 * (C + 1)) + ε / (2 * (C + 1)) = ε / (C + 1) := by
    have hC' : C + 1 ≠ 0 := by positivity
    field_simp
    norm_num
  rw [he'] at hh
  have hmul := (lt_div_iff₀ (by positivity : 0 < C + 1)).mp hh
  nlinarith [he n, he m]

/-- Local estimates for homogeneous differences and solvability for smooth
boundary data imply local boundary regularity of a classical solution. -/
theorem c2HolderNorm_unitBall_boundary_patch_lt_top {σ : ℝ}
    (hσ : 0 < σ) (hσ' : σ < 1)
    {V : E d → ι → E d} {b : E d → E d} {c f v : E d → ℝ} (i : Fin d)
    {lam B : ℝ} (hlam : 0 < lam) (hB : 0 ≤ B)
    (hA : ∀ x ∈ Ball d, lam ≤ ∑ k, (V x k i) ^ 2)
    (hb : ∀ x ∈ Ball d, |b x i| ≤ B) (hc : ∀ x ∈ Ball d, 0 ≤ c x)
    (hv : ContDiffOn ℝ 2 v (Ball d)) (hvc : ContinuousOn v (closure (Ball d)))
    (hEq : EqOn (linearEllipticOperator V b c v) f (Ball d))
    {p : E d} {r R s : ℝ} (hr : 0 < r) (hrR : r < R)
    (hv0 : ∀ x ∈ frontier (Ball d) ∩ ball p R, v x = 0)
    (hsolve : ∀ {g : E d → ℝ}, ContDiff ℝ ∞ g → HasCompactSupport g →
      ∃ w : E d → ℝ, ContDiff ℝ 2 w ∧ c2HolderNorm σ univ w < ⊤ ∧
        EqOn w g (frontier (Ball d)) ∧ EqOn (linearEllipticOperator V b c w) f (Ball d))
    {χ : E d → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hχs : tsupport χ ⊆ ball p r) (hχ₁ : ∀ x ∈ ball p s, χ x = 1)
    {C : ℝ} (hC : 0 ≤ C)
    (hlocal : ∀ w : E d → ℝ, ContDiff ℝ 2 w → c2HolderNorm σ univ w < ⊤ →
      (∀ x ∈ frontier (Ball d) ∩ ball p r, w x = 0) →
      EqOn (linearEllipticOperator V b c w) 0 (Ball d) →
      c2HolderNorm σ (Ball d) (χ * w) ≤ ENNReal.ofReal C * supNorm (Ball d) w) :
    c2HolderNorm σ (Ball d ∩ ball p s) v < ⊤ := by
  let U := Ball d
  let hU := isC2HolderDomain_euclidean_unitBall (d := d) σ
  have hK : IsCompact (closure U) := isCompact_of_isClosed_isBounded isClosed_closure hU.2.2.1.closure
  have hS : IsCompact (frontier U) := hK.of_isClosed_subset isClosed_frontier frontier_subset_closure
  let e (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have he (n : ℕ) : 0 < e n := by dsimp [e]; positivity
  have hez : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have happ (n : ℕ) : ∃ w : E d → ℝ, ContDiff ℝ 2 w ∧ c2HolderNorm σ univ w < ⊤ ∧
      (∀ x ∈ frontier U ∩ ball p r, w x = 0) ∧ EqOn (linearEllipticOperator V b c w) f U ∧
      ∀ x ∈ closure U, |w x - v x| ≤ e n := by
    obtain ⟨g, hg, hgc, hg0, hgA⟩ := exists_smooth_boundary_approximation hS
      (hvc.mono frontier_subset_closure) hr hrR (he n) hv0
    obtain ⟨w, hw, hwn, hwbd, hwEq⟩ := hsolve hg hgc
    refine ⟨w, hw, hwn, fun x hx => (hwbd hx.1).trans (hg0 x hx.2), hwEq, ?_⟩
    exact abs_sub_le_of_linearEllipticOperator_eq hU.1 hK i hlam hB hA hb hc
      hw.contDiffOn hv hw.continuous.continuousOn hvc
      (fun x hx => (hwEq hx).trans (hEq hx).symm) (he n).le
      (fun x hx => by simpa only [hwbd hx] using hgA x hx)
  choose w hw hwn hw0 hwEq hwA using happ
  let z (n : ℕ) := χ * w n
  have hz (n : ℕ) : ContDiff ℝ 2 (z n) := (hχ.of_le (by simp)).mul (hw n)
  obtain ⟨D, _, hD⟩ := HolderCutoffV2.c2HolderNorm_mul_cutoff hσ hσ' χ hχ hχc
  have hzn (n : ℕ) : c2HolderNorm σ U (z n) < ⊤ :=
    (c2HolderNorm_mono σ (subset_univ U) _).trans_lt
      ((hD (w n) (hw n) (hwn n)).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hwn n)))
  have hdiff (n m : ℕ) : c2HolderNorm σ U (z n - z m) ≤ ENNReal.ofReal (C * (e n + e m)) := by
    have hwsub : ContDiff ℝ 2 (w n - w m) := (hw n).sub (hw m)
    have hsubN := c2HolderNorm_sub_lt_top (hw n) (hw m) (hwn n) (hwn m)
    have hsubEq : EqOn (linearEllipticOperator V b c (w n - w m)) 0 U := by
      intro x hx
      change linearEllipticOperator V b c (w n - w m) x = 0
      rw [linearEllipticOperator_sub (hw n).contDiffAt (hw m).contDiffAt, hwEq n hx, hwEq m hx, sub_self]
    have hzEq : z n - z m = χ * (w n - w m) := by
      ext x
      simp only [z, Pi.mul_apply, Pi.sub_apply]
      ring
    have hnorm : supNorm U (w n - w m) ≤ ENNReal.ofReal (e n + e m) := by
      apply supNorm_le_of_abs_bound
      intro x hx
      change |w n x - w m x| ≤ _
      have hh := abs_sub (w n x - v x) (w m x - v x)
      rw [show (w n x - v x) - (w m x - v x) = w n x - w m x by ring] at hh
      exact hh.trans (add_le_add (hwA n x (subset_closure hx)) (hwA m x (subset_closure hx)))
    rw [hzEq, ENNReal.ofReal_mul hC]
    exact (hlocal _ hwsub hsubN
      (fun x hx => by simp only [Pi.sub_apply, hw0 n x hx, hw0 m x hx, sub_self]) hsubEq).trans
      (mul_le_mul' le_rfl hnorm)
  have hCauchy := toReal_eventually_lt_of_pairwise_bound hC he hez hdiff
  have hpoint (x : E d) (hx : x ∈ closure U) : Tendsto (fun n => z n x) atTop (𝓝 ((χ * v) x)) := by
    have h : Tendsto (fun n => w n x) atTop (𝓝 (v x)) := by
      refine Metric.tendsto_atTop.mpr fun ε hε => ?_
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hez) ε hε
      refine ⟨N, fun n hn => ?_⟩
      rw [Real.dist_eq]
      exact (hwA n x hx).trans_lt
        (by simpa only [Real.dist_eq, sub_zero, abs_of_pos (he n)] using hN n hn)
    exact h.const_mul (χ x)
  have hbd (n : ℕ) (x : E d) (hx : x ∈ frontier U) : z n x = 0 := by
    by_cases hx' : x ∈ ball p r
    · simp only [z, Pi.mul_apply, hw0 n x ⟨hx, hx'⟩, mul_zero]
    · have h : χ x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx' (hχs h))
      simp only [z, Pi.mul_apply, h, zero_mul]
  obtain ⟨W, _, hW, hWV⟩ := exists_dirichlet_limit_of_c2HolderNorm_cauchy hσ.le hU.1
    (fun n => (hz n).contDiffOn) (fun n => (hz n).continuous.continuousOn) hbd hzn
    (fun n m => (hdiff n m).trans_lt ENNReal.ofReal_lt_top) hCauchy hpoint
  have hEq' : EqOn v W (U ∩ ball p s) := by
    intro x hx
    have h := hWV (subset_closure hx.1)
    simpa only [Pi.mul_apply, hχ₁ x hx.2, one_mul] using h.symm
  rw [c2HolderNorm_congr_on_open (hU.1.inter isOpen_ball) σ hEq']
  exact (c2HolderNorm_mono σ inter_subset_left W).trans_lt hW

end LatticeProb.Analysis.Schauder
