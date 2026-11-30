import LatticeProb.Analysis.Elliptic.FlattenedLaplacian
import LatticeProb.Analysis.Elliptic.HolderCoefficientOscillation
import LatticeProb.Analysis.Elliptic.HolderNormExtension

/-!
# Freezing the principal coefficients in a graph chart

The leading coefficients in graph coordinates depend on first derivatives
of the defining graph. Their differences from their central values extend
to globally defined Hölder coefficients of arbitrarily small norm.
-/

namespace LatticeProb.Elliptic

open Set Filter Metric
open scoped Topology ENNReal

variable {d : ℕ}
private abbrev E := Fin d → ℝ

/-- The principal matrix of the coordinate Laplacian in flattened coordinates. -/
noncomputable def flattenedLeadingCoefficient (i : Fin d) (ε : ℝ) (g : E (d := d) → ℝ)
    (j k : Fin d) (y : E (d := d)) : ℝ :=
  ∑ l, graphDerivative i ε g (unflattenGraph i ε g y) j l *
    graphDerivative i ε g (unflattenGraph i ε g y) k l

/-- Leading entries of a (C^2) graph shear are locally (C^1). -/
theorem contDiffAt_flattenedLeadingCoefficient (i : Fin d) (ε : ℝ)
    {g : E (d := d) → ℝ} {p : E (d := d)} (hg : ContDiff ℝ 2 g) (j k : Fin d) :
    ContDiffAt ℝ 1 (flattenedLeadingCoefficient i ε g j k) p := by
  have hpartial (l : Fin d) : ContDiff ℝ 1 (partialDeriv l g) :=
    (hg.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have hgraph (a l : Fin d) (q : E (d := d)) :
      ContDiffAt ℝ 1 (fun x => graphDerivative i ε g x a l) q := by
    by_cases ha : a = i
    · simpa only [graphDerivative, ite_eq_left ha] using contDiffAt_const.mul
        (contDiffAt_const.sub (hpartial l).contDiffAt)
    · simpa only [graphDerivative, ite_eq_right ha] using
        (contDiffAt_const (c := (if a = l then (1 : ℝ) else 0)))
  let φ := unflattenGraph i ε g
  have hφ : ContDiffAt ℝ 1 φ p :=
    (contDiffAt_unflattenGraph i ε hg.contDiffAt).of_le (by norm_num)
  unfold flattenedLeadingCoefficient
  apply ContDiffAt.sum
  intro l _
  exact ((hgraph j l (φ p)).comp p hφ).mul ((hgraph k l (φ p)).comp p hφ)

/-- Every leading entry differs from its frozen value by a globally bounded
Hölder extension on a sufficiently small common chart ball. -/
theorem exists_frozenCoefficient_error_extension (i : Fin d) (ε : ℝ)
    {g : E (d := d) → ℝ} (hg : ContDiff ℝ 2 g) (p : E (d := d))
    {σ δ : ℝ} (hσ : 0 < σ) (hσ' : σ < 1) (hδ : 0 < δ) :
    ∃ (r : ℝ) (a : Fin d → Fin d → E (d := d) → ℝ), 0 < r ∧
      ∀ j k, Continuous (a j k) ∧ c0HolderNorm σ univ (a j k) ≤ ENNReal.ofReal δ ∧
        EqOn (a j k) (fun y => flattenedLeadingCoefficient i ε g j k p -
          flattenedLeadingCoefficient i ε g j k y) (ball p r) := by
  let f (j k : Fin d) := fun y => -flattenedLeadingCoefficient i ε g j k y
  have hsmall (j k : Fin d) : ∃ t : ℝ, 0 < t ∧
      c0HolderNorm σ (ball p t) (fun y => f j k y - f j k p) ≤ ENNReal.ofReal δ := by
    have hf : ContDiffAt ℝ 1 (f j k) p := (contDiffAt_flattenedLeadingCoefficient i ε hg j k).neg
    obtain ⟨L, U, hU, hL⟩ := hf.exists_lipschitzOnWith
    obtain ⟨R, hR, hRU⟩ := Metric.mem_nhds_iff.mp hU
    obtain ⟨t, ht, _, he⟩ := exists_c0HolderNorm_sub_const_le_of_lipschitzOnWith_ball hσ hσ' hR p L hδ
    exact ⟨t, ht, he _ (hL.mono hRU)⟩
  choose t ht hbound using hsmall
  have hnear : (⋂ j, ⋂ k, ball p (t j k)) ∈ 𝓝 p :=
    iInter_mem.mpr fun j => iInter_mem.mpr fun k => ball_mem_nhds p (ht j k)
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp hnear
  have hext (j k : Fin d) : ∃ a : E (d := d) → ℝ,
      Continuous a ∧ c0HolderNorm σ univ a ≤ ENNReal.ofReal δ ∧
        EqOn a (fun y => flattenedLeadingCoefficient i ε g j k p -
          flattenedLeadingCoefficient i ε g j k y) (ball p r) := by
    obtain ⟨a, ha, heq, hn⟩ := exists_c0HolderNorm_extension hσ hσ'.le
      ((hbound j k).trans_lt ENNReal.ofReal_lt_top)
    have hball : ball p r ⊆ ball p (t j k) :=
      fun y hy => mem_iInter.mp (mem_iInter.mp (hsub hy) j) k
    refine ⟨a, ha, hn.trans (hbound j k), ?_⟩
    intro y hy
    rw [heq (hball hy)]
    dsimp [f]
    ring
  choose a ha using hext
  exact ⟨r, a, hr, ha⟩

end LatticeProb.Elliptic
