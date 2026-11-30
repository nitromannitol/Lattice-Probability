/- Adapted from Leonardo Bonanno's lean-formalizations (https://github.com/leobon12/lean-formalizations),
   source module SupercriticalLQGUniqueness.B2.DG20Conc.LaneCPathDegree at commit fdb5cad; only the module paths of local imports are changed. -/
import LatticeProb.LQG.Supercritical.Uniqueness.B2.Strong.LoopSep
import LatticeProb.LQG.Supercritical.Uniqueness.B2.DG20Conc.PartC.InwardPush
import Mathlib.Analysis.Complex.Convex

 

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set QuantumZipper.CA.Topo

namespace SupercriticalLQGUniqueness.B2.DG20Conc

 
theorem partC_loopDeg_sub_eq_of_path_avoids (L : C(unitInterval, ℂ))
    (hclosed : L 0 = L 1) {a b : ℂ} (γ : Path a b)
    (havoid : ∀ t s, L t ≠ γ s) :
    loopDeg ⟨fun t => L t - a, L.continuous.sub continuous_const⟩
      (fun t => sub_ne_zero.mpr (by simpa only [Path.source] using havoid t 0)) =
    loopDeg ⟨fun t => L t - b, L.continuous.sub continuous_const⟩
      (fun t => sub_ne_zero.mpr (by simpa only [Path.target] using havoid t 1)) := by
  let H : C(unitInterval × unitInterval, ℂ) :=
    ⟨fun p => L p.1 - γ p.2, by fun_prop⟩
  have hH : ∀ p, H p ≠ 0 := by
    intro p hp
    exact havoid p.1 p.2 (sub_eq_zero.mp hp)
  have hcH : ∀ s, H (0, s) = H (1, s) := by
    intro s
    simp only [H, ContinuousMap.coe_mk, hclosed]
  have hdeg := loopDeg_homotopy H hH hcH
  simpa only [slice, H, ContinuousMap.coe_mk, Path.source, Path.target] using hdeg

 

theorem partC_inner_cluster_convex : Convex ℝ partCInnerCluster := by
  rw [← convexHull_eq_self]
  simp only [partCInnerCluster, Complex.convexHull_reProdIm]
  simp only [(convex_Icc (-1 : ℝ) 2).convexHull_eq]

 
theorem partC_loopDeg_inner_eq (L : C(unitInterval, ℂ))
    (hclosed : L 0 = L 1) (hopen : ∀ t, L t ∈ partCDoublePrimeAround)
    {x : ℂ} (hx : x ∈ partCInnerCluster) :
    loopDeg ⟨fun t => L t - partCSquareCenter, L.continuous.sub continuous_const⟩
      (fun t => sub_ne_zero.mpr (fun heq => (hopen t).2 (heq ▸ by
        norm_num [partCSquareCenter, partCInnerCluster, Complex.mem_reProdIm]))) =
    loopDeg ⟨fun t => L t - x, L.continuous.sub continuous_const⟩
      (fun t => sub_ne_zero.mpr (fun heq => (hopen t).2 (heq ▸ hx))) := by
  have hcenter : partCSquareCenter ∈ partCInnerCluster := by
    norm_num [partCSquareCenter, partCInnerCluster, Complex.mem_reProdIm]
  let γ : Path partCSquareCenter x := Path.segment partCSquareCenter x
  have hγ : ∀ s, γ s ∈ partCInnerCluster := by
    intro s
    apply (partC_inner_cluster_convex.segment_subset hcenter hx)
    rw [← Path.range_segment]
    exact ⟨s, rfl⟩
  have havoid : ∀ t s, L t ≠ γ s := by
    intro t s heq
    exact (hopen t).2 (heq ▸ hγ s)
  exact partC_loopDeg_sub_eq_of_path_avoids L hclosed γ havoid

 
theorem partC_loopDeg_zero_of_halfspace (ℓ : ℂ →L[ℝ] ℝ) (v : ℂ)
    (hv : ℓ v < 0) (P : C(unitInterval, ℂ))
    (hc : P 0 = P 1) (hneg : ∀ t, ℓ (P t) < 0) :
    loopDeg P (fun t => by
      intro hz
      have := hneg t
      rw [hz, map_zero] at this
      exact (not_lt.mpr le_rfl) this) = 0 := by
  let H : C(unitInterval × unitInterval, ℂ) :=
    ⟨fun p => (1 - (p.2 : ℝ)) • P p.1 + (p.2 : ℝ) • v, by fun_prop⟩
  have hHneg : ∀ p, ℓ (H p) < 0 := by
    intro p
    have hs0 : 0 ≤ (p.2 : ℝ) := p.2.2.1
    have hs1 : (p.2 : ℝ) ≤ 1 := p.2.2.2
    change ℓ ((1 - (p.2 : ℝ)) • P p.1 + (p.2 : ℝ) • v) < 0
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    have h₁ : (1 - (p.2 : ℝ)) * ℓ (P p.1) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) (hneg p.1).le
    have h₂ : (p.2 : ℝ) * ℓ v ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hs0 hv.le
    by_cases hs : (p.2 : ℝ) = 0
    · simpa [hs] using hneg p.1
    · have h₂' : (p.2 : ℝ) * ℓ v < 0 := mul_neg_of_pos_of_neg (lt_of_le_of_ne hs0 (Ne.symm hs)) hv
      linarith
  have hH : ∀ p, H p ≠ 0 := by
    intro p hz
    have h := hHneg p
    rw [hz, map_zero] at h
    exact (not_lt.mpr le_rfl) h
  have hcH : ∀ s, H (0, s) = H (1, s) := by
    intro s
    simp only [H, ContinuousMap.coe_mk, hc]
  have hdeg := loopDeg_homotopy H hH hcH
  have heq0 : slice H 0 = P := by
    ext t
    simp [slice, H]
  have heq1 : slice H 1 = ContinuousMap.const unitInterval v := by
    ext t
    simp [slice, H]
  have hv0 : v ≠ 0 := by
    intro hz
    rw [hz, map_zero] at hv
    exact (not_lt.mpr le_rfl) hv
  have hdeg' : loopDeg P (fun t => by
      intro hz
      have := hneg t
      rw [hz, map_zero] at this
      exact (not_lt.mpr le_rfl) this) =
      loopDeg (ContinuousMap.const unitInterval v) (fun _ => hv0) := by
    simpa only [heq0, heq1] using hdeg
  simpa only [loopDeg_const] using hdeg'

 

theorem partC_loopDeg_outer_eq_zero (L : C(unitInterval, ℂ))
    (hclosed : L 0 = L 1) (hopen : ∀ t, L t ∈ partCDoublePrimeAround)
    {y : ℂ} (hy : y ∈ partCDoublePrimeOuter) :
    loopDeg ⟨fun t => L t - y, L.continuous.sub continuous_const⟩
      (fun t => sub_ne_zero.mpr (fun heq => (by
        have hy' : y ∉ interior partCOuterCluster := by
          change y ∈ frontier partCOuterCluster at hy
          rw [frontier_eq_inter_compl_interior] at hy
          exact hy.1
        exact hy' (heq ▸ (hopen t).1)))) = 0 := by
  have hyout : y ∉ interior partCOuterCluster := by
    change y ∈ frontier partCOuterCluster at hy
    rw [frontier_eq_inter_compl_interior] at hy
    exact hy.1
  have hcoords (t : unitInterval) :
      -2 < (L t).re ∧ (L t).re < 3 ∧ -2 < (L t).im ∧ (L t).im < 3 := by
    have ht := (hopen t).1
    simp only [partCOuterCluster, Complex.interior_reProdIm,
      interior_Icc, Complex.mem_reProdIm, mem_Ioo] at ht
    exact ⟨ht.1.1, ht.1.2, ht.2.1, ht.2.2⟩
  have hcases : y.re ≤ -2 ∨ 3 ≤ y.re ∨ y.im ≤ -2 ∨ 3 ≤ y.im := by
    by_contra h
    push Not at h
    apply hyout
    simp only [partCOuterCluster, Complex.interior_reProdIm,
      interior_Icc, Complex.mem_reProdIm, mem_Ioo]
    exact ⟨⟨h.1, h.2.1⟩, h.2.2⟩
  let P : C(unitInterval, ℂ) :=
    ⟨fun t => L t - y, L.continuous.sub continuous_const⟩
  have hcP : P 0 = P 1 := by simp only [P, ContinuousMap.coe_mk, hclosed]
  rcases hcases with hleft | hright | hbottom | htop
  · have hneg : ∀ t, (-Complex.reCLM) (P t) < 0 := by
      intro t
      change -((L t).re - y.re) < 0
      linarith [(hcoords t).1]
    simpa only [P] using
      partC_loopDeg_zero_of_halfspace (-Complex.reCLM) (1 : ℂ)
        (by norm_num) P hcP hneg
  · have hneg : ∀ t, Complex.reCLM (P t) < 0 := by
      intro t
      change (L t).re - y.re < 0
      linarith [(hcoords t).2.1]
    simpa only [P] using
      partC_loopDeg_zero_of_halfspace Complex.reCLM (-1 : ℂ)
        (by norm_num) P hcP hneg
  · have hneg : ∀ t, (-Complex.imCLM) (P t) < 0 := by
      intro t
      change -((L t).im - y.im) < 0
      linarith [(hcoords t).2.2.1]
    simpa only [P] using
      partC_loopDeg_zero_of_halfspace (-Complex.imCLM) Complex.I
        (by norm_num) P hcP hneg
  · have hneg : ∀ t, Complex.imCLM (P t) < 0 := by
      intro t
      change (L t).im - y.im < 0
      linarith [(hcoords t).2.2.2]
    simpa only [P] using
      partC_loopDeg_zero_of_halfspace Complex.imCLM (-Complex.I)
        (by norm_num) P hcP hneg

 

theorem partC_open_loop_disconnects (L : C(unitInterval, ℂ))
    (hclosed : L 0 = L 1) (hopen : ∀ t, L t ∈ partCDoublePrimeAround)
    (hdeg : loopDeg
      ⟨fun t => L t - partCSquareCenter, L.continuous.sub continuous_const⟩
      (fun t => sub_ne_zero.mpr (fun heq => (hopen t).2 (heq ▸ by
        norm_num [partCSquareCenter, partCInnerCluster, Complex.mem_reProdIm]))) ≠ 0) :
    LQGMetric.Disconnects (range L) partCDoublePrimeInner partCDoublePrimeOuter := by
  intro x y γ hx hy
  have hinnerClosed : IsClosed partCInnerCluster :=
    isClosed_Icc.reProdIm isClosed_Icc
  have hx' : x ∈ partCInnerCluster :=
    hinnerClosed.closure_eq ▸ frontier_subset_closure hx
  by_contra hempty
  have havoid : ∀ t s, L t ≠ γ s := by
    intro t s heq
    apply hempty
    exact ⟨γ s, ⟨s, rfl⟩, ⟨t, heq⟩⟩
  have hinner := partC_loopDeg_inner_eq L hclosed hopen hx'
  have hpath := partC_loopDeg_sub_eq_of_path_avoids L hclosed γ havoid
  have houter := partC_loopDeg_outer_eq_zero L hclosed hopen hy
  exact hdeg (hinner.trans (hpath.trans houter))

end SupercriticalLQGUniqueness.B2.DG20Conc
