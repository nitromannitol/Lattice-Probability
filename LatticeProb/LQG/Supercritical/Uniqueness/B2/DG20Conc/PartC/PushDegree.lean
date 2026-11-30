/- Adapted from Leonardo Bonanno's lean-formalizations (https://github.com/leobon12/lean-formalizations),
   source module SupercriticalLQGUniqueness.B2.DG20Conc.LaneCPushDegree at commit fdb5cad; only the module paths of local imports are changed. -/
import LatticeProb.LQG.Supercritical.Uniqueness.B2.DG20Conc.PartC.PushEstimate
import LatticeProb.LQG.QuantumZipper.Proofs.Complex.TopoDegree

 

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set QuantumZipper.CA.Topo

namespace SupercriticalLQGUniqueness.B2.DG20Conc

 
theorem partC_closed_ring_norm_ge {z : ℂ} (hz : z ∈ partCDoublePrimeCross) :
    3 / 2 ≤ ‖z - partCSquareCenter‖ := by
  have hr := (partC_closed_ring_radius z hz).1
  have hre : |partCSquareX z| ≤ ‖z - partCSquareCenter‖ := by
    simpa [partCSquareX, partCSquareCenter] using
      Complex.abs_re_le_norm (z - partCSquareCenter)
  have him : |partCSquareY z| ≤ ‖z - partCSquareCenter‖ := by
    simpa [partCSquareY, partCSquareCenter] using
      Complex.abs_im_le_norm (z - partCSquareCenter)
  exact hr.trans (max_le hre him)

 

theorem partC_inwardPush_loopDeg_eq {d : ℝ} (hd : 0 < d)
    (hdsmall : d ≤ 1 / 1000) (P : C(unitInterval, ℂ))
    (hP : ∀ t, P t ∈ partCDoublePrimeCross)
    (hclosed : P 0 = P 1) :
    loopDeg
      ⟨fun t => partCInwardPush d (P t) - partCSquareCenter,
        ((partC_inwardPush_continuous d).comp P.continuous).sub continuous_const⟩
      (by
        intro t hzero
        have hz := (partC_inwardPush_mem_open hd hdsmall (hP t)).2
        apply hz
        have hcenter : partCSquareCenter ∈ partCInnerCluster := by
          norm_num [partCSquareCenter, partCInnerCluster, Complex.mem_reProdIm]
        exact (sub_eq_zero.mp hzero) ▸ hcenter) =
    loopDeg
      ⟨fun t => P t - partCSquareCenter, P.continuous.sub continuous_const⟩
      (by
        intro t hzero
        have hnorm := partC_closed_ring_norm_ge (hP t)
        change P t - partCSquareCenter = 0 at hzero
        rw [hzero, norm_zero] at hnorm
        norm_num at hnorm) := by
  let γ : C(unitInterval, ℂ) :=
    ⟨fun t => partCInwardPush d (P t) - partCSquareCenter,
      ((partC_inwardPush_continuous d).comp P.continuous).sub continuous_const⟩
  let δ : C(unitInterval, ℂ) :=
    ⟨fun t => P t - partCSquareCenter, P.continuous.sub continuous_const⟩
  have hγ : ∀ t, γ t ≠ 0 := by
    intro t hzero
    have hz := (partC_inwardPush_mem_open hd hdsmall (hP t)).2
    apply hz
    have hcenter : partCSquareCenter ∈ partCInnerCluster := by
      norm_num [partCSquareCenter, partCInnerCluster, Complex.mem_reProdIm]
    exact (sub_eq_zero.mp hzero) ▸ hcenter
  have hδ : ∀ t, δ t ≠ 0 := by
    intro t hzero
    have hnorm := partC_closed_ring_norm_ge (hP t)
    rw [show P t - partCSquareCenter = 0 from hzero, norm_zero] at hnorm
    norm_num at hnorm
  have hγc : γ 0 = γ 1 := by simp only [γ, ContinuousMap.coe_mk, hclosed]
  have hδc : δ 0 = δ 1 := by simp only [δ, ContinuousMap.coe_mk, hclosed]
  have hclose : ∀ t, ‖γ t - δ t‖ < ‖δ t‖ := by
    intro t
    have hdisp := partC_inwardPush_dist_le hd.le (hP t)
    have hnorm := partC_closed_ring_norm_ge (hP t)
    change ‖(partCInwardPush d (P t) - partCSquareCenter) -
      (P t - partCSquareCenter)‖ < ‖P t - partCSquareCenter‖
    have heq : (partCInwardPush d (P t) - partCSquareCenter) -
        (P t - partCSquareCenter) = partCInwardPush d (P t) - P t := by ring
    rw [heq, ← dist_eq_norm]
    have hs : 30 * d < 3 / 2 := by linarith
    exact hdisp.trans_lt (hs.trans_le hnorm)
  exact loopDeg_eq_of_norm_sub_lt γ δ hγ hδ hγc hδc hclose

end SupercriticalLQGUniqueness.B2.DG20Conc
