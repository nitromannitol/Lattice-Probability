import LatticeProb.Analysis.Elliptic.ClassicalDirichletAlgebra
import LatticeProb.Analysis.Elliptic.CompactHolderData
import LatticeProb.Analysis.Elliptic.HolderBallInterpolation
import LatticeProb.Analysis.Elliptic.HolderNormExtension
import LatticeProb.Analysis.Elliptic.HolderExtensionProved
import LatticeProb.Analysis.Elliptic.LinearEllipticHomotopy
import LatticeProb.Analysis.Elliptic.LinearEllipticSupBound
import LatticeProb.Analysis.Schauder.UnitBallDirichletPerturbation

/-!
# Solutions on the ball with smooth boundary values

Subtract a smooth ambient representative of the boundary values and
solve the resulting zero-boundary equation. Extend the solution's
Hölder jets to obtain a globally twice differentiable representative.
-/

namespace LatticeProb.Analysis.Schauder

open Set LatticeProb.Elliptic LatticeProb.Elliptic.HolderExtension
open LatticeProb.Elliptic.HolderExtension.PatchAssembly LatticeProb.Euclidean.Lattice
open scoped ENNReal ContDiff Topology

variable {d : ℕ} {ι : Type*} [Fintype ι]
private abbrev Ball (d : ℕ) := {x : E d | radius x < 1}

private theorem linearEllipticOperator_add {V : E d → ι → E d} {b : E d → E d}
    {c u v : E d → ℝ} {x : E d} (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) :
    linearEllipticOperator V b c (u + v) x =
      linearEllipticOperator V b c u x + linearEllipticOperator V b c v x := by
  have he : u + v = u - (-1 : ℝ) • v := by
    ext y
    simp
  have hneg : ContDiffAt ℝ 2 ((-1 : ℝ) • v) x := by
    change ContDiffAt ℝ 2 (fun y => (-1 : ℝ) • v y) x
    exact hv.const_smul _
  rw [he, linearEllipticOperator_sub hu hneg, linearEllipticOperator_smul hv]
  ring

/-- The coordinate data of the operator applied to a finite Hölder jet are finite. -/
theorem c0HolderNorm_linearEllipticOperator_lt_top_of_unitBall {σ : ℝ}
    (hσ : 0 < σ) (hσ' : σ < 1) {V : E d → ι → E d} {b : E d → E d} {c u : E d → ℝ}
    (ha : ∀ i j, c0HolderNorm σ (Ball d) (principalError V i j) < ⊤)
    (hb : ∀ i, c0HolderNorm σ (Ball d) (fun x => b x i) < ⊤)
    (hc : c0HolderNorm σ (Ball d) c < ⊤)
    (hu : ContDiffOn ℝ 2 u (Ball d)) (hun : c2HolderNorm σ (Ball d) u < ⊤) :
    c0HolderNorm σ (Ball d) (linearEllipticOperator V b c u) < ⊤ := by
  let S := Ball d
  have he : linearEllipticOperator V b c u =
      laplacian u + ((∑ i, ∑ j, principalError V i j * secondPartial i j u) +
        (∑ i, (fun x => b x i) * partialDeriv i u) - c * u) := by
    funext x
    rw [← laplacian_add_coordinateEllipticOperator_principalError]
    simp only [coordinateEllipticOperator, Pi.add_apply, Pi.sub_apply, Finset.sum_apply,
      Pi.mul_apply]
  rw [he]
  obtain ⟨C, _, hC⟩ := exists_c0HolderNorm_lower_order_le_of_unitBall (d := d) hσ hσ' zero_lt_one
  have hL := (hC hu hun)
  have hN : ENNReal.ofReal C * supNorm S u + ENNReal.ofReal 1 * c2HolderNorm σ S u < ⊤ :=
    ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top (supNorm_le_c2HolderNorm.trans_lt hun),
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top hun⟩
  apply (c0HolderNorm_add_le _ _).trans_lt
  refine ENNReal.add_lt_top.mpr ⟨(c0HolderNorm_laplacian_le S u).trans_lt hun, ?_⟩
  apply (c0HolderNorm_sub_le _ _).trans_lt
  refine ENNReal.add_lt_top.mpr ⟨?_, (c0HolderNorm_mul_le _ _).trans_lt (ENNReal.mul_lt_top hc (hL.1.trans_lt hN))⟩
  refine (c0HolderNorm_add_le _ _).trans_lt (ENNReal.add_lt_top.mpr ⟨?_, ?_⟩)
  · refine (c0HolderNorm_finsetSum_le Finset.univ _).trans_lt (ENNReal.sum_lt_top.mpr fun i _ => ?_)
    refine (c0HolderNorm_finsetSum_le Finset.univ _).trans_lt (ENNReal.sum_lt_top.mpr fun j _ => ?_)
    exact (c0HolderNorm_mul_le _ _).trans_lt (ENNReal.mul_lt_top (ha i j)
      (ENNReal.add_lt_top.mpr ⟨(secondPartial_supNorm_le_c2HolderNorm i j).trans_lt hun,
        (secondPartial_holderSeminorm_le_c2HolderNorm i j).trans_lt hun⟩))
  · exact (c0HolderNorm_finsetSum_le Finset.univ _).trans_lt
      (ENNReal.sum_lt_top.mpr fun i _ => (c0HolderNorm_mul_le _ _).trans_lt
        (ENNReal.mul_lt_top (hb i) ((hL.2 i).trans_lt hN)))

/-- Zero-boundary solvability gives solutions for smooth compactly supported
boundary data, with a globally twice differentiable representative. -/
theorem exists_unitBall_solution_of_smooth_boundary
    (hd : 2 ≤ d) {σ : ℝ} (hσ : 0 < σ) (hσ' : σ < 1)
    {V : E d → ι → E d} {b : E d → E d} {c : E d → ℝ}
    (ha : ∀ i j, c0HolderNorm σ (Ball d) (principalError V i j) < ⊤)
    (hb : ∀ i, c0HolderNorm σ (Ball d) (fun x => b x i) < ⊤)
    (hc : c0HolderNorm σ (Ball d) c < ⊤)
    (hzero : ∀ {f : E d → ℝ}, ContinuousOn f (Ball d) → c0HolderNorm σ (Ball d) f < ⊤ →
      ∃ u : E d → ℝ, ContDiffOn ℝ 2 u (Ball d) ∧ ContinuousOn u (closure (Ball d)) ∧
        (∀ x ∈ frontier (Ball d), u x = 0) ∧ c2HolderNorm σ (Ball d) u < ⊤ ∧
        EqOn (linearEllipticOperator V b c u) f (Ball d))
    {f g : E d → ℝ} (hf : c0HolderNorm σ (Ball d) f < ⊤)
    (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) :
    ∃ v : E d → ℝ, ContDiff ℝ 2 v ∧ c2HolderNorm σ univ v < ⊤ ∧
      EqOn v g (frontier (Ball d)) ∧ EqOn (linearEllipticOperator V b c v) f (Ball d) := by
  let S := Ball d
  let hS := isC2HolderDomain_euclidean_unitBall (d := d) σ
  let F := f - linearEllipticOperator V b c g
  have hg₂ : ContDiff ℝ 2 g := hg.of_le (by simp)
  have hgn : c2HolderNorm σ univ g < ⊤ :=
    c2HolderNorm_lt_top_of_contDiff_three_compactSupport hσ hσ' (hg.of_le (by simp)) hgc
  have hF : c0HolderNorm σ S F < ⊤ := (c0HolderNorm_sub_le _ _).trans_lt
    (ENNReal.add_lt_top.mpr ⟨hf, c0HolderNorm_linearEllipticOperator_lt_top_of_unitBall
      hσ hσ' ha hb hc hg₂.contDiffOn ((c2HolderNorm_mono σ (subset_univ S) g).trans_lt hgn)⟩)
  obtain ⟨F₀, hF₀, hF₁, _⟩ := exists_c0HolderNorm_extension hσ hσ'.le hF
  have hFc : ContinuousOn F S := hF₀.continuousOn.congr hF₁.symm
  obtain ⟨u, hu, huc, hu0, hun, hEq⟩ := hzero hFc hF
  obtain ⟨C, _, hC⟩ := gilbargTrudingerHolderExtension_holds d hd σ hσ hσ' S hS univ isOpen_univ (subset_univ _)
  obtain ⟨w, hw, _, _, hwu, hwn⟩ := hC u hu hun
  have hwuc : EqOn w u (closure S) :=
    hwu.of_subset_closure hw.continuous.continuousOn huc subset_closure subset_rfl
  refine ⟨w + g, hw.add hg₂, (c2HolderNorm_add_le σ univ hw hg₂).trans_lt
    (ENNReal.add_lt_top.mpr ⟨hwn.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hun), hgn⟩), ?_, ?_⟩
  · intro x hx
    simp only [Pi.add_apply, hwuc (frontier_subset_closure hx), hu0 x hx, zero_add]
  · intro x hx
    have he : w =ᶠ[𝓝 x] u := Filter.eventually_of_mem (hS.1.mem_nhds hx) hwu
    rw [linearEllipticOperator_add hw.contDiffAt hg₂.contDiffAt]
    have ho : linearEllipticOperator V b c w x = linearEllipticOperator V b c u x := by
      simp only [linearEllipticOperator, (he.iteratedFDeriv ℝ 2).eq_of_nhds, he.fderiv_eq, hwu hx]
    rw [ho, hEq hx]
    change f x - linearEllipticOperator V b c g x + linearEllipticOperator V b c g x = f x
    ring

end LatticeProb.Analysis.Schauder
