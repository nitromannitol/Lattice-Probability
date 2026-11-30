import LatticeProb.Analysis.Elliptic.DirichletPerturbationMap
import LatticeProb.Analysis.Elliptic.LinearEllipticHomotopy
import LatticeProb.Analysis.Elliptic.LinearEllipticSupBound
import LatticeProb.Analysis.Elliptic.LinearMethodOfContinuity
import LatticeProb.Analysis.Schauder.UnitBallPerturbedEstimate

/-!
# Dirichlet solvability for a perturbed unit-ball Laplacian

The factorized homotopy preserves directional ellipticity and the sign of
the mass. Its uniform supremum and Schauder bounds give the method of
continuity on the spaces of compatible Hölder fields.
-/

namespace LatticeProb.Analysis.Schauder

open Set Metric LatticeProb.Elliptic LatticeProb.Elliptic.HolderExtension LatticeProb.Euclidean.Lattice
open scoped ENNReal

set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 150000

variable {d : ℕ} {ι : Type*} [Fintype ι]
private abbrev Ball (d : ℕ) := {x : E d | radius x < 1}

private theorem c0HolderNorm_smul_le_of_Icc {σ t : ℝ} {S : Set (E d)} {g : E d → ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : c0HolderNorm σ S (t • g) ≤ c0HolderNorm σ S g := by
  rw [c0HolderNorm_smul, abs_of_nonneg ht.1]
  have he : ENNReal.ofReal t ≤ 1 := by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal ht.2
  simpa only [one_mul] using mul_le_mul' he (le_refl (c0HolderNorm σ S g))

set_option maxHeartbeats 400000 in
/-- Solvability with zero boundary values for a factorized operator with small
principal error and bounded Hölder drift and mass. -/
theorem exists_unitBall_dirichlet_of_small_principal
    (hSchauder : LatticeProb.External.GilbargTrudingerSchauderEstimate)
    (hd : 2 ≤ d) {σ : ℝ} (hσ : 0 < σ) (hσ' : σ < 1)
    (hL : Function.Surjective (dirichletLaplacian σ (isC2HolderDomain_euclidean_unitBall (d := d) σ).1)) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (V : E d → ι → E d) (b : E d → E d) (c : E d → ℝ),
        (∀ i j, ContinuousOn (principalError V i j) (Ball d)) →
        (∀ i, ContinuousOn (fun x => b x i) (Ball d)) → ContinuousOn c (Ball d) →
        (∀ i j, c0HolderNorm σ (Ball d) (principalError V i j) ≤ ENNReal.ofReal δ) →
        (∀ i, c0HolderNorm σ (Ball d) (fun x => b x i) < ⊤) →
        c0HolderNorm σ (Ball d) c < ⊤ →
        (∀ x ∈ Ball d, 0 ≤ c x) →
        (∃ (i : Fin d) (lam : ℝ), 0 < lam ∧ lam ≤ 1 ∧
          ∀ x ∈ Ball d, lam ≤ ∑ k, (V x k i) ^ 2) →
        ∀ {f : E d → ℝ}, ContinuousOn f (Ball d) → c0HolderNorm σ (Ball d) f < ⊤ →
        ∃ u : E d → ℝ, ContDiffOn ℝ 2 u (Ball d) ∧ ContinuousOn u (closure (Ball d)) ∧
          (∀ x ∈ frontier (Ball d), u x = 0) ∧ c2HolderNorm σ (Ball d) u < ⊤ ∧
          EqOn (linearEllipticOperator V b c u) f (Ball d) := by
  classical
  let U := Ball d
  have hU : IsC2HolderDomain σ U := isC2HolderDomain_euclidean_unitBall (d := d) σ
  let : CompleteSpace (dirichletHolderSubmodule σ hU.1) := completeSpace_dirichletHolder σ hU.1
  let : CompleteSpace (holderDataSubmodule σ U) := completeSpace_holderData σ U
  let L : DirichletHolderContinuousLinearMap σ hU.1 := dirichletLaplacian σ hU.1
  obtain ⟨δ, hδ, hδest⟩ := exists_c2HolderNorm_unitBall_le_of_small_principal hSchauder hd hσ hσ'
  refine ⟨δ, hδ, ?_⟩
  intro V b c hac hbc hcc ha hb hc hc₀ hEll f hfc hfn
  obtain ⟨i, lam, hlam, hlam₁, hEll⟩ := hEll
  let a := principalError V
  let b₀ (j : Fin d) (x : E d) := b x j
  let B := 1 + (∑ j, (c0HolderNorm σ U (b₀ j)).toReal) + (c0HolderNorm σ U c).toReal
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hba (j : Fin d) : c0HolderNorm σ U (b₀ j) ≤ ENNReal.ofReal B := by
    rw [← ENNReal.ofReal_toReal (hb j).ne]
    apply ENNReal.ofReal_le_ofReal
    have hsum : (c0HolderNorm σ U (b₀ j)).toReal ≤
        ∑ k : Fin d, (c0HolderNorm σ U (b₀ k)).toReal :=
      Finset.single_le_sum (f := fun k : Fin d => (c0HolderNorm σ U (b₀ k)).toReal)
        (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ j)
    change (c0HolderNorm σ U (b₀ j)).toReal ≤
      1 + (∑ k : Fin d, (c0HolderNorm σ U (b₀ k)).toReal) +
        (c0HolderNorm σ U c).toReal
    linarith [show 0 ≤ (c0HolderNorm σ U c).toReal from ENNReal.toReal_nonneg]
  have hca : c0HolderNorm σ U c ≤ ENNReal.ofReal B := by
    rw [← ENNReal.ofReal_toReal hc.ne]
    apply ENNReal.ofReal_le_ofReal
    have hsum : 0 ≤ ∑ k : Fin d, (c0HolderNorm σ U (b₀ k)).toReal :=
      Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
    change (c0HolderNorm σ U c).toReal ≤
      1 + (∑ k : Fin d, (c0HolderNorm σ U (b₀ k)).toReal) +
        (c0HolderNorm σ U c).toReal
    linarith
  have hbi (x : E d) (hx : x ∈ U) : |b x i| ≤ B := by
    have hfi : supNorm U (b₀ i) < ⊤ := le_self_add.trans_lt (hb i)
    have h := abs_le_supNorm_toReal hfi hx
    have hN := ENNReal.toReal_mono ENNReal.ofReal_ne_top (le_self_add.trans (hba i))
    rw [ENNReal.toReal_ofReal hB] at hN
    exact h.trans hN
  obtain ⟨P, hP⟩ := exists_dirichletPerturbation hσ hU.1
    (fun _ hε => exists_c0HolderNorm_lower_order_le_of_unitBall hσ hσ' hε)
    hac hbc hcc hδ.le hB ha hba hca
  obtain ⟨A, hA, hAest⟩ := hδest B hB
  have hcompact : IsCompact (closure U) :=
    isCompact_of_isClosed_isBounded isClosed_closure hU.2.2.1.closure
  have hR (x : E d) (hx : x ∈ closure U) : |x i| ≤ 1 := by
    rw [closure_radius_lt_one_eq_preimage_closedBall] at hx
    have hx' : ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin d))‖ ≤ 1 := by
      change ‖(EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin d)).symm x‖ ≤ 1
      simpa only [mem_preimage, mem_closedBall_zero_iff] using hx
    exact (abs_coord_le_radius x i).trans (by simpa only [radius_norm] using hx')
  obtain ⟨Q, hQ, hQest⟩ := exists_supNorm_le_of_linearEllipticOperator (ι := Fin d ⊕ ι)
    hU.1 hcompact i zero_le_one hlam hB hR
  let D : ℝ := 2 + d + (d : ℝ) ^ 2
  have hD : 0 < D := by dsimp [D]; positivity
  have hSurj : Function.Surjective (L + P) := by
    apply surjective_of_linear_homotopy L P hL (C := D * (A * (Q + 1) * 2)) (by positivity)
    intro t ht z
    let u : E d → ℝ := dirichletHolderValue (σ := σ) (S := U) (hS := hU.1) z
    let F : holderDataSubmodule σ U := (L + t • P) z
    let g : E d → ℝ := ambientValue (⇑F.1.1)
    have hg (x : U) : F.1.1 x = g x := (ambientValue_coe (⇑F.1.1) x).symm
    have hgN := c0HolderNorm_le_of_holderData F hg
    have hgf := hgN.trans_lt ENNReal.ofReal_lt_top
    have hgs : supNorm U g < ⊤ := le_self_add.trans_lt hgf
    have hs (x : U) : g x = laplacian u x + t * coordinateEllipticOperator a b₀ c u x := by
      rw [← hg x]
      change (L z).1.1 x + t * (P z).1.1 x = _
      rw [dirichletLaplacian_apply_val, hP]
    have hu : ContDiffOn ℝ 2 u U :=
      contDiffOn_dirichletHolderValue (σ := σ) (S := U) (hS := hU.1) z
    have hub := dirichletHolderValue_boundary (σ := σ) (S := U) (hS := hU.1) z
    have huc : ContinuousOn u (closure U) := hub.1
    have hu0 : ∀ x ∈ frontier U, u x = 0 := hub.2
    have hun : c2HolderNorm σ U u < ⊤ :=
      (c2HolderNorm_dirichletHolderValue_le (σ := σ) (S := U) (hS := hU.1) z).trans_lt
        ENNReal.ofReal_lt_top
    have hVs (x : E d) (hx : x ∈ U) : lam ≤ ∑ k, (homotopyDirections V t x k i) ^ 2 :=
      le_sum_sq_homotopyDirections V ht x i hlam₁ (hEll x hx)
    have hbs (x : E d) (hx : x ∈ U) : |(t • b) x i| ≤ B := by
      change |t * b x i| ≤ B
      rw [abs_mul, abs_of_nonneg ht.1]
      simpa only [one_mul] using mul_le_mul ht.2 (hbi x hx) (abs_nonneg _) zero_le_one
    have hcs (x : E d) (hx : x ∈ U) : 0 ≤ (t • c) x := mul_nonneg ht.1 (hc₀ x hx)
    have hEq (x : E d) (hx : x ∈ U) :
        linearEllipticOperator (homotopyDirections V t) (t • b) (t • c) u x = g x := by
      rw [linearEllipticOperator_homotopyDirections V ht, hs ⟨x, hx⟩]
    have hUsup := hQest hVs hbs hcs hu huc hu0 hEq hgs
    have hEst := hAest hu huc hu0 hun (fun i j => t • a i j) (fun i => t • b₀ i) (t • c)
      (fun i j => (c0HolderNorm_smul_le_of_Icc ht).trans (ha i j))
      (fun i => (c0HolderNorm_smul_le_of_Icc ht).trans (hba i))
      ((c0HolderNorm_smul_le_of_Icc ht).trans hca) (f := g) (by
        intro x hx
        rw [hs ⟨x, hx⟩]
        simp only [Pi.add_apply, coordinateEllipticOperator, Pi.smul_apply, smul_eq_mul,
          mul_assoc, ← Finset.mul_sum]
        ring)
    have huN : c2HolderNorm σ U u ≤ ENNReal.ofReal (A * (Q + 1) * 2 * ‖F‖) := by
      refine hEst.trans ((mul_le_mul' le_rfl (add_le_add
        (hUsup.trans (mul_le_mul' le_rfl (le_self_add.trans hgN))) hgN)).trans_eq ?_)
      have hplus : ENNReal.ofReal Q * ENNReal.ofReal (2 * ‖F‖) + ENNReal.ofReal (2 * ‖F‖) =
          ENNReal.ofReal (Q + 1) * ENNReal.ofReal (2 * ‖F‖) := by
        rw [ENNReal.ofReal_add hQ zero_le_one, ENNReal.ofReal_one, add_mul, one_mul]
      rw [hplus, ← ENNReal.ofReal_mul (by positivity : 0 ≤ Q + 1), ← ENNReal.ofReal_mul hA.le]
      congr 1
      ring
    obtain ⟨z', hz', hz'N⟩ := exists_dirichletHolder_of_c2HolderNorm_lt_top hσ.le hU.1 hu huc hu0 hun
    have he : z' = z := dirichletHolder_ext hz'
    rw [he] at hz'N
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top huN
    rw [ENNReal.toReal_ofReal (by positivity)] at h
    simpa only [D, mul_assoc] using hz'N.trans (mul_le_mul_of_nonneg_left h hD.le)
  obtain ⟨F, hF, _⟩ := exists_holderData_of_c0HolderNorm_lt_top hσ.le hfc hfn
  obtain ⟨z, hz⟩ := hSurj F
  obtain ⟨huc, hu0⟩ := dirichletHolderValue_boundary z
  refine ⟨dirichletHolderValue z, contDiffOn_dirichletHolderValue z, huc, hu0,
    (c2HolderNorm_dirichletHolderValue_le z).trans_lt ENNReal.ofReal_lt_top, ?_⟩
  intro x hx
  rw [← laplacian_add_coordinateEllipticOperator_principalError]
  have h := hF ⟨x, hx⟩
  rw [← hz] at h
  change (L z).1.1 ⟨x, hx⟩ + (P z).1.1 ⟨x, hx⟩ = f x at h
  rw [dirichletLaplacian_apply_val, hP] at h
  exact h

end LatticeProb.Analysis.Schauder
