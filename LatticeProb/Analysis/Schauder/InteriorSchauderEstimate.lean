import LatticeProb.Analysis.Elliptic.CoordinateEllipticOperator
import LatticeProb.Analysis.Elliptic.HolderDataBounds
import LatticeProb.Analysis.Elliptic.HolderExtensionProved
import LatticeProb.Analysis.Elliptic.HolderNormExtension
import LatticeProb.Analysis.Schauder.WholeSpaceLaplacianEstimate

/-!
# The quantitative interior estimate for a Dirichlet solution

The whole-space compact-support estimate applies to a localized solution.
A larger cutoff controls the commutator with the small-parameter
interpolation bound.
-/

namespace LatticeProb.Analysis.Schauder

open Set Metric Filter LatticeProb.Elliptic LatticeProb.Elliptic.HolderExtension
open LatticeProb.Elliptic.HolderExtension.PatchAssembly
open scoped ENNReal Topology

variable {d : ℕ}

/-- The local interior estimate from whole-space lower-order interpolation. -/
theorem exists_c2HolderNorm_interior_ball_le {σ : ℝ} (hd : 2 ≤ d)
    (hσ : 0 < σ) (hσ' : σ < 1)
    (hinterp : ∀ ε > (0 : ℝ), ∀ B ≥ (0 : ℝ), ∃ C : ℝ, 0 ≤ C ∧
      ∀ (v : E d → ℝ) (b : Fin d → E d → ℝ) (c : E d → ℝ),
        ContDiff ℝ 2 v → c2HolderNorm σ univ v < ⊤ →
        (∀ j, c0HolderNorm σ univ (b j) ≤ ENNReal.ofReal B) →
        c0HolderNorm σ univ c ≤ ENNReal.ofReal B →
        c0HolderNorm σ univ ((∑ j, b j * partialDeriv j v) + c * v) ≤
          ENNReal.ofReal C * supNorm univ v + ENNReal.ofReal ε * c2HolderNorm σ univ v)
    {U : Set (E d)} (hU : IsC2HolderDomain σ U) {p : E d} (hp : p ∈ U)
    {M : ℝ} (hM : 0 ≤ M) :
    ∃ r : ℝ, 0 < r ∧ ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 ≤ C ∧
      ∀ {μ : ℝ} {f u : E d → ℝ}, μ ∈ Icc 0 M →
      c0HolderNorm σ (closure U) f < ⊤ → IsClassicalDirichletSolution U μ 1 f u →
      c2HolderNorm σ U u < ⊤ →
      c2HolderNorm σ (U ∩ ball p r) u ≤
        ENNReal.ofReal C * (supNorm U u + c0HolderNorm σ (closure U) f) +
          ENNReal.ofReal η * c2HolderNorm σ U u := by
  classical
  obtain ⟨R, hR, hRU⟩ := Metric.mem_nhds_iff.mp (hU.1.mem_nhds hp)
  let χ : ContDiffBump p := ⟨R / 4, R / 2, by positivity, by linarith⟩
  let θ : ContDiffBump p := ⟨3 * R / 4, 7 * R / 8, by positivity, by linarith⟩
  have hχθ : tsupport (χ : E d → ℝ) ⊆ ball p θ.rIn := by
    rw [χ.tsupport_eq]
    apply closedBall_subset_ball
    dsimp [χ, θ]
    linarith
  have hθU : tsupport (θ : E d → ℝ) ⊆ U := by
    rw [θ.tsupport_eq]
    exact (closedBall_subset_ball (by dsimp [θ]; linarith)).trans hRU
  have hχU : tsupport (χ : E d → ℝ) ⊆ U := by
    rw [χ.tsupport_eq]
    exact (closedBall_subset_ball (by dsimp [χ]; linarith)).trans hRU
  let a (i j : Fin d) (_ : E d) : ℝ := if i = j then 1 else 0
  have ha (i j : Fin d) : c0HolderNorm σ univ (a i j) < ⊤ :=
    (c0HolderNorm_const_le _).trans_lt ENNReal.ofReal_lt_top
  let b (_ : Fin d) (_ : E d) : ℝ := 0
  have hb (i : Fin d) : c0HolderNorm σ univ (b i) < ⊤ :=
    (c0HolderNorm_const_le _).trans_lt ENNReal.ofReal_lt_top
  have hOp (c v : E d → ℝ) (x : E d) :
      coordinateEllipticOperator a b c v x = laplacian v x - c x * v x := by
    simp [coordinateEllipticOperator, a, b, laplacian]
  let vDrift := cutoffDriftCoefficient a χ
  let vValue := cutoffValueCoefficient a b χ
  obtain ⟨B₀, hB₀, hBd, hBv⟩ := exists_c0HolderNorm_cutoffCoefficients_le (S := univ)
    hσ hσ' a b χ ha hb χ.contDiff χ.hasCompactSupport
  have hχn : c0HolderNorm σ univ (χ : E d → ℝ) < ⊤ :=
    c0HolderNorm_lt_top_of_contDiff_compactSupport hσ hσ' χ.contDiff χ.hasCompactSupport
  let L := (c0HolderNorm σ univ (χ : E d → ℝ)).toReal
  have hL : 0 ≤ L := ENNReal.toReal_nonneg
  let B := B₀ + M * L
  have hB : 0 ≤ B := add_nonneg hB₀ (mul_nonneg hM hL)
  have hBdrift (j : Fin d) : c0HolderNorm σ univ (vDrift j) ≤ ENNReal.ofReal B :=
    (hBd j).trans (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (mul_nonneg hM hL)))
  obtain ⟨J, hJ, hext⟩ := gilbargTrudingerHolderExtension_holds d hd σ hσ hσ' U hU univ
    isOpen_univ (subset_univ _)
  obtain ⟨D, hD, hDcut⟩ := HolderCutoffV2.c2HolderNorm_mul_cutoff hσ hσ' θ θ.contDiff θ.hasCompactSupport
  obtain ⟨P, hP, hPest⟩ := exists_c2HolderNorm_univ_le_of_compactSupport (d := d) hσ hσ'
  let Z := D * J
  have hZ : 0 < Z := mul_pos hD hJ
  refine ⟨χ.rIn, χ.rIn_pos, ?_⟩
  intro η hη
  let ε := η / (P * Z)
  have hε : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨A, hA, hAest⟩ := hinterp ε hε B hB
  let C := P * (1 + A + L)
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro μ f u hμ hf hu hun
  obtain ⟨u₁, hu₁, _, _, hu₁eq, hu₁N⟩ := hext u hu.1 hun
  have hu₁f := hu₁N.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hun)
  let v : E d → ℝ := (θ : E d → ℝ) * u₁
  let w : E d → ℝ := (χ : E d → ℝ) * u₁
  have hv : ContDiff ℝ 2 v := θ.contDiff.mul hu₁
  have hw : ContDiff ℝ 2 w := χ.contDiff.mul hu₁
  have hwc : HasCompactSupport w := χ.hasCompactSupport.mul_right
  have hvN : c2HolderNorm σ univ v ≤ ENNReal.ofReal Z * c2HolderNorm σ U u := by
    refine (hDcut u₁ hu₁ hu₁f).trans ?_
    rw [ENNReal.ofReal_mul hD.le, mul_assoc]
    exact mul_le_mul' le_rfl hu₁N
  have hvf := hvN.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hun)
  have hsup (β : ContDiffBump p) (hβ : tsupport (β : E d → ℝ) ⊆ U) :
      supNorm univ ((β : E d → ℝ) * u₁) ≤ supNorm U u := by
    refine iSup₂_le fun x _ => ?_
    by_cases hx : x ∈ U
    · change ENNReal.ofReal |β x * u₁ x| ≤ _
      rw [hu₁eq hx, abs_mul, abs_of_nonneg β.nonneg]
      exact (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left (abs_nonneg _) β.le_one)).trans
        (le_iSup_of_le _ (le_iSup_of_le hx le_rfl))
    · have hβx : β x = 0 := image_eq_zero_of_notMem_tsupport fun h => hx (hβ h)
      simp [Pi.mul_apply, hβx]
  have hwv : w = (χ : E d → ℝ) * v := by
    funext x
    change χ x * u₁ x = χ x * (θ x * u₁ x)
    by_cases hx : x ∈ tsupport (χ : E d → ℝ)
    · rw [θ.one_of_mem_closedBall (ball_subset_closedBall (hχθ hx)), one_mul]
    · rw [image_eq_zero_of_notMem_tsupport hx, zero_mul, zero_mul]
  have hlarge (x : E d) (hx : x ∈ tsupport (χ : E d → ℝ)) : v =ᶠ[𝓝 x] u₁ := by
    filter_upwards [θ.eventuallyEq_one_of_mem_ball (hχθ hx)] with y hy
    change θ y * u₁ y = u₁ y
    have hθy : θ y = 1 := hy
    rw [hθy, one_mul]
  obtain ⟨f₁, _, hf₁eq, hf₁N⟩ := exists_c0HolderNorm_extension hσ hσ'.le hf
  let F := - f₁
  have hF : c0HolderNorm σ univ F ≤ c0HolderNorm σ (closure U) f := by
    have he : F = (-1 : ℝ) • f₁ := by ext x; simp [F]
    simpa only [he, c0HolderNorm_smul, abs_neg, abs_one, ENNReal.ofReal_one, one_mul] using hf₁N
  have hLu : EqOn (coordinateEllipticOperator a b (fun _ => μ) u₁) F
      (univ ∩ tsupport (χ : E d → ℝ)) := by
    intro x hx
    have hxU := hχU hx.2
    have he : u₁ =ᶠ[𝓝 x] u := eventually_of_mem (hU.1.mem_nhds hxU) hu₁eq
    rw [coordinateEllipticOperator_congr he, hOp]
    change laplacian u x - μ * u x = -f₁ x
    rw [hf₁eq (subset_closure hxU)]
    linarith [hu.2.2.2 x hxU]
  let c : E d → ℝ := vValue + μ • (χ : E d → ℝ)
  have hc : c0HolderNorm σ univ c ≤ ENNReal.ofReal B := by
    refine (c0HolderNorm_add_le _ _).trans ?_
    rw [c0HolderNorm_smul, abs_of_nonneg hμ.1, ENNReal.ofReal_add hB₀ (mul_nonneg hM hL),
      ENNReal.ofReal_mul hM, ENNReal.ofReal_toReal hχn.ne]
    exact add_le_add hBv (mul_le_mul' (ENNReal.ofReal_le_ofReal hμ.2) le_rfl)
  have hΔ : laplacian w = (χ : E d → ℝ) * F +
      ((∑ j, vDrift j * partialDeriv j v) + c * v) := by
    funext x
    have he := coordinateEllipticOperator_localize a b (fun _ => μ) χ.contDiff hv hlarge hLu
      (mem_univ x)
    rw [← hwv, hOp] at he
    simp only [Pi.add_apply, Pi.mul_apply, c, Pi.smul_apply, smul_eq_mul] at he ⊢
    have hwx : w x = χ x * v x := congrFun hwv x
    change w x = χ x * v x at hwx
    rw [hwx] at he
    dsimp only [vValue, vDrift]
    linarith
  have hforcing := c0HolderNorm_add_le (σ := σ) (S := univ) ((χ : E d → ℝ) * F)
    ((∑ j, vDrift j * partialDeriv j v) + c * v)
  have hterm : c0HolderNorm σ univ ((χ : E d → ℝ) * F) ≤
      ENNReal.ofReal L * c0HolderNorm σ (closure U) f := by
    dsimp only [L]
    rw [ENNReal.ofReal_toReal hχn.ne]
    exact (c0HolderNorm_mul_le _ _).trans (mul_le_mul' le_rfl hF)
  have hlow := (hAest v vDrift c hv hvf hBdrift hc).trans
    (add_le_add (mul_le_mul' le_rfl (hsup θ hθU)) (mul_le_mul' le_rfl hvN))
  have heq : EqOn w u (U ∩ ball p χ.rIn) := by
    intro x hx
    change χ x * u₁ x = u x
    rw [χ.one_of_mem_closedBall (ball_subset_closedBall hx.2), one_mul, hu₁eq hx.1]
  rw [← c2HolderNorm_congr_on_open (hU.1.inter isOpen_ball) σ heq]
  refine (c2HolderNorm_mono σ (subset_univ _) w).trans ((hPest hw hwc).trans ?_)
  rw [hΔ]
  refine (mul_le_mul' le_rfl (add_le_add (hsup χ hχU) (hforcing.trans (add_le_add hterm hlow)))).trans ?_
  let N := supNorm U u + c0HolderNorm σ (closure U) f
  have hN₁ : supNorm U u ≤ N := le_self_add
  have hN₂ : c0HolderNorm σ (closure U) f ≤ N := le_add_self
  calc
    _ ≤ ENNReal.ofReal P * (N + (ENNReal.ofReal L * N +
        (ENNReal.ofReal A * N + ENNReal.ofReal ε * (ENNReal.ofReal Z * c2HolderNorm σ U u)))) := by gcongr
    _ = _ := by
      have hηeq : P * (ε * Z) = η := by
        dsimp [ε]
        field_simp [hP.ne', hZ.ne']
      have hCeq : ENNReal.ofReal C = ENNReal.ofReal P * (1 + ENNReal.ofReal A + ENNReal.ofReal L) := by
        dsimp [C]
        rw [ENNReal.ofReal_mul hP.le, ENNReal.ofReal_add (by positivity) hL,
          ENNReal.ofReal_add zero_le_one hA, ENNReal.ofReal_one]
      have hεeq : ENNReal.ofReal η = ENNReal.ofReal P * (ENNReal.ofReal ε * ENNReal.ofReal Z) := by
        rw [← hηeq, ENNReal.ofReal_mul hP.le, ENNReal.ofReal_mul hε.le]
      rw [hCeq, hεeq]
      change _ = _ * N + _
      ring

end LatticeProb.Analysis.Schauder
