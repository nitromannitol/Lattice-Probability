import LatticeProb.Analysis.Elliptic.CompactGraphChart
import LatticeProb.Analysis.Elliptic.CoordinateEllipticOperator
import LatticeProb.Analysis.Elliptic.DirichletChartCutoff
import LatticeProb.Analysis.Elliptic.FlattenedCoefficientOscillation
import LatticeProb.Analysis.Elliptic.FlattenedHolderCoefficients
import LatticeProb.Analysis.Elliptic.FrozenGraphDerivative
import LatticeProb.Analysis.Elliptic.HalfSpaceHolderPullback
import LatticeProb.Analysis.Elliptic.HolderBoundaryForcing
import LatticeProb.Analysis.Elliptic.HolderExtensionProved
import LatticeProb.Analysis.Schauder.PerturbedHalfSpaceSchauder

/-!
# The local Schauder estimate at a smooth boundary

The chart radius is chosen using only the frozen principal estimate. A
larger cutoff controls the first-order commutator of the smaller cutoff.
The interpolation coefficient can then be chosen as small as required
for the global estimate.
-/

namespace LatticeProb.Analysis.Schauder

open Set Metric Filter LatticeProb.Elliptic LatticeProb.Elliptic.HolderExtension
open LatticeProb.Elliptic.HolderExtension.PatchAssembly
open scoped ENNReal NNReal Topology

variable {d : ℕ}

set_option maxHeartbeats 400000 in
/-- The normalized local Dirichlet estimate near a boundary point, from
the constant-coefficient estimate on a half-space. -/
theorem exists_c2HolderNorm_boundary_ball_le {σ : ℝ} (hd : 2 ≤ d)
    (hσ : 0 < σ) (hσ' : σ < 1)
    (hmodel : ∃ C : ℝ, 0 < C ∧ ∀ (i : Fin d) (u : E d → ℝ),
      ContDiff ℝ 2 u → HasCompactSupport u → (∀ x, x i = 0 → u x = 0) →
      c2HolderNorm σ (halfSpace i) u ≤ ENNReal.ofReal C *
        (supNorm (halfSpace i) u + c0HolderNorm σ (halfSpace i) (laplacian u)))
    {U : Set (E d)} (hU : IsC2HolderDomain σ U) {p : E d} (hp : p ∈ frontier U)
    {M : ℝ} (hM : 0 ≤ M) :
    ∃ r : ℝ, 0 < r ∧ ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 ≤ C ∧
      ∀ {μ : ℝ} {f u : E d → ℝ}, μ ∈ Icc 0 M →
      c0HolderNorm σ (closure U) f < ⊤ → IsClassicalDirichletSolution U μ 1 f u →
      c2HolderNorm σ U u < ⊤ →
      c2HolderNorm σ (U ∩ ball p r) u ≤
        ENNReal.ofReal C * (supNorm U u + c0HolderNorm σ (closure U) f) +
          ENNReal.ofReal η * c2HolderNorm σ U u := by
  obtain ⟨n, s, g, ρ, hs, hρ, hg, hgn, hgi, _, hside⟩ := exists_boundary_flattening hσ hσ' hU hp
  let φ := flattenGraph n s g
  let ψ := unflattenGraph n s g
  let q := φ p
  let S := halfSpace n
  have hφ : ContDiff ℝ 2 φ := contDiff_iff_contDiffAt.mpr fun _ =>
    contDiffAt_flattenGraph n s hg.contDiffAt
  have hψ : ContDiff ℝ 2 ψ := contDiff_iff_contDiffAt.mpr fun _ =>
    contDiffAt_unflattenGraph n s hg.contDiffAt
  have hinv (x : E d) : ψ (φ x) = x := unflattenGraph_flattenGraph n s g hs hgi x
  have hinv' (y : E d) : φ (ψ y) = y := flattenGraph_unflattenGraph n s g hs hgi y
  let G := (c2HolderNorm σ univ g).toReal
  have hG : 0 ≤ G := ENNReal.toReal_nonneg
  have hgrad (j : Fin d) : |partialDeriv j g p| ≤ G :=
    (abs_le_supNorm_toReal ((partialDeriv_supNorm_le_c2HolderNorm j).trans_lt hgn) (mem_univ p)).trans
      (ENNReal.toReal_mono hgn.ne (partialDeriv_supNorm_le_c2HolderNorm j))
  obtain ⟨T, hT, hTn, hTn'⟩ := exists_frozenGraphDerivative n s hs
    (hg.differentiable (by norm_num) p) (hgi p) hG hgrad
  let K : ℝ≥0 := ⟨1 + d * G, by positivity⟩
  obtain ⟨δ, hδ, hpert⟩ := exists_c2HolderNorm_halfSpace_le_of_frozen_model hσ hσ' K hmodel
  obtain ⟨R₀, a, hR₀, ha⟩ := exists_frozenCoefficient_error_extension n s hg q hσ hσ' hδ
  have hψq : ball p ρ ∈ 𝓝 (ψ q) := by
    rw [show ψ q = p from hinv p]
    exact ball_mem_nhds _ hρ
  have hq : ψ ⁻¹' ball p ρ ∈ 𝓝 q :=
    hψ.continuous.continuousAt.preimage_mem_nhds hψq
  obtain ⟨R₁, hR₁, hgeom⟩ := Metric.mem_nhds_iff.mp hq
  let R := min R₀ R₁
  have hR : 0 < R := lt_min hR₀ hR₁
  have hRle₀ : R ≤ R₀ := min_le_left _ _
  have hRle₁ : R ≤ R₁ := min_le_right _ _
  obtain ⟨Ψ, L, hΨ, hΨL, hΨN, hΨeq⟩ := exists_compact_unflattenGraph hσ hσ' n s hg hgn q hR
  have hgeom' {y : E d} (hy : y ∈ ball q R) : ψ y ∈ ball p ρ :=
    hgeom (ball_subset_ball hRle₁ hy)
  have hinside (y : E d) (hy : y ∈ ball q R) (hy' : 0 < y n) : Ψ y ∈ U := by
    rw [hΨeq hy]
    apply (hside (ψ y) (hgeom' hy)).1.mpr
    change 0 < φ (ψ y) n
    rwa [hinv' y]
  have hboundary (y : E d) (hy : y ∈ ball q R) (hy' : y n = 0) : Ψ y ∈ frontier U := by
    rw [hΨeq hy]
    apply (hside (ψ y) (hgeom' hy)).2.2.mpr
    change φ (ψ y) n = 0
    rwa [hinv' y]
  obtain ⟨B, b, hB, hb⟩ := exists_flattenedDrift_holder_extension hσ.le n s hgn hΨL hΨeq
  let A (i j : Fin d) := ∑ k, T (Pi.single k 1) i * T (Pi.single k 1) j
  let a' (i j : Fin d) : E d → ℝ := (fun _ => A i j) - a i j
  have ha' (i j : Fin d) : c0HolderNorm σ S (a' i j) < ⊤ := by
    change c0HolderNorm σ S ((fun _ => A i j) - a i j) < ⊤
    refine (c0HolderNorm_sub_le _ _).trans_lt (ENNReal.add_lt_top.mpr ⟨?_, ?_⟩)
    · exact (c0HolderNorm_const_le _).trans_lt ENNReal.ofReal_lt_top
    · exact ((add_le_add (supNorm_mono (subset_univ S) _) (holderSeminorm_mono σ (subset_univ S) _)).trans
        (ha i j).2.1).trans_lt ENNReal.ofReal_lt_top
  have haeq (i j : Fin d) {y : E d} (hy : y ∈ ball q R) :
      a' i j y = flattenedLeadingCoefficient n s g i j y := by
    change A i j - a i j y = _
    rw [(ha i j).2.2 (ball_subset_ball hRle₀ hy)]
    have hA : A i j = flattenedLeadingCoefficient n s g i j q := by
      simp only [A, hT, flattenedLeadingCoefficient]
      change _ = ∑ l, graphDerivative n s g (ψ q) i l * graphDerivative n s g (ψ q) j l
      rw [show ψ q = p from hinv p]
    rw [← hA]
    ring
  have haδ (i j : Fin d) : c0HolderNorm σ S (a i j) ≤ ENNReal.ofReal δ :=
    (add_le_add (supNorm_mono (subset_univ S) _) (holderSeminorm_mono σ (subset_univ S) _)).trans
      (ha i j).2.1
  have hbB (j : Fin d) : c0HolderNorm σ S (b j) ≤ ENNReal.ofReal (B + M) :=
    ((add_le_add (supNorm_mono (subset_univ S) _) (holderSeminorm_mono σ (subset_univ S) _)).trans
      (hb j).1).trans (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right hM))
  have hbfin (j : Fin d) : c0HolderNorm σ S (b j) < ⊤ := (hbB j).trans_lt ENNReal.ofReal_lt_top
  have hbneg (j : Fin d) : c0HolderNorm σ S (-b j) ≤ ENNReal.ofReal (B + M) := by
    have h : -b j = (-1 : ℝ) • b j := by ext y; simp
    simpa only [h, c0HolderNorm_smul, abs_neg, abs_one, ENNReal.ofReal_one, one_mul] using hbB j
  obtain ⟨P, hP, hPest⟩ := hpert n (B + M) (add_nonneg hB hM)
  let χ : ContDiffBump q := ⟨R / 4, R / 2, by positivity, by linarith⟩
  let θ : ContDiffBump q := ⟨3 * R / 4, 7 * R / 8, by positivity, by linarith⟩
  have hχR : χ.rOut < R := by dsimp [χ]; linarith
  have hθR : θ.rOut < R := by dsimp [θ]; linarith
  have hχSupp : tsupport (χ : E d → ℝ) ⊆ ball q θ.rIn := by
    rw [χ.tsupport_eq]
    apply closedBall_subset_ball
    dsimp [χ, θ]
    linarith
  have hχSuppR : tsupport (χ : E d → ℝ) ⊆ ball q R := by
    rw [χ.tsupport_eq]
    exact closedBall_subset_ball hχR
  obtain ⟨r, hr, hregion⟩ := Metric.mem_nhds_iff.mp (inter_mem
    (ball_mem_nhds p hρ) (hφ.continuous.continuousAt.preimage_mem_nhds (ball_mem_nhds q χ.rIn_pos)))
  have hφcoords (j : Fin d) : c2HolderNorm σ (ball p ρ) (fun x => φ x j) < ⊤ :=
    c2HolderNorm_flattenGraph_coord_lt_top n s hg hgn isBounded_ball j
  have hφ₁ : ContDiffAt ℝ 1 φ p := hφ.contDiffAt.of_le (by norm_num)
  obtain ⟨Lφ, _, hφnear, hφLip⟩ := hφ₁.exists_lipschitzOnWith
  obtain ⟨r', hr', hsub'⟩ := Metric.mem_nhds_iff.mp hφnear
  let D := ball p (min ρ r')
  have hD : IsOpen D := isOpen_ball
  have hDconv : Convex ℝ D := convex_ball _ _
  have hDρ : D ⊆ ball p ρ := ball_subset_ball (min_le_left _ _)
  have hDnear : D ⊆ _ := (ball_subset_ball (min_le_right _ _)).trans hsub'
  obtain ⟨Q, hQ, hQest⟩ := exists_c2HolderNorm_comp_halfSpace_le hσ hσ' n hD hDconv
    hφ.contDiffOn (fun j => (c2HolderNorm_mono _ hDρ _).trans_lt (hφcoords j)) (hφLip.mono hDnear)
  let t := min r (min ρ r')
  have ht : 0 < t := lt_min hr (lt_min hρ hr')
  have htD : U ∩ ball p t ⊆ D := fun _ hx => ball_subset_ball (min_le_right _ _) hx.2
  have htφ (x : E d) (hx : x ∈ U ∩ ball p t) : φ x ∈ S ∩ ball q χ.rIn := by
    have h := hregion (ball_subset_ball (min_le_left _ _) hx.2)
    exact ⟨(hside x h.1).1.mp hx.1, h.2⟩
  obtain ⟨J, hJ, hext⟩ := gilbargTrudingerHolderExtension_holds d hd σ hσ hσ' U hU univ
    isOpen_univ (subset_univ _)
  obtain ⟨J', hJ', hcomp⟩ := c2HolderNorm_comp hσ hσ' univ univ isOpen_univ isOpen_univ
    convex_univ convex_univ Ψ hΨ.contDiffOn (mapsTo_univ _ _) hΨN L hΨL.lipschitzOnWith
  obtain ⟨_, _, hχC⟩ := HolderCutoffV2.c2HolderNorm_mul_cutoff hσ hσ' χ χ.contDiff χ.hasCompactSupport
  obtain ⟨Dθ, hDθ, hθC⟩ := HolderCutoffV2.c2HolderNorm_mul_cutoff hσ hσ' θ θ.contDiff θ.hasCompactSupport
  refine ⟨t, ht, ?_⟩
  intro η hη
  let Z := Dθ * (J' * J)
  let ε := η / ((Q * P) * Z)
  have hZ : 0 < Z := mul_pos hDθ (mul_pos hJ' hJ)
  have hε : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨C₀, hC₀, hforcing⟩ := exists_c0HolderNorm_localized_forcing_le n hσ hσ' hε
    a' b χ ha' hbfin χ.contDiff χ.hasCompactSupport
  let L₀ := max 1 ((‖(EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin d)).symm.toContinuousLinearMap‖ * L) ^ σ)
  have hL₀ : 0 ≤ L₀ := zero_le_one.trans (le_max_left _ _)
  let C := Q * P * (1 + C₀ * (1 + L₀))
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro μ f u hμ hf hu hun
  obtain ⟨u₁, hu₁, _, _, heq, hu₁N⟩ := hext u hu.1 hun
  have hu₁f := hu₁N.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hun)
  let v₀ := u₁ ∘ Ψ
  let v : E d → ℝ := (θ : E d → ℝ) * v₀
  let w : E d → ℝ := (χ : E d → ℝ) * v₀
  have hv₀ := hu₁.comp hΨ
  have hv₀N := (hcomp u₁ hu₁.contDiffOn hu₁f).2
  have hv₀f := hv₀N.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hu₁f)
  obtain ⟨hw, hwc, hwtrace, hwloc, hwM⟩ :=
    dirichlet_chart_cutoff n χ hχR hΨ hinside hboundary hu₁ heq hu.2.1 hu.2.2.1
  obtain ⟨hv, _, _, _, hvM⟩ :=
    dirichlet_chart_cutoff n θ hθR hΨ hinside hboundary hu₁ heq hu.2.1 hu.2.2.1
  have hwN : c2HolderNorm σ S w < ⊤ := ((c2HolderNorm_mono σ (subset_univ S) w).trans
    (hχC v₀ hv₀ hv₀f)).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hv₀f)
  have hvN : c2HolderNorm σ S v ≤ ENNReal.ofReal Z * c2HolderNorm σ U u := by
    have h := (c2HolderNorm_mono σ (subset_univ S) v).trans (hθC v₀ hv₀ hv₀f)
    refine h.trans ((mul_le_mul' le_rfl (hv₀N.trans (mul_le_mul' le_rfl hu₁N))).trans_eq ?_)
    dsimp only [Z]
    rw [ENNReal.ofReal_mul hDθ.le, ENNReal.ofReal_mul hJ'.le, mul_assoc, mul_assoc]
  have hvf := hvN.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hun)
  obtain ⟨f₁, _, hf₁eq, hf₁N⟩ := exists_c0HolderNorm_extension hσ hσ'.le hf
  let F : E d → ℝ := - (f₁ ∘ Ψ)
  have hF : c0HolderNorm σ S F ≤ ENNReal.ofReal L₀ * c0HolderNorm σ (closure U) f := by
    have hneg : F = (-1 : ℝ) • (f₁ ∘ Ψ) := by ext x; simp [F]
    rw [hneg, c0HolderNorm_smul, abs_neg, abs_one, ENNReal.ofReal_one, one_mul]
    exact (c0HolderNorm_comp_le_of_lipschitzOnWith hσ.le (hf₁N.trans_lt hf)
      (mapsTo_univ _ _) hΨL.lipschitzOnWith).trans (mul_le_mul' le_rfl hf₁N)
  let G₀ := (χ : E d → ℝ) * F +
    ((∑ j, cutoffDriftCoefficient a' χ j * partialDeriv j v) + cutoffValueCoefficient a' b χ * v)
  have hlarge (y : E d) (hy : y ∈ tsupport (χ : E d → ℝ)) : v =ᶠ[𝓝 y] v₀ := by
    filter_upwards [θ.eventuallyEq_one_of_mem_ball (hχSupp hy)] with z hz
    change θ z * v₀ z = v₀ z
    change θ z = (1 : ℝ) at hz
    rw [hz, one_mul]
  have hwv : w = (χ : E d → ℝ) * v := by
    funext y
    by_cases hy : y ∈ tsupport (χ : E d → ℝ)
    · change χ y * v₀ y = χ y * v y
      rw [(hlarge y hy).eq_of_nhds]
    · change χ y * v₀ y = χ y * v y
      rw [image_eq_zero_of_notMem_tsupport hy, zero_mul, zero_mul]
  have hLu : EqOn (coordinateEllipticOperator a' b (fun _ => μ) v₀) F
      (S ∩ tsupport (χ : E d → ℝ)) := by
    intro y hy
    have hyR := hχSuppR hy.2
    have hyU : ψ y ∈ U := by
      change unflattenGraph n s g y ∈ U
      rw [← hΨeq hyR]
      exact hinside y hyR hy.1
    have hfield : v₀ =ᶠ[𝓝 y] (u₁ ∘ ψ) := by
      filter_upwards [isOpen_ball.mem_nhds hyR] with z hz
      exact congrArg u₁ (hΨeq hz)
    have hsource := linearEllipticOperator_comp_unflattenGraph_eq_neg n s hs hg hgi hU.1 hu hu₁ heq hyU
    rw [linearEllipticOperator_eq_coordinate] at hsource
    rw [coordinateEllipticOperator_congr hfield]
    simp only [coordinateEllipticOperator, haeq _ _ hyR, (hb _).2 hyR]
    change _ = -(f₁ (Ψ y))
    rw [hΨeq hyR, hf₁eq (subset_closure hyU)]
    exact hsource
  have hwEq : EqOn (coordinateEllipticOperator a' b (fun _ => μ) w) G₀ S := by
    rw [hwv]
    have hh := coordinateEllipticOperator_localize a' b (fun _ => μ)
      (χ := (χ : E d → ℝ)) (u := v₀) (v := v) (f := F) χ.contDiff hv hlarge hLu
    simpa only [G₀, add_assoc] using hh
  have hfreeze : EqOn
      (fun y => ∑ i, ∑ j, A i j * secondPartial i j w y)
      (G₀ + (∑ i, ∑ j, a i j * secondPartial i j w) +
        ((∑ j, (-b j) * partialDeriv j w) + (fun _ => μ) * w)) S := by
    intro y hy
    change (∑ i, ∑ j, A i j * secondPartial i j w y) = _
    rw [frozenPrincipal_eq_coordinateEllipticOperator_add A a b (fun _ => μ) w y]
    change coordinateEllipticOperator a' b (fun _ => μ) w y + _ = _
    rw [hwEq hy]
    simp only [Pi.add_apply]
    ring
  have hmass : c0HolderNorm σ S (fun _ => μ) ≤ ENNReal.ofReal (B + M) :=
    (c0HolderNorm_const_le _).trans (ENNReal.ofReal_le_ofReal (by rw [abs_of_nonneg hμ.1]; linarith [hμ.2]))
  have hflat := hPest T hTn hTn' hw hwc hwtrace hwN a (fun j => -b j) _ haδ hbneg hmass hfreeze
  have hpull := hQest (hU.1.inter isOpen_ball) htD (fun x hx => (htφ x hx).1) hw.contDiffOn hwN
  have hclose : EqOn (w ∘ φ) u (U ∩ ball p t) := by
    intro x hx
    have hx' := htφ x hx
    have hxR := ball_subset_ball (χ.rIn_lt_rOut.trans hχR).le hx'.2
    have h := hwloc hx'
    change w (φ x) = u (Ψ (φ x)) at h
    rw [hΨeq hxR] at h
    change w (φ x) = u (ψ (φ x)) at h
    rw [hinv x] at h
    exact h
  rw [← c2HolderNorm_congr_on_open (hU.1.inter isOpen_ball) σ hclose]
  have hG₀ := hforcing (f := F) hv.contDiffOn hvf
  have hprod := hpull.trans (mul_le_mul' le_rfl
    (hflat.trans (mul_le_mul' le_rfl (add_le_add hwM
      (hG₀.trans (add_le_add (mul_le_mul' le_rfl (add_le_add hvM hF))
        (mul_le_mul' le_rfl hvN)))))))
  refine hprod.trans ?_
  let N₀ := supNorm U u + c0HolderNorm σ (closure U) f
  have hN₀ : supNorm U u ≤ N₀ := le_self_add
  have hF₀ : c0HolderNorm σ (closure U) f ≤ N₀ := le_add_self
  have hεZ : Q * (P * (ε * Z)) = η := by
    dsimp [ε]
    field_simp [hQ.ne', hP.ne', hZ.ne']
  calc
    _ ≤ ENNReal.ofReal Q * (ENNReal.ofReal P *
      (N₀ + (ENNReal.ofReal C₀ * (N₀ + ENNReal.ofReal L₀ * N₀) +
        ENNReal.ofReal ε * (ENNReal.ofReal Z * c2HolderNorm σ U u)))) := by
      gcongr
    _ = _ := by
      rw [mul_add, mul_add, mul_add, mul_add, mul_add]
      have hmain : ENNReal.ofReal C =
          ENNReal.ofReal Q * (ENNReal.ofReal P *
            (1 + ENNReal.ofReal C₀ * (1 + ENNReal.ofReal L₀))) := by
        dsimp [C]
        rw [ENNReal.ofReal_mul (mul_nonneg hQ.le hP.le), ENNReal.ofReal_mul hQ.le,
          ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_mul hC₀,
          ENNReal.ofReal_add zero_le_one hL₀, ENNReal.ofReal_one, mul_assoc]
      have herr : ENNReal.ofReal η =
          ENNReal.ofReal Q * (ENNReal.ofReal P * (ENNReal.ofReal ε * ENNReal.ofReal Z)) := by
        rw [← hεZ, ENNReal.ofReal_mul hQ.le, ENNReal.ofReal_mul hP.le, ENNReal.ofReal_mul hε.le]
      rw [hmain, herr]
      dsimp only [N₀] at *
      ring

end LatticeProb.Analysis.Schauder
