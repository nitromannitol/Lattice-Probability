import LatticeProb.Analysis.Elliptic.CoordinateLaplacianTransport
import LatticeProb.Analysis.Schauder.RoundedBoundaryChart
import LatticeProb.Analysis.Schauder.UnitBallBoundaryRegularity

/-!
# Boundary regularity in rounded coordinates

Transport the normalized equation to the ball, where the leading
coefficient is a small perturbation of the identity. Pull the finite
Hölder norm back to a smaller physical neighborhood.
-/

namespace LatticeProb.Analysis.Schauder

open Set Filter Metric LatticeProb.Elliptic LatticeProb.Elliptic.HolderExtension
open LatticeProb.Euclidean.Lattice
open scoped ENNReal NNReal Topology ContDiff

variable {d : ℕ}
private abbrev Ball (d : ℕ) := {x : E d | radius x < 1}

set_option maxHeartbeats 400000 in
/-- Local Dirichlet regularity follows by rounding an aligned graph chart,
applying the ball estimate, and returning to the original coordinates. -/
theorem exists_c2HolderNorm_boundary_patch_lt_top_of_ball
    (hGT : LatticeProb.External.GilbargTrudingerSchauderEstimate)
    (hd : 2 ≤ d) {σ : ℝ} (hσ : 0 < σ) (hσ' : σ < 1)
    (hL : Function.Surjective (dirichletLaplacian σ (isC2HolderDomain_euclidean_unitBall (d := d) σ).1))
    {M : ℝ} (hM : 0 ≤ M)
    (hcut : ∀ (p : E d) {r : ℝ}, 0 < r → r ≤ 1 → ∃ χ : E d → ℝ, ContDiff ℝ ∞ χ ∧
      tsupport χ ⊆ closedBall p (r / 2) ∧ (∀ x ∈ ball p (r / 4), χ x = 1) ∧
      (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧ c0HolderNorm σ univ χ ≤ ENNReal.ofReal (M * r⁻¹ ^ 3) ∧
      (∀ i, c0HolderNorm σ univ (partialDeriv i χ) ≤ ENNReal.ofReal (M * r⁻¹ ^ 3)) ∧
      (∀ i j, c0HolderNorm σ univ (secondPartial i j χ) ≤ ENNReal.ofReal (M * r⁻¹ ^ 3)))
    (hround : ∀ (i : Fin d) (ε : ℝ), 0 < ε → ∃ (g : E d → ℝ) (ρ : ℝ),
      0 < ρ ∧ ContDiff ℝ ∞ g ∧ g 0 = 0 ∧
      (∀ x t, g (Function.update x i t) = g x) ∧
      (∀ z, radius (z - Pi.single i 1) < 1 → 0 < flattenGraph i 1 g z i) ∧
      (∀ z, radius (z - Pi.single i 1) ≤ 1 → 0 ≤ flattenGraph i 1 g z i) ∧
      (∀ z, radius (z - Pi.single i 1) = 1 → ‖z‖ < ρ → flattenGraph i 1 g z i = 0) ∧
      (∀ z, ‖z‖ < ρ → (radius (z - Pi.single i 1) < 1 ↔ 0 < flattenGraph i 1 g z i)) ∧
      ∀ j, c0HolderNorm σ univ (partialDeriv j g) ≤ ENNReal.ofReal ε)
    {U : Set (E d)} (hU : IsC2HolderDomain σ U) {μ : ℝ} (hμ : 0 ≤ μ)
    {f u : E d → ℝ} (hf : c0HolderNorm σ (closure U) f < ⊤)
    (hu : IsClassicalDirichletSolution U μ 1 f u) {p : E d} (hp : p ∈ frontier U) :
    ∃ r : ℝ, 0 < r ∧ c2HolderNorm σ (U ∩ ball p r) u < ⊤ := by
  let S := Ball d
  have hS : IsOpen S := (isC2HolderDomain_euclidean_unitBall σ).1
  obtain ⟨δ, hδ, hball⟩ := exists_unitBall_boundary_regularity_of_small_principal
    (ι := Fin d) hGT hd hσ hσ' hL hM hcut
  obtain ⟨q, R₀, ρ, r, Φ, Ψ, L, hR₀, hρ, hr, hΦ, hΨ, hΦp, hq, hInv, hInv',
    hΦS, hΨU, hΨcl, hΨbd, hLψ, hΦn, hV, hb⟩ :=
      exists_rounded_boundary_chart hσ hσ' hδ hU hp hround
  let v := u ∘ Ψ
  let V₀ (y : E d) (l j : Fin d) := partialDeriv l (fun x => Φ x j) (Ψ y)
  let b₀ (y : E d) (j : Fin d) := laplacian (fun x => Φ x j) (Ψ y)
  let V (y : E d) (l : Fin d) := r • V₀ y l
  let b := (r ^ 2 : ℝ) • b₀
  let c : E d → ℝ := fun _ => r ^ 2 * μ
  let F := (-(r ^ 2) : ℝ) • (f ∘ Ψ)
  have hv : ContDiffOn ℝ 2 v S := hu.1.comp hΨ.contDiffOn hΨU
  have hvc : ContinuousOn v (closure S) := hu.2.1.comp hΨ.continuous.continuousOn hΨcl
  have hv₀ : ∀ y ∈ frontier S ∩ ball q ρ, v y = 0 := fun y hy => hu.2.2.1 (Ψ y) (hΨbd hy)
  have hF : c0HolderNorm σ S F < ⊤ := by
    have he := c0HolderNorm_comp_le_of_lipschitzOnWith hσ.le hf
      (fun _ hy => hΨcl (subset_closure hy)) hLψ
    have hFn := he.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf)
    change c0HolderNorm σ S ((-(r ^ 2) : ℝ) • (f ∘ Ψ)) < ⊤
    rw [c0HolderNorm_smul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hFn
  have hEq : EqOn (linearEllipticOperator V b c v) F S := by
    intro y hy
    let x := Ψ y
    have hxU : x ∈ U := hΨU hy
    have hyx : Φ x = y := hInv' y
    have hxy : Ψ (Φ x) = x := hInv x
    let P := Φ ⁻¹' S
    have hP : IsOpen P := hS.preimage hΦ.continuous
    have hxP : x ∈ P := by change Φ x ∈ S; rwa [hyx]
    have hcomp : v ∘ Φ = u := funext fun z => congrArg u (hInv z)
    have h := laplacian_comp_eq_linearEllipticOperator hP hS hΦ.contDiffOn hv
      (fun _ hz => hz) hxP hxy
    change laplacian (v ∘ Φ) x = linearEllipticOperator V₀ b₀ 0 v (Φ x) at h
    rw [hcomp, hyx] at h
    have hμu := hu.2.2.2 x hxU
    simp only [one_mul] at hμu
    change linearEllipticOperator (fun y l => r • V₀ y l) ((r ^ 2) • b₀)
      ((r ^ 2) • fun _ => μ) v y = -(r ^ 2) * f x
    rw [linearEllipticOperator_scale_directions, linearEllipticOperator_eq_sub_mass, ← h]
    change r ^ 2 * (laplacian u x - μ * u x) = -(r ^ 2) * f x
    rw [show laplacian u x - μ * u x = -f x by linarith]
    ring
  have hc : c0HolderNorm σ S c < ⊤ := (c0HolderNorm_const_le _).trans_lt ENNReal.ofReal_lt_top
  obtain ⟨s, hs, hsN⟩ := hball (V := V) (b := b) (c := c) (f := F) (v := v)
    hV hb hc (fun _ _ => mul_nonneg (sq_nonneg r) hμ) hF hv hvc hEq q hq ρ hρ hv₀
  have hmem : Φ ⁻¹' ball q s ∈ 𝓝 p :=
    hΦ.continuous.continuousAt.preimage_mem_nhds (by rw [hΦp]; exact ball_mem_nhds _ hs)
  obtain ⟨R₁, hR₁, hΦs⟩ := Metric.mem_nhds_iff.mp hmem
  let R := min R₀ R₁
  have hR : 0 < R := lt_min hR₀ hR₁
  let T := U ∩ ball p R
  have hT : IsOpen T := hU.1.inter isOpen_ball
  let G := S ∩ ball q s
  have hG : IsOpen G := hS.inter isOpen_ball
  have hmap : MapsTo Φ T G := by
    intro x hx
    exact ⟨hΦS ⟨hx.1, ball_subset_ball (min_le_left _ _) hx.2⟩,
      hΦs (ball_subset_ball (min_le_right _ _) hx.2)⟩
  obtain ⟨K, hK⟩ := exists_lipschitzOnWith_ball_of_contDiff (hΦ.of_le (by norm_num)) p R
  have h := c2HolderNorm_comp_patch_lt_top hσ hσ' hT isOpen_ball hG inter_subset_right
    (convex_ball p R) (convex_radius_lt_one.inter (convex_ball q s))
    hΦ.contDiffOn hmap (hΦn p R) hK (hv.mono inter_subset_left) hsN
  have huEq : u = v ∘ Φ := funext fun x => (congrArg u (hInv x)).symm
  exact ⟨R, hR, by rw [huEq]; exact h⟩

end LatticeProb.Analysis.Schauder
