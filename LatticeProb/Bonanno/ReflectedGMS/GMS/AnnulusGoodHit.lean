import LatticeProb.Bonanno.ReflectedGMS.GMS.SquareRadiusChoice
import LatticeProb.Bonanno.ReflectedGMS.GMS.CappedHitBound
import LatticeProb.Bonanno.ReflectedGMS.GMS.NetworkHarmonicExtension
import LatticeProb.Bonanno.ReflectedGMS.GMS.DirichletRampEnergy

/-!
# Hitting a good cell before a macroscopic displacement

Fix a point `z`, a scale `a > 0` and `ρ(x) = max(|x₀ - z₀|, |x₁ - z₁|)`. With a chosen point
`p(H)` in each cell, let `A₀` be the good cells with `ρ(p(H)) ≤ a/2` and `A₁` the cells with
`ρ(p(H)) ≥ a`. The harmonic extension `u` of the indicator of `A₁` off `A₀ ∪ A₁` is the probability
of visiting `A₁` before `A₀`. By the Dirichlet principle its energy is at most that of the ramp
`max(0, min(1, 2ρ(p(H))/a - 1))`, hence at most `16 C` when `Σ d_H² π(H) ≤ C a²` over the cells
near `Q_{2a}`. Among the `J` disjoint sets of cells meeting the square annuli
`a 8^{-i} ≤ ρ ≤ 2 a 8^{-i}`, `1 ≤ i ≤ J`, one carries energy at most `16 C / J`. In that annulus
some perimeter `{ρ = s}` meets a good cell and carries variation `< t` of `u` once
`16 C ≤ t √J`; then `u < t` on every perimeter cell, and the walk from any cell containing `z`
visits `A₁` before `A₀` with probability at most `t`.

This is the step "Take `J` square annuli `r_i ≤ ρ ≤ 2r_i` for `r_i = a 8^{-i}` ... This proves
uniform hitting of a good cell while the initial path stays in `Q_a`" of the written proof of the
uniform-start step of GMS Theorem 3.10 (arXiv:1807.07515; "Uniform starting points for the GMS
invariance principle", section "From area fraction to all graph starts"), with the energy bound
(2) from the Dirichlet principle and the ramp competitor.

## Main results

* `exists_energyOn_le_div`: pigeonhole for the energy over disjoint sets of vertices.
* `CellConfig.le_of_mem_boundaryCells`: the bound on the perimeter cells.
* `CellConfig.chainLaw_hitEvent_le_of_annuli`: the hitting bound.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

namespace ReflectedGMS.GMS

open LatticeProb LatticeProb.Network MatedCRTHarmonic.Markov MatedCRTHarmonic.HarmonicInfinity

/-! ### The radii `a 8^{-i}` -/

theorem div_eight_pow_pos {a : ℝ} (ha : 0 < a) (i : ℕ) : 0 < a / 8 ^ i :=
  div_pos ha (by positivity)

theorem div_eight_pow_le_of_le {a : ℝ} (ha : 0 ≤ a) {i j : ℕ} (h : i ≤ j) :
    a / 8 ^ j ≤ a / 8 ^ i :=
  div_le_div_of_nonneg_left ha (by positivity) (pow_le_pow_right₀ (by norm_num) h)

theorem div_eight_pow_mul_eight_le {a : ℝ} (ha : 0 ≤ a) {i j : ℕ} (h : i < j) :
    a / 8 ^ j * 8 ≤ a / 8 ^ i := by
  calc a / 8 ^ j * 8 ≤ a / 8 ^ (i + 1) * 8 :=
        mul_le_mul_of_nonneg_right (div_eight_pow_le_of_le ha h) (by norm_num)
    _ = a / 8 ^ i := by
        rw [pow_succ, div_mul_eq_div_div, div_mul_cancel₀ _ (by norm_num : (8 : ℝ) ≠ 0)]

/-! ### Pigeonhole for the energy -/

section Network

variable {V : Type*} {G : SimpleGraph V} [G.LocallyFinite] {c : V → V → ℝ}

/-- Pairwise disjoint subsets of `S` carry together at most the energy on `S`. -/
theorem sum_energyOn_le_of_pairwiseDisjoint (hc : IsCond G c) {ι : Type*} (s : Finset ι)
    (T : ι → Finset V) (hdisj : (s : Set ι).PairwiseDisjoint T) {S : Finset V}
    (hTS : ∀ i ∈ s, T i ⊆ S) (f : V → ℝ) :
    ∑ i ∈ s, energyOn G c (T i) f ≤ energyOn G c S f := by
  classical
  calc ∑ i ∈ s, energyOn G c (T i) f = energyOn G c (s.biUnion T) f := by
        simp only [energyOn_eq_sum]
        rw [Finset.sum_biUnion hdisj]
    _ ≤ energyOn G c S f := energyOn_mono_set hc (Finset.biUnion_subset.2 hTS) f

/-- **Pigeonhole for the energy.** Among pairwise disjoint subsets `T i`, `i ∈ s`, of `S`, one
carries at most the fraction `1 / #s` of the energy on `S`. -/
theorem exists_energyOn_le_div (hc : IsCond G c) {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (T : ι → Finset V) (hdisj : (s : Set ι).PairwiseDisjoint T) {S : Finset V}
    (hTS : ∀ i ∈ s, T i ⊆ S) (f : V → ℝ) :
    ∃ i ∈ s, energyOn G c (T i) f ≤ energyOn G c S f / s.card := by
  have hcard : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
  have h : (s.card : ℝ) * (energyOn G c S f / s.card) = energyOn G c S f := by
    rw [mul_div_assoc', mul_div_cancel_left₀ _ hcard.ne']
  have hsum : ∑ i ∈ s, energyOn G c (T i) f ≤ ∑ _i ∈ s, energyOn G c S f / s.card := by
    rw [Finset.sum_const, nsmul_eq_mul, h]
    exact sum_energyOn_le_of_pairwiseDisjoint hc s T hdisj hTS f
  exact Finset.exists_le_of_sum_le hs hsum

end Network

namespace CellConfig

variable {H : CellConfig}

open scoped Classical in
/-- **The perimeter cells.** If the variation of `u` over the edges between cells meeting the
boundary `{ρ = s}` of the square `Q_s` is `< t`, these cells lie in `T`, and `u = 0` at one of
them, then `u ≤ t` at all of them (they induce a connected subgraph). -/
theorem le_of_mem_boundaryCells (hH : H.IsCellConfiguration) (hL : H.LineConnected) (z : Plane) {s t : ℝ} (hs : 0 < s) (u : H.cells → ℝ)
    (T : Finset H.cells) (hT : ∀ K ∈ H.boundaryCells z s, K ∈ T)
    (hV : edgeVariation H.graph (T.filter fun K => K ∈ H.boundaryCells z s) u < t)
    {K₀ : H.cells} (hK₀ : K₀ ∈ H.boundaryCells z s) (hu₀ : u K₀ = 0)
    {K : H.cells} (hK : K ∈ H.boundaryCells z s) : u K ≤ t := by
  obtain ⟨w, hw⟩ := exists_walk_boundaryCells hH hL z hs hK hK₀
  have h := abs_sub_le_edgeVariation_of_walk u (T.filter fun K => K ∈ H.boundaryCells z s) w
    fun y hy => Finset.mem_filter.2 ⟨hT y (hw y hy), hw y hy⟩
  rw [hu₀, sub_zero] at h
  exact (le_abs_self _).trans (h.trans hV.le)

open scoped Classical in
/-- **Hitting a good cell before a macroscopic displacement.** Let `S` contain the cells meeting
`Q_{2a} = {ρ ≤ 2a}`, let `len H` bound the distances inside each cell, `< a 8^{-J} / 2` on `S`,
with `Σ_{H ∈ S} len_H² π(H) ≤ C a²` and, for the cells `T_i ⊆ S` meeting the annulus
`r_i ≤ ρ ≤ 2 r_i`, `r_i = a 8^{-i}`, `Σ_{H ∈ T_i} Σ_{H' ∼ H} len_H² / c(H, H') ≤ C r_i²`
(`1 ≤ i ≤ J`). Let the points of `Q_{a/4}` off a set of area `< r_J²` lie in good cells, and let
`16 C ≤ t √J`. Then from any cell containing `z` the simple random walk on the cells visits
`A₀ ∪ A₁` and first does so in `A₁` with probability at most `t`, where `A₀` are the good cells
with `ρ(p(H)) ≤ a/2` and `A₁` the cells with `ρ(p(H)) ≥ a`. -/
theorem chainLaw_hitEvent_le_of_annuli [Countable H.cells] [H.graph.LocallyFinite]
    (hH : H.IsCellConfiguration) (hL : H.LineConnected) (z : Plane) {a : ℝ} (ha : 0 < a)
    (p : H.cells → Plane) (hp : ∀ K : H.cells, p K ∈ ((K : Cell) : Set Plane))
    {len : H.cells → ℝ} (hlen0 : ∀ K, 0 ≤ len K)
    (hlen : ∀ K : H.cells, ∀ x ∈ ((K : Cell) : Set Plane), ∀ y ∈ ((K : Cell) : Set Plane),
      dist x y ≤ len K)
    (S : Finset H.cells)
    (hS : ∀ K : H.cells, ∀ x ∈ ((K : Cell) : Set Plane), boxRadius z x ≤ 2 * a → K ∈ S)
    {J : ℕ} (hJ : 0 < J) (hmesh : ∀ K ∈ S, len K < a / 8 ^ J / 2) {C : ℝ} (hC : 0 ≤ C)
    (hS1 : ∑ K ∈ S, len K ^ 2 * weight H.graph (cellCond H) K ≤ C * a ^ 2)
    (hT1 : ∀ i ∈ Finset.Icc 1 J,
      ∑ K ∈ S.filter (fun K : H.cells => ∃ x ∈ ((K : Cell) : Set Plane),
          a / 8 ^ i ≤ boxRadius z x ∧ boxRadius z x ≤ 2 * (a / 8 ^ i)),
        ∑ K' ∈ H.graph.neighborFinset K, len K ^ 2 / cellCond H K K' ≤ C * (a / 8 ^ i) ^ 2)
    (good : H.cells → Prop) (Bad : Set Plane)
    (hBad : volume Bad < ENNReal.ofReal ((a / 8 ^ J) ^ 2))
    (hgood : ∀ x : Plane, boxRadius z x ≤ a / 4 → x ∉ Bad →
      ∃ K : H.cells, x ∈ ((K : Cell) : Set Plane) ∧ good K)
    {t : ℝ} (ht : 0 < t) (hCt : 16 * C ≤ t * Real.sqrt J)
    {K : H.cells} (hK : z ∈ ((K : Cell) : Set Plane)) :
    @chainLaw _ _ (CellConfigSRW.kernel H) (CellConfigSRW.isMarkovKernel_kernel H hH) K
      (hitEvent ({K' | good K' ∧ boxRadius z (p K') ≤ a / 2} ∪ {K' | a ≤ boxRadius z (p K')})
        {K' | a ≤ boxRadius z (p K')}) ≤ ENNReal.ofReal t := by
  have hc := isCond_graph H hH
  -- the radii
  have hrJ8 : a / 8 ^ J ≤ a / 8 := by
    have h := div_eight_pow_le_of_le ha.le (show 1 ≤ J from hJ)
    rwa [pow_one] at h
  have hrJpos := div_eight_pow_pos ha J
  have hlenS : ∀ K' ∈ S, len K' < a / 16 := fun K' hK' => by
    have := hmesh K' hK'
    linarith
  -- distances inside a cell
  have hρlen : ∀ (K' : H.cells) (x y : Plane), x ∈ ((K' : Cell) : Set Plane) →
      y ∈ ((K' : Cell) : Set Plane) → boxRadius z x ≤ boxRadius z y + len K' := by
    intro K' x y hx hy
    have h1 := abs_boxRadius_sub_le z x y
    have h2 := hlen K' x hx y hy
    linarith [le_abs_self (boxRadius z x - boxRadius z y)]
  -- neighbours of cells with `ρ(p) < a` in `S` lie in `S`
  have hnbr : ∀ K₁ ∈ S, ∀ K₂, H.graph.Adj K₁ K₂ → boxRadius z (p K₁) < a → K₂ ∈ S := by
    intro K₁ hK₁ K₂ hadj hρ
    obtain ⟨w, hw₁, hw₂⟩ := hH.adj_inter K₁.1 K₂.1 hadj.2.1
    refine hS K₂ w hw₂ ?_
    have := hρlen K₁ w (p K₁) hw₁ (hp K₁)
    have := hlenS K₁ hK₁
    linarith
  -- the boundary values and the free cells
  let b : H.cells → ℝ := fun K' => if a ≤ boxRadius z (p K') then 1 else 0
  let F : Finset H.cells := S.filter fun K' =>
    K' ∉ ({K' | good K' ∧ boxRadius z (p K') ≤ a / 2} ∪ {K' | a ≤ boxRadius z (p K')})
  have hmemF : ∀ K', K' ∈ F ↔
      K' ∉ ({K' | good K' ∧ boxRadius z (p K') ≤ a / 2} ∪ {K' | a ≤ boxRadius z (p K')}) := by
    intro K'
    refine ⟨fun h => (Finset.mem_filter.1 h).2, fun h => Finset.mem_filter.2 ⟨?_, h⟩⟩
    have hlt : boxRadius z (p K') < a := lt_of_not_ge fun h' => h (Or.inr h')
    exact hS K' (p K') (hp K') (by linarith)
  have hb : ∀ x ∈ F, b x = 0 := by
    intro x hx
    have hlt : ¬ a ≤ boxRadius z (p x) := fun h' => (hmemF x).1 hx (Or.inr h')
    simp [b, hlt]
  have hb0 : ∀ x, 0 ≤ b x := fun x => by
    by_cases h : a ≤ boxRadius z (p x) <;> simp [b, h]
  let u : H.cells → ℝ := harmonicExtension hc F b
  have hu_off : ∀ K', K' ∉ F → u K' = b K' := fun K' hK' =>
    harmonicExtension_eq_of_notMem hc F b hK'
  have hu0 : ∀ K', 0 ≤ u K' := fun K' => harmonicExtension_nonneg hc hb0 K'
  -- the energy bound (2)
  have hFS : F ⊆ S := Finset.filter_subset _ _
  have hρF : ∀ K' ∈ F, boxRadius z (p K') < a := fun K' hK' =>
    lt_of_not_ge fun h' => (hmemF K').1 hK' (Or.inr h')
  have hφ : ∀ x, x ∉ F → dirichletRamp a (boxRadius z (p x)) = b x := by
    intro x hx
    have hx' : x ∈ ({K' | good K' ∧ boxRadius z (p K') ≤ a / 2} ∪
        {K' | a ≤ boxRadius z (p K')}) := by
      by_contra h
      exact hx ((hmemF x).2 h)
    by_cases h1 : a ≤ boxRadius z (p x)
    · rw [dirichletRamp_eq_one ha h1]
      simp [b, h1]
    · have h0 : boxRadius z (p x) ≤ a / 2 := by
        rcases hx' with h | h
        · exact h.2
        · exact absurd h h1
      rw [dirichletRamp_eq_zero ha h0]
      simp [b, h1]
  have hρadj : ∀ x y, H.graph.Adj x y →
      |boxRadius z (p x) - boxRadius z (p y)| ≤ len x + len y := by
    intro x y hadj
    obtain ⟨w, hwx, hwy⟩ := hH.adj_inter x.1 y.1 hadj.2.1
    have h1 := abs_boxRadius_sub_le z (p x) (p y)
    have h2 := dist_triangle (p x) w (p y)
    have h3 := hlen x (p x) (hp x) w hwx
    have h4 := hlen y w hwy (p y) (hp y)
    linarith
  have hTS : ∀ x ∈ S, ∀ y, H.graph.Adj x y →
      (boxRadius z (p x) < a ∨ boxRadius z (p y) < a) → x ∈ S ∧ y ∈ S := by
    intro x hx y hadj hxy
    refine ⟨hx, ?_⟩
    rcases hxy with h | h
    · exact hnbr x hx y hadj h
    · exact hS y (p y) (hp y) (by linarith)
  have hES : energyOn H.graph (cellCond H) S u ≤ 16 * C := by
    calc energyOn H.graph (cellCond H) S u
        ≤ energyOn H.graph (cellCond H) S (fun x => dirichletRamp a (boxRadius z (p x))) :=
          energyOn_harmonicExtension_le hc hb S hFS
            (fun x hx y hadj => hnbr x (hFS hx) y hadj (hρF x hx)) _ hφ
      _ ≤ 16 / a ^ 2 * ∑ x ∈ S, len x ^ 2 * weight H.graph (cellCond H) x :=
          energyOn_dirichletRamp_le hc S ha (fun x => boxRadius z (p x)) len hρadj S hTS
      _ ≤ 16 / a ^ 2 * (C * a ^ 2) := mul_le_mul_of_nonneg_left hS1 (by positivity)
      _ = 16 * C := by
          rw [mul_comm C, ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero 2 ha.ne')]
  -- the annuli
  obtain ⟨T, hTdef⟩ : ∃ T : ℕ → Finset H.cells, ∀ i : ℕ, T i = S.filter (fun K : H.cells =>
      ∃ x ∈ ((K : Cell) : Set Plane), a / 8 ^ i ≤ boxRadius z x ∧
        boxRadius z x ≤ 2 * (a / 8 ^ i)) :=
    ⟨_, fun _ => rfl⟩
  have hmemT : ∀ (i : ℕ) (K' : H.cells), K' ∈ T i ↔ K' ∈ S ∧ ∃ x ∈ ((K' : Cell) : Set Plane),
      a / 8 ^ i ≤ boxRadius z x ∧ boxRadius z x ≤ 2 * (a / 8 ^ i) := fun i K' => by
    rw [hTdef, Finset.mem_filter]
  have hTsub : ∀ i ∈ Finset.Icc 1 J, T i ⊆ S := fun i _ K' hK' => ((hmemT i K').1 hK').1
  have hdisj_lt : ∀ i j, i < j → j ≤ J → ∀ K', K' ∈ T i → K' ∈ T j → False := by
    intro i j hij hjJ K' hi hj
    obtain ⟨hK'S, x, hx, hx1, -⟩ := (hmemT i K').1 hi
    obtain ⟨-, y, hy, -, hy2⟩ := (hmemT j K').1 hj
    have h8 := div_eight_pow_mul_eight_le ha.le hij
    have hJj := div_eight_pow_le_of_le ha.le hjJ
    have hxy := hρlen K' x y hx hy
    have hm := hmesh K' hK'S
    linarith
  have hdisj : ((Finset.Icc 1 J : Finset ℕ) : Set ℕ).PairwiseDisjoint T := by
    intro i hi j hj hij
    show Disjoint (T i) (T j)
    refine Finset.disjoint_left.2 fun K' hKi hKj => ?_
    have hiJ := (Finset.mem_Icc.1 (Finset.mem_coe.1 hi)).2
    have hjJ := (Finset.mem_Icc.1 (Finset.mem_coe.1 hj)).2
    rcases lt_or_gt_of_ne hij with h | h
    · exact hdisj_lt i j h hjJ K' hKi hKj
    · exact hdisj_lt j i h hiJ K' hKj hKi
  have hne : (Finset.Icc 1 J).Nonempty := ⟨1, Finset.mem_Icc.2 ⟨le_rfl, Nat.succ_le_of_lt hJ⟩⟩
  obtain ⟨i, hi, hEi⟩ := exists_energyOn_le_div hc (Finset.Icc 1 J) hne T hdisj hTsub u
  have hcard : ((Finset.Icc 1 J).card : ℝ) = J := by simp
  rw [hcard] at hEi
  have hJpos : (0 : ℝ) < J := by exact_mod_cast hJ
  have hi1 := (Finset.mem_Icc.1 hi).1
  have hiJ := (Finset.mem_Icc.1 hi).2
  have hrpos := div_eight_pow_pos ha i
  have hri8 : a / 8 ^ i ≤ a / 8 := by
    have h := div_eight_pow_le_of_le ha.le hi1
    rwa [pow_one] at h
  have hrJi := div_eight_pow_le_of_le ha.le hiJ
  -- the radius choice
  have hE : energyOn H.graph (cellCond H) (T i) u ≤ 16 * C / J :=
    hEi.trans (div_le_div_of_nonneg_right hES hJpos.le)
  have hM : ∑ K ∈ T i, ∑ K' ∈ H.graph.neighborFinset K, len K ^ 2 / cellCond H K K' ≤
      C * (a / 8 ^ i) ^ 2 := by
    rw [hTdef]
    exact hT1 i hi
  have hsq : (16 * C) * (16 * C) ≤ t * t * J := by
    have h := mul_le_mul hCt hCt (by linarith) (mul_nonneg ht.le (Real.sqrt_nonneg _))
    have hJ' : Real.sqrt J * Real.sqrt J = J := Real.mul_self_sqrt (Nat.cast_nonneg J)
    calc (16 * C) * (16 * C) ≤ t * Real.sqrt J * (t * Real.sqrt J) := h
      _ = t * t * (Real.sqrt J * Real.sqrt J) := by ring
      _ = t * t * J := by rw [hJ']
  have hEM : Real.sqrt (16 * C / J) * Real.sqrt (C * (a / 8 ^ i) ^ 2) ≤ a / 8 ^ i * t / 4 := by
    obtain ⟨r, hr⟩ : ∃ r : ℝ, r = a / 8 ^ i := ⟨_, rfl⟩
    rw [← hr]
    have hr0 : 0 < r := by
      rw [hr]
      exact hrpos
    have hle : 16 * C / J * (C * r ^ 2) ≤ (r * t / 4) ^ 2 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hJpos]
      nlinarith [mul_le_mul_of_nonneg_left hsq (sq_nonneg r)]
    calc Real.sqrt (16 * C / J) * Real.sqrt (C * r ^ 2)
        = Real.sqrt (16 * C / J * (C * r ^ 2)) :=
          (Real.sqrt_mul (div_nonneg (by linarith) hJpos.le) _).symm
      _ ≤ Real.sqrt ((r * t / 4) ^ 2) := Real.sqrt_le_sqrt hle
      _ = r * t / 4 := Real.sqrt_sq (div_nonneg (mul_nonneg hr0.le ht.le) (by norm_num))
  have hBadi : volume Bad < ENNReal.ofReal ((a / 8 ^ i) ^ 2) :=
    hBad.trans_le (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hrJpos.le hrJi 2))
  have hgoodi : ∀ x : Plane, boxRadius z x ≤ 2 * (a / 8 ^ i) → x ∉ Bad →
      ∃ K : H.cells, x ∈ ((K : Cell) : Set Plane) ∧ good K :=
    fun x hx hxB => hgood x (by linarith) hxB
  obtain ⟨s, hs, ⟨K₀, hK₀P, hK₀good⟩, hVs⟩ :=
    exists_boundaryRadius_good_edgeVariation_lt hH z hrpos ht u (T i) hlen0
      (fun K' _ => hlen K') hE hM hEM good Bad hBadi hgoodi
  have hs0 : 0 < s := hrpos.trans_le hs.1
  -- the perimeter cells lie in `T i`
  have hPT : ∀ K' ∈ H.boundaryCells z s, K' ∈ T i := by
    intro K' hK'
    obtain ⟨x, hx, hxs⟩ := hK'
    refine (hmemT i K').2 ⟨hS K' x hx (by linarith [hs.2]), x, hx, ?_, ?_⟩
    · rw [hxs]
      exact hs.1
    · rw [hxs]
      exact hs.2
  -- `u = 0` at the good perimeter cell
  have hu₀ : u K₀ = 0 := by
    obtain ⟨x₀, hx₀, hx₀s⟩ := hK₀P
    have hK₀S : K₀ ∈ S := hS K₀ x₀ hx₀ (by linarith [hs.2])
    have h1 := hρlen K₀ (p K₀) x₀ (hp K₀) hx₀
    have h2 := hlenS K₀ hK₀S
    have hρ0 : boxRadius z (p K₀) ≤ a / 2 := by linarith [hs.2]
    have hnotF : K₀ ∉ F := fun h => (hmemF K₀).1 h (Or.inl (And.intro hK₀good hρ0))
    have hlt : ¬ a ≤ boxRadius z (p K₀) := fun h => by linarith
    rw [hu_off K₀ hnotF]
    simp [b, hlt]
  have huP : ∀ K' ∈ H.boundaryCells z s, u K' ≤ t := fun K' hK' =>
    le_of_mem_boundaryCells hH hL z hs0 u (T i) hPT hVs hK₀P hu₀ hK'
  -- the hitting bound
  refine chainLaw_hitEvent_le_of_perimeter H hH (u := u) hu0 ?_ ?_ (R := H.innerCells z s)
    (P := H.boundaryCells z s) ht.le
    (fun K₁ hK₁ K₂ hadj => adj_mem_innerCells_or_boundaryCells hH hK₁ hadj) huP ?_
    (mem_innerCells_or_boundaryCells_of_mem hH hs0 hK)
  · intro K' _ hW
    have hnotF : K' ∉ F := fun h => (hmemF K').1 h (Or.inr hW)
    have hW' : a ≤ boxRadius z (p K') := hW
    rw [hu_off K' hnotF]
    simp [b, hW']
  · intro K' hK'
    have hF : K' ∈ F := (hmemF K').2 hK'
    exact (netLaplacian_harmonicExtension hc hb hF).le
  · intro K' hK' _ hW
    have hW' : a ≤ boxRadius z (p K') := hW
    have := hK' (p K') (hp K')
    linarith [hs.2]

end CellConfig

end ReflectedGMS.GMS
