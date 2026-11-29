import LatticeProb.Walk.CellWalks.CellConfigSRWChain
import LatticeProb.Network.Dirichlet
import LatticeProb.Walk.ReflectedGMS.GMS.SuperharmonicHitBound

/-!
# Superharmonic functions of the cell network bound hitting probabilities

The cells of a cell configuration `H` (GMS, arXiv:1807.07515, Definition 1.15) with the
conductances `c(K, K')` form a locally finite electrical network on the cell graph `H.graph`.
A nonnegative function `f` with nonpositive network Laplacian `Δ f (K) = Σ_{K'} c(K,K') (f K' - f K)`
at `K` is superharmonic for the simple random walk on the cells at `K`:
`Σ_{K'} P(K, K') f(K') ≤ f(K)`. Hence, by `chainLaw_hitEvent_le_of_superharmonic`, the probability
that the walk from `K` visits a set `I` of cells and first does so in `W` is at most `f K` whenever
`f ≥ 1` on `I ∩ W` and `Δ f ≤ 0` off `I`. This is the comparison used for the hitting probability
`u(H) = P_H(T_{A_1} < T_{A_0})` in the Dirichlet argument for uniform starting points in the GMS
invariance principle ("Uniform starting points for the GMS invariance principle", section "From
area fraction to all graph starts", the written proof of the uniform-start step of GMS Theorem 3.10).

## Main results

* `isCond_graph`: the conductances of a cell configuration are a conductance function on its cell
  graph.
* `graphLocallyFinite`: the cell graph is locally finite.
* `tsum_kernel_mul_ofReal_le_of_netLaplacian_nonpos`: network superharmonicity gives kernel
  superharmonicity.
* `chainLaw_kernel_hitEvent_le_of_netLaplacian_nonpos`: the hitting bound.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

namespace ReflectedGMS.GMS

open LatticeProb LatticeProb.Network MatedCRTHarmonic.Markov MatedCRTHarmonic.HarmonicInfinity

namespace CellConfig

variable (H : CellConfig)

/-- The conductances of a cell configuration, as a function on its cells. -/
def cellCond : H.cells → H.cells → ℝ := fun K K' => H.c K K'

variable (hH : H.IsCellConfiguration)
include hH

/-- A cell is not adjacent to itself, so its self-conductance vanishes. -/
theorem c_self_eq_zero (K : Cell) : H.c K K = 0 :=
  le_antisymm (not_lt.1 fun h => hH.adj_ne K K h rfl) (hH.c_nonneg K K)

/-- The conductances of a cell configuration are a conductance function on its cell graph. -/
theorem isCond_graph : IsCond H.graph (cellCond H) where
  symm K K' := hH.c_symm K K'
  pos K K' h := (show K ≠ K' ∧ H.Adj K K' ∧ H.Adj K' K from h).2.1
  zero_of_not_adj K K' h := by
    by_contra hne
    have hpos : 0 < H.c K K' := lt_of_le_of_ne (hH.c_nonneg _ _) (Ne.symm hne)
    have hpos' : 0 < H.c K' K := by rwa [hH.c_symm]
    refine h (show K ≠ K' ∧ H.Adj K K' ∧ H.Adj K' K from ⟨fun hKK => ?_, hpos, hpos'⟩)
    subst hKK
    exact hH.adj_ne _ _ hpos rfl

/-- The cell graph of a cell configuration is locally finite: a cell has positive conductance to
only finitely many cells. -/
@[instance_reducible] noncomputable def graphLocallyFinite : H.graph.LocallyFinite := fun K =>
  ((CellConfigSRW.finite_c_ne_zero H hH K).subset fun K' hK' =>
    (show K ≠ K' ∧ H.Adj K K' ∧ H.Adj K' K from hK').2.1.ne').fintype

/-- **Network superharmonicity gives kernel superharmonicity.** For `f ≥ 0` with nonpositive
network Laplacian at the cell `K`, the one-step average of `f` under the simple random walk on
the cells from `K` is at most `f K`. -/
theorem tsum_kernel_mul_ofReal_le_of_netLaplacian_nonpos [Countable H.cells]
    [H.graph.LocallyFinite] {f : H.cells → ℝ} (hf : ∀ K, 0 ≤ f K) {K : H.cells}
    (hL : netLaplacian H.graph (cellCond H) f K ≤ 0) :
    ∑' K', CellConfigSRW.kernel H K {K'} * ENNReal.ofReal (f K') ≤ ENNReal.ofReal (f K) := by
  classical
  by_cases hπ : 0 < H.pi K
  · obtain ⟨s, hs⟩ : ∃ s : Finset H.cells, s = insert K (H.graph.neighborFinset K) := ⟨_, rfl⟩
    have hKs : K ∉ H.graph.neighborFinset K := by
      rw [SimpleGraph.mem_neighborFinset]
      exact H.graph.irrefl
    have hzero : ∀ K' ∉ s, H.c K K' = 0 := by
      intro K' hK'
      refine (isCond_graph H hH).zero_of_not_adj fun hadj => hK' ?_
      rw [hs]
      exact Finset.mem_insert_of_mem ((H.graph.mem_neighborFinset K K').2 hadj)
    have hpi : H.pi K = ∑ K' ∈ s, H.c K K' := by
      rw [CellConfig.pi]
      exact tsum_eq_sum (s := s) fun K' hK' => hzero K' hK'
    have hreal : ∑ K' ∈ s, H.c K K' * f K' ≤ H.pi K * f K := by
      have hlap : netLaplacian H.graph (cellCond H) f K =
          ∑ K' ∈ s, H.c K K' * (f K' - f K) := by
        rw [hs, Finset.sum_insert hKs, sub_self, mul_zero, zero_add, netLaplacian]
        rfl
      have hexp : ∑ K' ∈ s, H.c K K' * (f K' - f K) =
          ∑ K' ∈ s, H.c K K' * f K' - H.pi K * f K := by
        rw [hpi, Finset.sum_mul, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun _ _ => mul_sub _ _ _
      linarith
    have hsum : ∑' K', CellConfigSRW.kernel H K {K'} * ENNReal.ofReal (f K') =
        ∑ K' ∈ s, CellConfigSRW.kernel H K {K'} * ENNReal.ofReal (f K') :=
      tsum_eq_sum (s := s) fun K' hK' => by
        rw [CellConfigSRW.kernel_singleton H hπ, CellConfig.transition, hzero K' hK', zero_div,
          ENNReal.ofReal_zero, zero_mul]
    rw [hsum]
    calc ∑ K' ∈ s, CellConfigSRW.kernel H K {K'} * ENNReal.ofReal (f K')
        = ∑ K' ∈ s, ENNReal.ofReal (H.transition K K' * f K') := by
          refine Finset.sum_congr rfl fun K' _ => ?_
          rw [CellConfigSRW.kernel_singleton H hπ,
            ENNReal.ofReal_mul (CellConfigSRW.transition_nonneg H hH K K')]
      _ = ENNReal.ofReal (∑ K' ∈ s, H.transition K K' * f K') :=
          (ENNReal.ofReal_sum_of_nonneg fun K' _ =>
            mul_nonneg (CellConfigSRW.transition_nonneg H hH K K') (hf K')).symm
      _ ≤ ENNReal.ofReal (f K) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hdiv : ∑ K' ∈ s, H.transition K K' * f K' =
              (∑ K' ∈ s, H.c K K' * f K') / H.pi K := by
            rw [Finset.sum_div]
            refine Finset.sum_congr rfl fun K' _ => ?_
            rw [CellConfig.transition, div_mul_eq_mul_div]
          rw [hdiv, div_le_iff₀ hπ]
          linarith
  · have hk : CellConfigSRW.kernel H K = Measure.dirac K := by
      rw [CellConfigSRW.kernel_apply, CellConfigSRW.stepMeasure, ite_eq_right hπ]
    have hsum : ∑' K', (Measure.dirac K : Measure H.cells) {K'} * ENNReal.ofReal (f K') =
        (Measure.dirac K : Measure H.cells) {K} * ENNReal.ofReal (f K) :=
      tsum_eq_single K fun K' hK' => by
        rw [Measure.dirac_apply' _ (measurableSet_singleton _),
          indicator_of_notMem (show K ∉ ({K'} : Set H.cells) from fun h => hK' h.symm), zero_mul]
    refine le_of_eq ?_
    rw [hk, hsum, Measure.dirac_apply' _ (measurableSet_singleton _),
      indicator_of_mem (mem_singleton K), Pi.one_apply, one_mul]

/-- **The hitting bound on the cell network.** If `f ≥ 0` is at least `1` on `I ∩ W` and has
nonpositive network Laplacian off `I`, then the probability that the simple random walk on the
cells started at `K` visits `I` and first does so in `W` is at most `f K`. -/
theorem chainLaw_kernel_hitEvent_le_of_netLaplacian_nonpos [Countable H.cells]
    [H.graph.LocallyFinite] {I W : Set H.cells} {f : H.cells → ℝ} (hf : ∀ K, 0 ≤ f K)
    (hW : ∀ K ∈ I, K ∈ W → 1 ≤ f K)
    (hL : ∀ K, K ∉ I → netLaplacian H.graph (cellCond H) f K ≤ 0) (K : H.cells) :
    @chainLaw _ _ (CellConfigSRW.kernel H) (CellConfigSRW.isMarkovKernel_kernel H hH) K
      (hitEvent I W) ≤ ENNReal.ofReal (f K) := by
  have : IsMarkovKernel (CellConfigSRW.kernel H) := CellConfigSRW.isMarkovKernel_kernel H hH
  refine chainLaw_hitEvent_le_of_superharmonic (CellConfigSRW.kernel H)
    (h := fun K' => ENNReal.ofReal (f K')) (fun K' hK'I hK'W => ?_) (fun K' hK' => ?_) K
  · rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (hW K' hK'I hK'W)
  · exact tsum_kernel_mul_ofReal_le_of_netLaplacian_nonpos H hH hf (hL K' hK')

end CellConfig

end ReflectedGMS.GMS
