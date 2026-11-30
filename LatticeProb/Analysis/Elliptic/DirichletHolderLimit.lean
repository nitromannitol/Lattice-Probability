import LatticeProb.Analysis.Elliptic.DirichletHolderSpace

/-!
# Limits of localized Dirichlet approximants

The compatible Dirichlet jets are complete. A sequence that is Cauchy
in the coordinate norm and converges in value therefore has a
representative with the same second-order Hölder regularity.
-/

namespace LatticeProb.Elliptic

open Set Filter
open scoped ENNReal Topology

set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 400000

variable {d : ℕ}
private abbrev E := Fin d → ℝ

/-- A limit in value of a Cauchy sequence in the coordinate Hölder norm
has finite coordinate Hölder norm in the same domain. -/
theorem exists_dirichlet_limit_of_c2HolderNorm_cauchy {σ : ℝ} (hσ : 0 ≤ σ)
    {S : Set (E (d := d))} (hS : IsOpen S)
    {u : ℕ → E (d := d) → ℝ} {v : E (d := d) → ℝ}
    (hu : ∀ n, ContDiffOn ℝ 2 (u n) S)
    (huc : ∀ n, ContinuousOn (u n) (closure S))
    (hu0 : ∀ n x, x ∈ frontier S → u n x = 0)
    (hun : ∀ n, c2HolderNorm σ S (u n) < ⊤)
    (hud : ∀ n m, c2HolderNorm σ S (u n - u m) < ⊤)
    (hCauchy : ∀ ε > (0 : ℝ), ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N,
      (c2HolderNorm σ S (u n - u m)).toReal < ε)
    (hv : ∀ x ∈ closure S, Tendsto (fun n => u n x) atTop (𝓝 (v x))) :
    ∃ w : E (d := d) → ℝ, ContDiffOn ℝ 2 w S ∧ c2HolderNorm σ S w < ⊤ ∧ EqOn w v (closure S) := by
  let : CompleteSpace (dirichletHolderSubmodule σ hS) := completeSpace_dirichletHolder σ hS
  have hrep (n : ℕ) := exists_dirichletHolder_of_c2HolderNorm_lt_top hσ hS
    (hu n) (huc n) (hu0 n) (hun n)
  choose z hz _ using hrep
  let D : ℝ := 2 + (d : ℝ) + (d : ℝ) ^ 2
  have hD : 0 < D := by dsimp [D]; positivity
  have he (n m : ℕ) : EqOn (dirichletHolderValue (z n - z m)) (u n - u m) (closure S) := by
    intro x hx
    have hvn := hz n hx
    have hvm := hz m hx
    change ambientValue (⇑(z n).1.1) x = u n x at hvn
    change ambientValue (⇑(z m).1.1) x = u m x at hvm
    have hn : (z n).1.1 ⟨x, hx⟩ = u n x := (ambientValue_coe _ ⟨x, hx⟩).symm.trans hvn
    have hm : (z m).1.1 ⟨x, hx⟩ = u m x := (ambientValue_coe _ ⟨x, hx⟩).symm.trans hvm
    rw [dirichletHolderValue, ambientValue_coe (⇑(z n - z m).1.1) ⟨x, hx⟩]
    change (z n).1.1 ⟨x, hx⟩ - (z m).1.1 ⟨x, hx⟩ = u n x - u m x
    rw [hn, hm]
  have hdiff (n m : ℕ) : ‖z n - z m‖ ≤ D * (c2HolderNorm σ S (u n - u m)).toReal := by
    obtain ⟨q, hq, hqn⟩ := exists_dirichletHolder_of_c2HolderNorm_lt_top hσ hS
      ((hu n).sub (hu m)) ((huc n).sub (huc m))
      (fun x hx => by simp only [hu0 n x hx, hu0 m x hx, sub_self]) (hud n m)
    have heq : q = z n - z m := dirichletHolder_ext (hq.trans (he n m).symm)
    rwa [heq] at hqn
  have hC : CauchySeq z := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨N, hN⟩ := hCauchy (ε / D) (div_pos hε hD)
    refine ⟨N, fun n hn m hm => ?_⟩
    rw [dist_eq_norm]
    exact (hdiff n m).trans_lt
      (by simpa only [mul_div_cancel₀ _ hD.ne'] using mul_lt_mul_of_pos_left (hN n hn m hm) hD)
  obtain ⟨z₀, hz₀⟩ := cauchySeq_tendsto_of_complete hC
  refine ⟨dirichletHolderValue z₀, contDiffOn_dirichletHolderValue z₀,
    (c2HolderNorm_dirichletHolderValue_le z₀).trans_lt ENNReal.ofReal_lt_top, ?_⟩
  intro x hx
  let X : closure S := ⟨x, hx⟩
  let e (w : dirichletHolderSubmodule σ hS) := w.1.1 X
  have hec : Continuous e := (BoundedContinuousFunction.evalCLM ℝ X).continuous.comp
    (continuous_fst.comp continuous_subtype_val)
  have hval (q : dirichletHolderSubmodule σ hS) : dirichletHolderValue q x = e q :=
    ambientValue_coe _ X
  rw [hval]
  have ht : Tendsto (fun n => e (z n)) atTop (𝓝 (e z₀)) := (hec.tendsto z₀).comp hz₀
  have ht' : Tendsto (fun n => e (z n)) atTop (𝓝 (v x)) := by
    have hfun : (fun n => e (z n)) = fun n => u n x :=
      funext fun n => (hval (z n)).symm.trans (hz n hx)
    rw [hfun]
    exact hv x hx
  exact tendsto_nhds_unique ht ht'

end LatticeProb.Elliptic
