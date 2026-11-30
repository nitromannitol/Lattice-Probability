import LatticeProb.Analysis.Elliptic.HolderLowerOrderInterpolation

/-!
# Lower-order Hölder interpolation on the whole space

Translations place any pair of points in a fixed coordinate half-space. The half-space
interpolation estimate then controls the whole-space value and first-derivative Hölder norms.
-/

namespace LatticeProb.Elliptic.HolderExtension

open Set LatticeProb.Euclidean.Lattice
open scoped ENNReal BigOperators

noncomputable section

variable {d : ℕ}

private theorem supNorm_translate_le (S : Set (E d)) (f : E d → ℝ) (a : E d) :
    supNorm S (fun z => f (z + a)) ≤ supNorm univ f := by
  refine iSup_le fun x => iSup_le fun _ => ?_
  exact le_iSup_of_le (x + a) (le_iSup_of_le (mem_univ _) le_rfl)

private theorem holderSeminorm_translate_le (σ : ℝ) (S : Set (E d)) (f : E d → ℝ)
    (a : E d) : holderSeminorm σ S (fun z => f (z + a)) ≤ holderSeminorm σ univ f := by
  refine iSup_le fun x => iSup_le fun _ => iSup_le fun y => iSup_le fun _ =>
    iSup_le fun hxy => ?_
  have hne : x + a ≠ y + a := fun h => hxy (add_right_cancel h)
  have heq : x + a - (y + a) = x - y := by abel
  have h : ENNReal.ofReal (|f (x + a) - f (y + a)| / radius (x + a - (y + a)) ^ σ) ≤
      holderSeminorm σ univ f :=
    le_iSup_of_le (x + a) (le_iSup_of_le (mem_univ (x + a))
      (le_iSup_of_le (y + a) (le_iSup_of_le (mem_univ (y + a)) (le_iSup_of_le hne le_rfl))))
  simpa only [heq] using h

private theorem partialDeriv_translate (i : Fin d) (f : E d → ℝ) (a : E d) :
    partialDeriv i (fun z => f (z + a)) = fun z => partialDeriv i f (z + a) := by
  funext z
  simp only [partialDeriv, fderiv_comp_add_right]

private theorem secondPartial_translate (i j : Fin d) (f : E d → ℝ) (a : E d) :
    secondPartial i j (fun z => f (z + a)) = fun z => secondPartial i j f (z + a) := by
  funext z
  simp only [secondPartial, iteratedFDeriv_comp_add_right]

private theorem c2HolderNorm_translate_le (σ : ℝ) (S : Set (E d)) (f : E d → ℝ)
    (a : E d) : c2HolderNorm σ S (fun z => f (z + a)) ≤ c2HolderNorm σ univ f := by
  simp only [c2HolderNorm, partialDeriv_translate, secondPartial_translate]
  gcongr with i _ i _ j _ i _ j _
  · exact supNorm_translate_le S f a
  · exact supNorm_translate_le S _ a
  · exact supNorm_translate_le S _ a
  · exact holderSeminorm_translate_le σ S _ a

private theorem exists_translate_into_halfSpace (n : Fin d) (x y : E d) :
    ∃ a : E d, x - a ∈ halfSpace n ∧ y - a ∈ halfSpace n := by
  let a : E d := fun _ => min (x n) (y n) - 1
  refine ⟨a, ?_, ?_⟩
  · change 0 < x n - (min (x n) (y n) - 1)
    linarith [min_le_left (x n) (y n)]
  · change 0 < y n - (min (x n) (y n) - 1)
    linarith [min_le_right (x n) (y n)]

private theorem c0HolderNorm_univ_le_of_translates (n : Fin d) (σ : ℝ) (f : E d → ℝ)
    (R : ℝ≥0∞) (h : ∀ a : E d, c0HolderNorm σ (halfSpace n) (fun z => f (z + a)) ≤ R) :
    c0HolderNorm σ univ f ≤ R + R := by
  have hsup : supNorm univ f ≤ R := by
    refine iSup_le fun x => iSup_le fun _ => ?_
    obtain ⟨a, hx, _⟩ := exists_translate_into_halfSpace n x x
    have hv : ENNReal.ofReal |f ((x - a) + a)| ≤
        supNorm (halfSpace n) (fun z => f (z + a)) :=
      le_iSup_of_le (x - a) (le_iSup_of_le hx le_rfl)
    have hb : supNorm (halfSpace n) (fun z => f (z + a)) ≤ R :=
      le_self_add.trans (h a)
    simpa only [sub_add_cancel] using hv.trans hb
  have hhold : holderSeminorm σ univ f ≤ R := by
    refine iSup_le fun x => iSup_le fun _ => iSup_le fun y => iSup_le fun _ =>
      iSup_le fun hxy => ?_
    obtain ⟨a, hx, hy⟩ := exists_translate_into_halfSpace n x y
    have hne : x - a ≠ y - a := by
      intro he
      apply hxy
      have hh := congrArg (fun z : E d => z + a) he
      simpa only [sub_add_cancel] using hh
    have heq : x - a - (y - a) = x - y := by abel
    have hv : ENNReal.ofReal (|f ((x - a) + a) - f ((y - a) + a)| /
        radius (x - a - (y - a)) ^ σ) ≤
        holderSeminorm σ (halfSpace n) (fun z => f (z + a)) :=
      le_iSup_of_le (x - a) (le_iSup_of_le hx (le_iSup_of_le (y - a)
        (le_iSup_of_le hy (le_iSup_of_le hne le_rfl))))
    have hb : holderSeminorm σ (halfSpace n) (fun z => f (z + a)) ≤ R :=
      le_add_self.trans (h a)
    simpa only [sub_add_cancel, heq] using hv.trans hb
  exact add_le_add hsup hhold

/-- The whole-space value and first partial Hölder norms have small-parameter interpolation
bounds in terms of the value supremum and full second-order Hölder norm. -/
theorem exists_c0HolderNorm_lower_order_le_of_univ (hd : 0 < d)
    {σ ε : ℝ} (hσ : 0 < σ) (hσ' : σ < 1) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {v : E d → ℝ},
      ContDiff ℝ 2 v → c2HolderNorm σ univ v < ⊤ →
      c0HolderNorm σ univ v ≤ ENNReal.ofReal C * supNorm univ v +
          ENNReal.ofReal ε * c2HolderNorm σ univ v ∧
      ∀ i, c0HolderNorm σ univ (partialDeriv i v) ≤
        ENNReal.ofReal C * supNorm univ v + ENNReal.ofReal ε * c2HolderNorm σ univ v := by
  let n : Fin d := ⟨0, hd⟩
  let δ : ℝ := ε / 2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨C₀, hC₀, hI⟩ := exists_c0HolderNorm_lower_order_le_of_halfSpace n hσ hσ' hδ
  refine ⟨2 * C₀, by positivity, ?_⟩
  intro v hv hn
  let R := ENNReal.ofReal C₀ * supNorm univ v + ENNReal.ofReal δ * c2HolderNorm σ univ v
  have hlocal (a : E d) : c0HolderNorm σ (halfSpace n) (fun z => v (z + a)) ≤ R ∧
      ∀ i, c0HolderNorm σ (halfSpace n) (fun z => partialDeriv i v (z + a)) ≤ R := by
    have hv' : ContDiff ℝ 2 (fun z => v (z + a)) := hv.comp (contDiff_id.add contDiff_const)
    have htrans := c2HolderNorm_translate_le σ (halfSpace n) v a
    have hfin : c2HolderNorm σ (halfSpace n) (fun z => v (z + a)) < ⊤ := htrans.trans_lt hn
    have hbound : ENNReal.ofReal C₀ * supNorm (halfSpace n) (fun z => v (z + a)) +
        ENNReal.ofReal δ * c2HolderNorm σ (halfSpace n) (fun z => v (z + a)) ≤ R :=
      add_le_add (mul_le_mul' le_rfl (supNorm_translate_le _ v a)) (mul_le_mul' le_rfl htrans)
    have ht := hI hv'.contDiffOn hfin
    refine ⟨ht.1.trans hbound, fun i => ?_⟩
    simpa only [partialDeriv_translate] using (ht.2 i).trans hbound
  have hconvert : R + R = ENNReal.ofReal (2 * C₀) * supNorm univ v +
      ENNReal.ofReal ε * c2HolderNorm σ univ v := by
    calc R + R = (ENNReal.ofReal C₀ + ENNReal.ofReal C₀) * supNorm univ v +
        (ENNReal.ofReal δ + ENNReal.ofReal δ) * c2HolderNorm σ univ v := by dsimp [R]; ring
      _ = ENNReal.ofReal (2 * C₀) * supNorm univ v +
          ENNReal.ofReal ε * c2HolderNorm σ univ v := by
        rw [← ENNReal.ofReal_add hC₀ hC₀, ← ENNReal.ofReal_add hδ.le hδ.le]
        have hCe : C₀ + C₀ = 2 * C₀ := by ring
        have hδe : δ + δ = ε := by dsimp [δ]; ring
        rw [hCe, hδe]
  constructor
  · exact (c0HolderNorm_univ_le_of_translates n σ v R (fun a => (hlocal a).1)).trans_eq hconvert
  · intro i
    exact (c0HolderNorm_univ_le_of_translates n σ (partialDeriv i v) R
      (fun a => (hlocal a).2 i)).trans_eq hconvert

end
end LatticeProb.Elliptic.HolderExtension
