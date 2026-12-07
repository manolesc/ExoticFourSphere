import MonopoleEquations.BubblingCompactness.EllipticRegularityStatements
import MonopoleEquations.ThickenedFiniteIndexSystems.InnerProductScale
import MonopoleEquations.SectionSpacesAndFibreAlgebras.IteratedDerivParameterDifferenceBounds
open scoped ContDiff Topology
open Set Filter Metric
noncomputable section
namespace MonopoleEquations.SmoothConvergenceNorms

theorem eventually_norm_iteratedFDeriv_sub_le {ι E W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup W]
    [NormedSpace ℝ W] {l : Filter ι} {U : Set E} {f : ι → E → W} {g : E → W}
    (h : TendstoSmoothLocally l U f g) {K : Set E} (hK : IsCompact K) (hKU : K ⊆ U) (k : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in l, ∀ y ∈ K, ∀ j ≤ k, ‖iteratedFDeriv ℝ j (f n) y - iteratedFDeriv ℝ j g y‖ ≤ ε := by
  choose ρ hρ hconv using fun (x : K) => h.tendsto_iteratedFDeriv x (hKU x.2) k
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun x : K => ball (x : E) (ρ x))
    (fun _ => isOpen_ball) (fun y hy => mem_iUnion.2 ⟨⟨y, hy⟩, mem_ball_self (hρ _)⟩)
  have hev : ∀ᶠ n in l, ∀ i ∈ t, ContDiffOn ℝ ∞ (f n) (ball (i : E) (ρ i)) ∧
      ∀ j ≤ k, ∀ y ∈ ball (i : E) (ρ i), ‖iteratedFDeriv ℝ j (f n) y - iteratedFDeriv ℝ j g y‖ ≤ ε :=
    (Filter.eventually_all_finset t).2 (fun i _ => hconv i ε hε)
  filter_upwards [hev] with n hn y hy j hj
  obtain ⟨i, hi, hyi⟩ := mem_iUnion₂.1 (ht hy)
  exact (hn i hi).2 j hj y hyi

theorem tendsto_zero_of_eventually_le_mul {ι : Type} {l : Filter ι} {F : ι → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ δ > 0, ∀ᶠ n in l, 0 ≤ F n ∧ F n ≤ c * δ) : Tendsto F l (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hδ : 0 < ε / (c + 1) := div_pos hε (by linarith)
  filter_upwards [h _ hδ] with n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hn.1]
  calc F n ≤ c * (ε / (c + 1)) := hn.2
    _ < (c + 1) * (ε / (c + 1)) := by gcongr; linarith
    _ = ε := by field_simp

section
variable {S : Type} [AddCommGroup S] [Module ℝ S]

theorem levelInner_self_nonneg (σ : InnerProductScale S) (k : ℕ) (u : S) : 0 ≤ σ.innerForm k u u := (σ.inner_zero_self_nonneg u).trans (σ.inner_zero_le k u)

theorem levelNorm_sq (σ : InnerProductScale S) (k : ℕ) (u : S) : σ.levelNorm k u ^ 2 = σ.innerForm k u u :=
  Real.sq_sqrt (levelInner_self_nonneg σ k u)

theorem norm_toCompletedLevel_sq (σ : InnerProductScale S) (k : ℕ) (w : S) : ‖σ.toCompletedLevel k w‖ ^ 2 = σ.innerForm k w w := by
  let w' : σ.Level k := w
  have h1 : ‖σ.toCompletedLevel k w‖ = ‖w'‖ := UniformSpace.Completion.norm_coe w'
  rw [h1, ← real_inner_self_eq_norm_sq]
  rfl

theorem inner_self_mono (σ : InnerProductScale S) (u : S) {j k : ℕ} (h : j ≤ k) : σ.innerForm j u u ≤ σ.innerForm k u u := by
  induction k, h using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih => exact ih.trans (σ.inner_self_le_succ k u)

end

theorem norm_iteratedFDeriv_sq_le_sum {E W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup W]
    [NormedSpace ℝ W] (f : E → W) (x : E) {j k : ℕ} (h : j ≤ k) :
    ‖iteratedFDeriv ℝ j f x‖ ^ 2 ≤ ∑ i ∈ Finset.range (k + 1), ‖iteratedFDeriv ℝ i f x‖ ^ 2 :=
  Finset.single_le_sum (f := fun i => ‖iteratedFDeriv ℝ i f x‖ ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_range.2 (by omega))

end MonopoleEquations.SmoothConvergenceNorms
