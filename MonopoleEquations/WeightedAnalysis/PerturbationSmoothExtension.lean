import MonopoleEquations.WeightedAnalysis.AlgebraicWellPosedness
import MonopoleEquations.WeightedAnalysis.CompletedActionExtension
import MonopoleEquations.WeightedAnalysis.RealizationBoundedExtension
open scoped Topology ContDiff
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace CompletedPerturbation
open InnerProductScale

section
variable {S S' : Type} [AddCommGroup S] [Module ℝ S] [AddCommGroup S'] [Module ℝ S']
  (σ : InnerProductScale S) (σ' : InnerProductScale S') (N : ℝ → S → S')

theorem norm_toCompletedLevel_eq_levelNorm [Fact ContinuousExtensionProperties] (τ : InnerProductScale S') (k : ℕ) (y : S') : ‖τ.toCompletedLevel k y‖ = τ.levelNorm k y :=
  ((Fact.out : ContinuousExtensionProperties) S' τ S' τ k k).1 y

theorem isSmoothExtension_smoothExtension {m : ℕ} (h : ∃ f, σ.IsSmoothExtension σ' m N f) : σ.IsSmoothExtension σ' m N (σ.smoothExtension σ' m N) := by
  unfold InnerProductScale.smoothExtension; rw [dif_pos h]; exact h.choose_spec

theorem contDiff_smoothExtension {m : ℕ} (h : ∃ f, σ.IsSmoothExtension σ' m N f) (t : ℝ) :
    ContDiff ℝ ∞ (σ.smoothExtension σ' m N t) :=
  (isSmoothExtension_smoothExtension σ σ' N h).1.comp (contDiff_const.prodMk contDiff_id)

theorem hasDerivAt_line_smoothExtension [Fact ContinuousExtensionProperties] {m : ℕ} (h : ∃ f, σ.IsSmoothExtension σ' m N f) (t : ℝ) (u v : S) :
    HasDerivAt (fun s : ℝ => σ'.toCompletedLevel m (N t (u + s • v)))
      (fderiv ℝ (σ.smoothExtension σ' m N t) (σ.toCompletedLevel m u) (σ.toCompletedLevel m v)) 0 := by
  have hL := isSmoothExtension_smoothExtension σ σ' N h
  have hd : DifferentiableAt ℝ (σ.smoothExtension σ' m N t) (σ.toCompletedLevel m u) :=
    (contDiff_smoothExtension σ σ' N h t).differentiable (by simp) _
  have hl : HasDerivAt (fun s : ℝ => σ.toCompletedLevel m u + s • σ.toCompletedLevel m v) (σ.toCompletedLevel m v) 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const (σ.toCompletedLevel m v)).const_add (σ.toCompletedLevel m u)
  have hc := hd.hasFDerivAt.comp_hasDerivAt_of_eq (0:ℝ) hl (by simp)
  have e : (σ.smoothExtension σ' m N t ∘ fun s : ℝ => σ.toCompletedLevel m u + s • σ.toCompletedLevel m v) =
      fun s : ℝ => σ'.toCompletedLevel m (N t (u + s • v)) := by
    funext s; simp only [Function.comp]; rw [← map_smul, ← map_add, hL.2]
  rw [e] at hc; exact hc

theorem inclusion_fderiv_smoothExtension [Fact ContinuousExtensionProperties] {m m' : ℕ} (hm : m ≤ m') (h : ∃ f, σ.IsSmoothExtension σ' m N f)
    (h' : ∃ f, σ.IsSmoothExtension σ' m' N f) (t : ℝ) (u v : S) :
    σ'.inclusion m' m (fderiv ℝ (σ.smoothExtension σ' m' N t) (σ.toCompletedLevel m' u) (σ.toCompletedLevel m' v)) =
      fderiv ℝ (σ.smoothExtension σ' m N t) (σ.toCompletedLevel m u) (σ.toCompletedLevel m v) := by
  have h1 := (σ'.inclusion m' m).hasFDerivAt.comp_hasDerivAt (0:ℝ) (hasDerivAt_line_smoothExtension σ σ' N h' t u v)
  have e : (σ'.inclusion m' m ∘ fun s : ℝ => σ'.toCompletedLevel m' (N t (u + s • v))) =
      fun s => σ'.toCompletedLevel m (N t (u + s • v)) := by
    funext s; exact GaugeRegularitySeparateTarget.inclusion_toCompletedLevel σ' hm _
  rw [e] at h1
  exact h1.unique (hasDerivAt_line_smoothExtension σ σ' N h t u v)

theorem exists_toCompletedLevel_eq_fderiv_smoothExtension [Fact ContinuousExtensionProperties] [Fact InclusionProperties] (hg : σ'.IsAdmissible) (hN : σ.ExtendsSmoothly σ' N) {m : ℕ}
    (hm : 8 ≤ m) (t : ℝ) (u v : S) :
    ∃ s, σ'.toCompletedLevel m s = fderiv ℝ (σ.smoothExtension σ' m N t) (σ.toCompletedLevel m u) (σ.toCompletedLevel m v) :=
  ((Fact.out : InclusionProperties) S' σ').2.2.1 hg.hasInjectiveInclusion hg.isCompleteAllLevels m _ fun m' hm' =>
    ⟨_, inclusion_fderiv_smoothExtension σ σ' N hm' (hN m hm) (hN m' (hm.trans hm')) t u v⟩

theorem functional_eq_of_hasDerivAt_line [Fact ContinuousExtensionProperties] {m : ℕ} (hm : 8 ≤ m) (h : ∃ f, σ.IsSmoothExtension σ' m N f) (t : ℝ) (u v : S)
    (s : S') (hs : σ'.toCompletedLevel m s = fderiv ℝ (σ.smoothExtension σ' m N t) (σ.toCompletedLevel m u) (σ.toCompletedLevel m v)) (lam : S' →ₗ[ℝ] ℝ)
    (C : ℝ) (hC : ∀ y, |lam y| ≤ C * σ'.levelNorm 8 y) (d : ℝ)
    (hd : HasDerivAt (fun h : ℝ => lam (N t (u + h • v))) d 0) : lam s = d := by
  have hA := hasDerivAt_line_smoothExtension σ σ' N h t u v
  rw [← hs, hasDerivAt_iff_tendsto_slope] at hA
  rw [hasDerivAt_iff_tendsto_slope] at hd
  set w : ℝ → S' := fun h => (h - 0)⁻¹ • (N t (u + h • v) - N t (u + (0:ℝ) • v)) with hw
  have e1 : slope (fun s : ℝ => σ'.toCompletedLevel m (N t (u + s • v))) 0 = fun h => σ'.toCompletedLevel m (w h) := by
    funext h; rw [slope_def_module]; simp only [hw, map_smul, map_sub]
  have e2 : slope (fun h : ℝ => lam (N t (u + h • v))) 0 = fun h => lam (w h) := by
    funext h; rw [slope_def_module]; simp only [hw, map_smul, map_sub]
  rw [e1] at hA; rw [e2] at hd
  have h1 : Tendsto (fun h => σ'.levelNorm m (w h - s)) (𝓝[≠] (0:ℝ)) (𝓝 0) := by
    have := tendsto_iff_norm_sub_tendsto_zero.1 hA
    refine this.congr fun h => ?_
    rw [← map_sub, norm_toCompletedLevel_eq_levelNorm]
  have h2 : Tendsto (fun h => lam (w h)) (𝓝[≠] (0:ℝ)) (𝓝 (lam s)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun h => ?_) (by simpa using h1.const_mul |C|)
    rw [← map_sub, Real.norm_eq_abs]
    calc |lam (w h - s)| ≤ C * σ'.levelNorm 8 (w h - s) := hC _
      _ ≤ |C| * σ'.levelNorm 8 (w h - s) :=
        mul_le_mul_of_nonneg_right (le_abs_self C) (Real.sqrt_nonneg _)
      _ ≤ |C| * σ'.levelNorm m (w h - s) :=
        mul_le_mul_of_nonneg_left (RealizationFormulas.levelNorm_mono σ' hm _) (abs_nonneg C)
  exact tendsto_nhds_unique h2 hd

theorem fderiv_smoothExtension_eq [Fact ContinuousExtensionProperties] [Fact InclusionProperties] (hg : σ'.IsAdmissible) (hN : σ.ExtendsSmoothly σ' N)
    (DN : ℝ → S → S →ₗ[ℝ] S')
    (hder : ∃ Λ : Set (S' →ₗ[ℝ] ℝ), (∀ lam ∈ Λ, ∃ C, ∀ y, |lam y| ≤ C * σ'.levelNorm 8 y) ∧
      (∀ y, (∀ lam ∈ Λ, lam y = 0) → y = 0) ∧
      ∀ lam ∈ Λ, ∀ t u v, HasDerivAt (fun h : ℝ => lam (N t (u + h • v))) (lam (DN t u v)) 0)
    (t : ℝ) (u v : S) (m : ℕ) (hm : 8 ≤ m) :
    fderiv ℝ (σ.smoothExtension σ' m N t) (σ.toCompletedLevel m u) (σ.toCompletedLevel m v) = σ'.toCompletedLevel m (DN t u v) := by
  obtain ⟨Λ, hb, hsep, hd⟩ := hder
  obtain ⟨s, hs⟩ := exists_toCompletedLevel_eq_fderiv_smoothExtension σ σ' N hg hN hm t u v
  rw [← hs]
  congr 1
  rw [← sub_eq_zero]
  refine hsep _ fun lam hl => ?_
  obtain ⟨C, hC⟩ := hb lam hl
  rw [map_sub, functional_eq_of_hasDerivAt_line σ σ' N hm (hN m hm) t u v s hs lam C hC _ (hd lam hl t u v), sub_self]
end

end CompletedPerturbation
end MonopoleEquations
