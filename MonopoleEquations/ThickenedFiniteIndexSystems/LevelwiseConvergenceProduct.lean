import MonopoleEquations.ThickenedFiniteIndexSystems.LevelwiseConvergence
open scoped Topology ContDiff
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace LevelwiseConvergence
open InnerProductScale

theorem continuous_continuousLinearMap_prod {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] {f : ℝ → E →L[ℝ] F} {g : ℝ → E →L[ℝ] G}
    (hf : Continuous f) (hg : Continuous g) : Continuous fun s => (f s).prod (g s) :=
  (ContinuousLinearMap.prodₗᵢ ℝ).continuous.comp (hf.prodMk hg)

section
variable {S S' S'' : Type} [AddCommGroup S] [Module ℝ S] [AddCommGroup S'] [Module ℝ S']
  [AddCommGroup S''] [Module ℝ S''] [Fact ContinuousExtensionProperties]

theorem convergesAtLevel_const {ι : Type} {l : Filter ι} (σ : InnerProductScale S) (k : ℕ) (v : S) : ConvergesAtLevel σ l k (fun _ => v) v :=
  tendsto_const_nhds

theorem exists_norm_le_mul_norm_prod_inclusion {σ : InnerProductScale S} {σ' : InnerProductScale S'} {τ : InnerProductScale S''} (m : ℕ)
    (A : S →ₗ[ℝ] S') (B : S →ₗ[ℝ] S'') (hA : σ.IsBoundedLinear σ' (m + 2) (m + 1) A) (hA' : σ.IsBoundedLinear σ' (m + 1) m A)
    (hB : σ.IsBoundedLinear τ (m + 2) (m + 1) B) (hB' : σ.IsBoundedLinear τ (m + 1) m B)
    (hi : Function.Injective (σ.inclusion (m + 2) (m + 1))) (hi' : Function.Injective (σ'.inclusion (m + 1) m))
    (hi'' : Function.Injective (τ.inclusion (m + 1) m))
    (hreg : ∀ (x : σ.CompletedLevel (m + 1)) (y : σ'.CompletedLevel (m + 1)) (z : τ.CompletedLevel (m + 1)),
      σ.continuousExtension σ' (m + 1) m A x = σ'.inclusion (m + 1) m y →
      σ.continuousExtension τ (m + 1) m B x = τ.inclusion (m + 1) m z → ∃ w : σ.CompletedLevel (m + 2), σ.inclusion (m + 2) (m + 1) w = x) :
    ∃ C, 0 ≤ C ∧ ∀ x, ‖x‖ ≤ C * ‖((σ.continuousExtension σ' (m + 2) (m + 1) A).prod (σ.continuousExtension τ (m + 2) (m + 1) B)).prod
      (σ.inclusion (m + 2) (m + 1)) x‖ := by
  have eA := continuousExtension_comp_inclusion hA hA' (show m + 1 ≤ m + 2 by omega) (show m ≤ m + 1 by omega)
  have eB := continuousExtension_comp_inclusion hB hB' (show m + 1 ≤ m + 2 by omega) (show m ≤ m + 1 by omega)
  have eA' : ∀ w, σ.continuousExtension σ' (m + 1) m A (σ.inclusion (m + 2) (m + 1) w) =
      σ'.inclusion (m + 1) m (σ.continuousExtension σ' (m + 2) (m + 1) A w) := fun w => by
    have := congrArg (fun L => L w) eA; simpa using this
  have eB' : ∀ w, σ.continuousExtension τ (m + 1) m B (σ.inclusion (m + 2) (m + 1) w) =
      τ.inclusion (m + 1) m (σ.continuousExtension τ (m + 2) (m + 1) B w) := fun w => by
    have := congrArg (fun L => L w) eB; simpa using this
  set T := ((σ.continuousExtension σ' (m + 2) (m + 1) A).prod (σ.continuousExtension τ (m + 2) (m + 1) B)).prod
      (σ.inclusion (m + 2) (m + 1)) with hT
  apply exists_norm_le_mul_norm_of_injective_of_isClosed_range
  · intro x y hxy
    apply hi
    simpa [T] using congrArg Prod.snd hxy
  · apply IsSeqClosed.isClosed
    intro xs y hmem hlim
    choose w hw using hmem
    have hTw : Tendsto (fun n => T (w n)) atTop (𝓝 y) := by
      have : (fun n => T (w n)) = xs := funext hw
      rw [this]; exact hlim
    obtain ⟨⟨a, b⟩, c⟩ := y
    have h3 : Tendsto (fun n => σ.inclusion (m + 2) (m + 1) (w n)) atTop (𝓝 c) := by
      simpa [T] using hTw.snd_nhds
    have h1 : Tendsto (fun n => σ.continuousExtension σ' (m + 2) (m + 1) A (w n)) atTop (𝓝 a) := by
      simpa [T] using hTw.fst_nhds.fst_nhds
    have h2 : Tendsto (fun n => σ.continuousExtension τ (m + 2) (m + 1) B (w n)) atTop (𝓝 b) := by
      simpa [T] using hTw.fst_nhds.snd_nhds
    have hA1 : σ.continuousExtension σ' (m + 1) m A c = σ'.inclusion (m + 1) m a := by
      refine tendsto_nhds_unique (((σ.continuousExtension σ' (m + 1) m A).continuous.tendsto c).comp h3) ?_
      simp only [Function.comp_def, eA']
      exact ((σ'.inclusion (m + 1) m).continuous.tendsto a).comp h1
    have hB1 : σ.continuousExtension τ (m + 1) m B c = τ.inclusion (m + 1) m b := by
      refine tendsto_nhds_unique (((σ.continuousExtension τ (m + 1) m B).continuous.tendsto c).comp h3) ?_
      simp only [Function.comp_def, eB']
      exact ((τ.inclusion (m + 1) m).continuous.tendsto b).comp h2
    obtain ⟨z, hz⟩ := hreg c a b hA1 hB1
    refine ⟨z, ?_⟩
    have ha : σ.continuousExtension σ' (m + 2) (m + 1) A z = a := hi' (by rw [← eA', hz, hA1])
    have hb : σ.continuousExtension τ (m + 2) (m + 1) B z = b := hi'' (by rw [← eB', hz, hB1])
    simp only [T, ContinuousLinearMap.prod_apply, hz, ha, hb]
end
end LevelwiseConvergence
end MonopoleEquations
