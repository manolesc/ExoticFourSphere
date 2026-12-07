import MonopoleEquations.ThickenedFiniteIndexSystems.ThickeningAugmentation
open scoped Topology ContDiff RealInnerProductSpace
noncomputable section
namespace MonopoleEquations
namespace ScaleExtensionToTarget
open InnerProductScale
variable {SX S A A' : Type} [AddCommGroup SX] [Module ℝ SX] [AddCommGroup S] [Module ℝ S]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup A'] [NormedSpace ℝ A']

theorem toCompletedLevel_denseRange [Fact ContinuousExtensionProperties] (σ : InnerProductScale S) (k : ℕ) : DenseRange (σ.toCompletedLevel k) :=
  ((Fact.out : ContinuousExtensionProperties) S σ S σ k k).2.2.1

theorem inclusion_toCompletedLevel [Fact ContinuousExtensionProperties] (σ : InnerProductScale S) {j k : ℕ} (h : k ≤ j) (u : S) :
    σ.inclusion j k (σ.toCompletedLevel j u) = σ.toCompletedLevel k u :=
  (((Fact.out : ContinuousExtensionProperties) S σ S σ j k).2.2.2.2.2.1 h).1 u

theorem inner_toCompletedLevel [Fact ContinuousExtensionProperties] (σ : InnerProductScale S) (k : ℕ) (u v : S) :
    ⟪σ.toCompletedLevel k u, σ.toCompletedLevel k v⟫ = σ.innerForm k u v :=
  ((Fact.out : ContinuousExtensionProperties) S σ S σ k k).2.1 u v

theorem continuous_of_isSmoothExtensionInto {σX : InnerProductScale SX} {m : ℕ} {κ : ℝ → SX → A} {f : ℝ → σX.CompletedLevel m → A}
    (hf : σX.IsSmoothExtensionInto m κ f) (t : ℝ) : Continuous (f t) :=
  hf.1.continuous.comp (continuous_const.prodMk continuous_id)

theorem isSmoothExtensionInto_smoothExtensionInto {σX : InnerProductScale SX} {m : ℕ} {κ : ℝ → SX → A}
    (hκ : σX.HasSmoothExtensionsInto κ) (hm : 8 ≤ m) : σX.IsSmoothExtensionInto m κ (σX.smoothExtensionInto m κ) := by
  have h := hκ m hm
  unfold InnerProductScale.smoothExtensionInto
  rw [dif_pos h]
  exact h.choose_spec

theorem smoothExtensionInto_succ_eq_comp_inclusion [Fact ContinuousExtensionProperties] {σX : InnerProductScale SX} {m : ℕ} {κ : ℝ → SX → A}
    (hκ : σX.HasSmoothExtensionsInto κ) (hm : 8 ≤ m) (t : ℝ) (y : σX.CompletedLevel (m + 1)) :
    σX.smoothExtensionInto (m + 1) κ t y = σX.smoothExtensionInto m κ t (σX.inclusion (m + 1) m y) := by
  have h1 := isSmoothExtensionInto_smoothExtensionInto hκ (show 8 ≤ m + 1 by omega)
  have h0 := isSmoothExtensionInto_smoothExtensionInto hκ hm
  have key : σX.smoothExtensionInto (m + 1) κ t = fun y => σX.smoothExtensionInto m κ t (σX.inclusion (m + 1) m y) := by
    refine (toCompletedLevel_denseRange σX (m + 1)).equalizer (continuous_of_isSmoothExtensionInto h1 t)
      ((continuous_of_isSmoothExtensionInto h0 t).comp (σX.inclusion (m + 1) m).continuous) (funext fun u => ?_)
    simp only [Function.comp_apply]
    rw [h1.2, inclusion_toCompletedLevel σX (Nat.le_succ m), h0.2]
  exact congrFun key y

end ScaleExtensionToTarget
open ScaleExtensionToTarget

theorem smoothExtensionClosedUnderOperations [Fact ContinuousExtensionProperties] : SmoothExtensionClosedUnderOperations := by
  intro SX _ _ σX S _ _ σ A A' _ _ _ _
  refine ⟨fun κ hκ => ⟨fun m hm => ⟨isSmoothExtensionInto_smoothExtensionInto hκ hm, fun t y => smoothExtensionInto_succ_eq_comp_inclusion hκ hm t y⟩,
      fun φ hφ m hm => ?_⟩, ?_, ?_, ?_⟩
  · obtain ⟨f, hf, hfe⟩ := hκ m hm
    exact ⟨fun t x => φ (f t x), hφ.comp hf, fun t u => by beta_reduce; rw [hfe]⟩
  · intro n κ hκ m hm
    choose f hf using fun i => hκ i m hm
    exact ⟨fun t x i => f i t x, contDiff_pi.2 fun i => (hf i).1,
      fun t u => funext fun i => (hf i).2 t u⟩
  · intro a F ha hF m hm
    obtain ⟨b, hb, hbe⟩ := ha m hm
    obtain ⟨f, hf, hfe⟩ := hF m hm
    refine ⟨fun t x => b t x • f t x, hb.smul hf, fun t u => ?_⟩
    beta_reduce
    rw [hbe, hfe, map_smul]
  · intro F F' hF hF' m hm
    obtain ⟨f, hf, hfe⟩ := hF m hm
    obtain ⟨g, hg, hge⟩ := hF' m hm
    refine ⟨fun t x => ⟪σ.inclusion m 0 (f t x), σ.inclusion m 0 (g t x)⟫,
      (contDiff_const.clm_apply hf).inner ℝ (contDiff_const.clm_apply hg), fun t u => ?_⟩
    beta_reduce
    rw [hfe, hge, inclusion_toCompletedLevel σ (Nat.zero_le m), inclusion_toCompletedLevel σ (Nat.zero_le m), inner_toCompletedLevel]

instance instFactBilinearSmoothExtension [Fact ContinuousExtensionProperties] : Fact SmoothExtensionClosedUnderOperations := ⟨smoothExtensionClosedUnderOperations⟩

end MonopoleEquations
