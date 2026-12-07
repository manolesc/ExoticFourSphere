import MonopoleEquations.ThickenedFiniteIndexSystems.ThickeningData
open scoped Topology ContDiff
noncomputable section
namespace MonopoleEquations
namespace ScaleExtensionBetweenScales
open InnerProductScale
variable {SX S S' S'' : Type} [AddCommGroup SX] [Module ℝ SX] [AddCommGroup S] [Module ℝ S]
  [AddCommGroup S'] [Module ℝ S'] [AddCommGroup S''] [Module ℝ S'']

theorem denseRange_toCompletedLevel [Fact ContinuousExtensionProperties] (σ : InnerProductScale S) (k : ℕ) : DenseRange (σ.toCompletedLevel k) :=
  ((Fact.out : ContinuousExtensionProperties) S σ S σ k k).2.2.1

theorem inclusion_toCompletedLevel [Fact ContinuousExtensionProperties] (σ : InnerProductScale S) {j k : ℕ} (h : k ≤ j) (u : S) :
    σ.inclusion j k (σ.toCompletedLevel j u) = σ.toCompletedLevel k u :=
  (((Fact.out : ContinuousExtensionProperties) S σ S σ j k).2.2.2.2.2.1 h).1 u

theorem continuousExtension_toCompletedLevel [Fact ContinuousExtensionProperties] (σ : InnerProductScale S) (σ' : InnerProductScale S') {j k : ℕ} {P : S →ₗ[ℝ] S'}
    (hP : σ.IsBoundedLinear σ' j k P) (u : S) : σ.continuousExtension σ' j k P (σ.toCompletedLevel j u) = σ'.toCompletedLevel k (P u) :=
  ((Fact.out : ContinuousExtensionProperties) S σ S' σ' j k).2.2.2.2.2.2.2.1 P hP u

theorem bilinearExtension_toCompletedLevel [Fact ContinuousExtensionProperties] (σ : InnerProductScale S) (σ' : InnerProductScale S') (σ'' : InnerProductScale S'') {i j k : ℕ}
    {Q : S →ₗ[ℝ] S' →ₗ[ℝ] S''} (hQ : σ.IsBoundedBilinear σ' σ'' i j k Q) (u : S) (v : S') :
    σ.bilinearExtension σ' σ'' i j k Q (σ.toCompletedLevel i u) (σ'.toCompletedLevel j v) = σ''.toCompletedLevel k (Q u v) :=
  (((Fact.out : ContinuousExtensionProperties) S σ S' σ' i j).2.2.2.2.2.2.2.2.2.2.2 S'' σ'' k).2.1 Q hQ u v

theorem continuous_of_isSmoothExtension {σX : InnerProductScale SX} {σ : InnerProductScale S} {m : ℕ} {F : ℝ → SX → S}
    {f : ℝ → σX.CompletedLevel m → σ.CompletedLevel m} (hf : σX.IsSmoothExtension σ m F f) (t : ℝ) : Continuous (f t) :=
  hf.1.continuous.comp (continuous_const.prodMk continuous_id)

theorem isSmoothExtension_smoothExtension {σX : InnerProductScale SX} {σ : InnerProductScale S} {m : ℕ} {F : ℝ → SX → S}
    (hF : σX.ExtendsSmoothly σ F) (hm : 8 ≤ m) : σX.IsSmoothExtension σ m F (σX.smoothExtension σ m F) := by
  have h := hF m hm
  unfold InnerProductScale.smoothExtension
  rw [dif_pos h]
  exact h.choose_spec

theorem isSmoothExtension_unique [Fact ContinuousExtensionProperties] {σX : InnerProductScale SX} {σ : InnerProductScale S} {m : ℕ} {F : ℝ → SX → S}
    {f g : ℝ → σX.CompletedLevel m → σ.CompletedLevel m} (hf : σX.IsSmoothExtension σ m F f) (hg : σX.IsSmoothExtension σ m F g) : f = g := by
  funext t
  refine (denseRange_toCompletedLevel σX m).equalizer (continuous_of_isSmoothExtension hf t) (continuous_of_isSmoothExtension hg t) (funext fun u => ?_)
  simp only [Function.comp_apply]
  rw [hf.2, hg.2]

theorem inclusion_smoothExtension [Fact ContinuousExtensionProperties] {σX : InnerProductScale SX} {σ : InnerProductScale S} {m : ℕ} {F : ℝ → SX → S}
    (hF : σX.ExtendsSmoothly σ F) (hm : 8 ≤ m) (t : ℝ) (y : σX.CompletedLevel (m + 1)) :
    σ.inclusion (m + 1) m (σX.smoothExtension σ (m + 1) F t y) = σX.smoothExtension σ m F t (σX.inclusion (m + 1) m y) := by
  have h1 := isSmoothExtension_smoothExtension hF (show 8 ≤ m + 1 by omega)
  have h0 := isSmoothExtension_smoothExtension hF hm
  have key : (fun y => σ.inclusion (m + 1) m (σX.smoothExtension σ (m + 1) F t y)) =
      fun y => σX.smoothExtension σ m F t (σX.inclusion (m + 1) m y) := by
    refine (denseRange_toCompletedLevel σX (m + 1)).equalizer
      ((σ.inclusion (m + 1) m).continuous.comp (continuous_of_isSmoothExtension h1 t))
      ((continuous_of_isSmoothExtension h0 t).comp (σX.inclusion (m + 1) m).continuous) (funext fun u => ?_)
    simp only [Function.comp_apply]
    rw [h1.2, inclusion_toCompletedLevel σ (Nat.le_succ m), inclusion_toCompletedLevel σX (Nat.le_succ m), h0.2]
  exact congrFun key y

end ScaleExtensionBetweenScales
open ScaleExtensionBetweenScales

theorem smoothLiftCalculus_of_continuousExtensionProperties [Fact ContinuousExtensionProperties] : SmoothLiftCalculus := by
  intro SX _ _ σX S _ _ σ S' _ _ σ' S'' _ _ σ''
  refine ⟨fun F hF m hm => ⟨isSmoothExtension_smoothExtension hF hm, fun f hf => isSmoothExtension_unique hf (isSmoothExtension_smoothExtension hF hm),
      fun t y => inclusion_smoothExtension hF hm t y⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro m _
    exact ⟨fun _ x => x, contDiff_snd, fun _ _ => rfl⟩
  · intro f hf m _
    exact ⟨fun t _ => σ.toCompletedLevel m (f t), (hf m).comp contDiff_fst, fun _ _ => rfl⟩
  · intro F F' hF hF' m hm
    obtain ⟨f, hf, hfe⟩ := hF m hm
    obtain ⟨g, hg, hge⟩ := hF' m hm
    refine ⟨fun t x => f t x + g t x, hf.add hg, fun t u => ?_⟩
    beta_reduce
    rw [hfe, hge, map_add]
  · intro F K hF hK m hm
    obtain ⟨f, hf, hfe⟩ := hF m hm
    refine ⟨fun t x => σ.continuousExtension σ' m m (K t) (f t x),
      ((hK m).2.comp contDiff_fst).clm_apply hf, fun t u => ?_⟩
    beta_reduce
    rw [hfe]
    exact continuousExtension_toCompletedLevel σ σ' ((hK m).1 t) _
  · intro F F' Q hF hF' hQ m hm
    obtain ⟨f, hf, hfe⟩ := hF m hm
    obtain ⟨g, hg, hge⟩ := hF' m hm
    refine ⟨fun t x => σ.bilinearExtension σ' σ'' m m m Q (f t x) (g t x),
      (contDiff_const.clm_apply hf).clm_apply hg, fun t u => ?_⟩
    beta_reduce
    rw [hfe, hge]
    exact bilinearExtension_toCompletedLevel σ σ' σ'' (hQ m m (by omega) le_rfl).1 _ _

instance instFactLiftProperties [Fact ContinuousExtensionProperties] : Fact SmoothLiftCalculus := ⟨smoothLiftCalculus_of_continuousExtensionProperties⟩

end MonopoleEquations
