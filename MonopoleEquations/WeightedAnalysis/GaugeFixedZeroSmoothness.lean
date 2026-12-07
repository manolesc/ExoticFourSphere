import MonopoleEquations.WeightedAnalysis.AlgebraicWellPosedness
import MonopoleEquations.WeightedAnalysis.CompletedLevelInclusions
open scoped Topology ContDiff
noncomputable section
namespace MonopoleEquations
open InnerProductScale
namespace GaugeFixedZeroRegularity

variable {SX SY SL SV SA ST : Type} [AddCommGroup SX] [Module ℝ SX] [AddCommGroup SY] [Module ℝ SY]
  [AddCommGroup SL] [Module ℝ SL] [AddCommGroup SV] [Module ℝ SV] [AddCommGroup SA] [Module ℝ SA]
  [AddCommGroup ST] [Module ℝ ST]

section
variable [Fact ContinuousExtensionProperties] {𝒮 : ScaledGaugeSliceSystem SX SY SL SV SA ST}

lemma isBoundedLinear_equationLinear (h : 𝒮.IsWellPosed) (t : ℝ) (m : ℕ) : 𝒮.configScale.IsBoundedLinear 𝒮.equationScale (m + 1) m (𝒮.equationLinear t) := (h.isSmoothFirstOrderPath_linearTerm m).1 t

lemma isBoundedBilinear_equationQuadratic (h : 𝒮.IsWellPosed) (t : ℝ) (m : ℕ) (hm : 7 ≤ m) :
    𝒮.configScale.IsBoundedBilinear 𝒮.configScale 𝒮.equationScale (m + 1) (m + 1) m (𝒮.equationQuadratic t) :=
  isBoundedBilinear_mono _ _ _ _ ((h.isTameBilinear_quadraticTerm t (m + 1) (m + 1) (by omega) le_rfl).1) le_rfl le_rfl (Nat.le_succ m)

lemma isBoundedLinear_gaugeFixing (h : 𝒮.IsWellPosed) (t : ℝ) (w : SX) (m : ℕ) (hm : 7 ≤ m) :
    𝒮.configScale.IsBoundedLinear 𝒮.sliceScale (m + 1) m (𝒮.gaugeFixing t w) := by
  have hE : 𝒮.configScale.IsBoundedLinear 𝒮.sliceScale (m + 1) m (𝒮.gaugeFixingQuadratic t w) := by
    obtain ⟨C, hC⟩ := (h.isTameBilinear_gaugeFixingQuadraticTerm t (m + 1) (m + 1) (by omega) le_rfl).1
    exact ⟨C * 𝒮.configScale.levelNorm (m + 1) w, fun v => (levelNorm_mono _ (Nat.le_succ m) _).trans (hC w v)⟩
  show 𝒮.configScale.IsBoundedLinear 𝒮.sliceScale (m + 1) m (𝒮.gaugeFixingLinear t + 𝒮.gaugeFixingQuadratic t w)
  exact isBoundedLinear_add _ _ _ _ ((h.isSmoothFirstOrderPath_gaugeFixing m).1 t) hE

lemma isSmoothExtension_smoothExtension {S S' : Type} [AddCommGroup S] [Module ℝ S] [AddCommGroup S'] [Module ℝ S']
    (σ : InnerProductScale S) (σ' : InnerProductScale S') (F : ℝ → S → S') (hF : σ.ExtendsSmoothly σ' F) (m : ℕ) (hm : 8 ≤ m) :
    σ.IsSmoothExtension σ' m F (σ.smoothExtension σ' m F) := by
  unfold InnerProductScale.smoothExtension
  rw [dif_pos (hF m hm)]
  exact (hF m hm).choose_spec

lemma inclusion_smoothExtension_succ {S S' : Type} [AddCommGroup S] [Module ℝ S] [AddCommGroup S'] [Module ℝ S']
    (σ : InnerProductScale S) (σ' : InnerProductScale S') (F : ℝ → S → S') (hF : σ.ExtendsSmoothly σ' F) (m : ℕ) (hm : 8 ≤ m)
    (t : ℝ) (y : σ.CompletedLevel (m + 1)) :
    σ'.inclusion (m + 1) m (σ.smoothExtension σ' (m + 1) F t y) = σ.smoothExtension σ' m F t (σ.inclusion (m + 1) m y) := by
  have h1 := isSmoothExtension_smoothExtension σ σ' F hF (m + 1) (by omega)
  have h0 := isSmoothExtension_smoothExtension σ σ' F hF m hm
  have c1 : Continuous (σ.smoothExtension σ' (m + 1) F t) :=
    h1.1.continuous.comp (continuous_const.prodMk continuous_id)
  have c0 : Continuous (σ.smoothExtension σ' m F t) :=
    h0.1.continuous.comp (continuous_const.prodMk continuous_id)
  refine (denseRange_toCompletedLevel σ (m + 1)).induction_on y
    (isClosed_eq ((σ'.inclusion (m + 1) m).continuous.comp c1) (c0.comp (σ.inclusion (m + 1) m).continuous))
    fun u => ?_
  rw [h1.2, inclusion_toCompletedLevel _ (Nat.le_succ m), inclusion_toCompletedLevel _ (Nat.le_succ m), h0.2]
end

def IsGaugeFixedPerturbedZero (𝒮 : ScaledGaugeSliceSystem SX SY SL SV SA ST) (t : ℝ) (w : SX) (g : ∀ m, 𝒮.configScale.CompletedLevel m → 𝒮.equationScale.CompletedLevel m) (m : ℕ)
    (x : 𝒮.configScale.CompletedLevel (m + 1)) : Prop :=
  𝒮.configScale.continuousExtension 𝒮.equationScale (m + 1) m (𝒮.equationLinear t) x + 𝒮.configScale.bilinearExtension 𝒮.configScale 𝒮.equationScale (m + 1) (m + 1) m (𝒮.equationQuadratic t) x x =
    𝒮.equationScale.inclusion (m + 1) m (g (m + 1) x - 𝒮.equationScale.toCompletedLevel (m + 1) (𝒮.equationConst t)) ∧
  𝒮.configScale.continuousExtension 𝒮.sliceScale (m + 1) m (𝒮.gaugeFixing t w) x = 𝒮.sliceScale.toCompletedLevel m (𝒮.gaugeFixing t w w)

variable [Fact ContinuousExtensionProperties] [Fact InclusionProperties] [Fact SliceSystemBootstrap]

lemma exists_succ_of_isGaugeFixedPerturbedZero {𝒮 : ScaledGaugeSliceSystem SX SY SL SV SA ST} (h : 𝒮.IsWellPosed) (t : ℝ) (w : SX)
    (g : ∀ m, 𝒮.configScale.CompletedLevel m → 𝒮.equationScale.CompletedLevel m)
    (hg : ∀ m, 8 ≤ m → ∀ y, 𝒮.equationScale.inclusion (m + 1) m (g (m + 1) y) = g m (𝒮.configScale.inclusion (m + 1) m y))
    (m : ℕ) (hm : 7 ≤ m) (x : 𝒮.configScale.CompletedLevel (m + 1)) (hx : IsGaugeFixedPerturbedZero 𝒮 t w g m x) :
    ∃ x' : 𝒮.configScale.CompletedLevel (m + 1 + 1), 𝒮.configScale.inclusion (m + 1 + 1) (m + 1) x' = x ∧ IsGaugeFixedPerturbedZero 𝒮 t w g (m + 1) x' := by
  obtain ⟨x', hx'⟩ := ((Fact.out : SliceSystemBootstrap) SX SY SL SV SA ST 𝒮 h m hm ∅).1 t w x
    (g (m + 1) x - 𝒮.equationScale.toCompletedLevel (m + 1) (𝒮.equationConst t)) (𝒮.sliceScale.toCompletedLevel (m + 1) (𝒮.gaugeFixing t w w)) hx.1
    (by rw [inclusion_toCompletedLevel _ (Nat.le_succ m)]; exact hx.2)
  refine ⟨x', hx', ?_, ?_⟩
  · apply inclusion_injective 𝒮.equationScale h.isAdmissible_equation.hasInjectiveInclusion (Nat.le_succ m)
    rw [map_add, inclusion_continuousExtension_succ _ _ _ (isBoundedLinear_equationLinear h t (m + 1)) (isBoundedLinear_equationLinear h t m),
      inclusion_bilinearExtension_succ _ _ _ (isBoundedBilinear_equationQuadratic h t (m + 1) (by omega)) (isBoundedBilinear_equationQuadratic h t m hm), hx', hx.1]
    congr 1
    rw [map_sub, hg (m + 1) (by omega), hx', inclusion_toCompletedLevel _ (Nat.le_succ (m + 1))]
  · apply inclusion_injective 𝒮.sliceScale h.isAdmissible_gaugeFixing.hasInjectiveInclusion (Nat.le_succ m)
    rw [inclusion_continuousExtension_succ _ _ _ (isBoundedLinear_gaugeFixing h t w (m + 1) (by omega)) (isBoundedLinear_gaugeFixing h t w m hm), hx', hx.2,
      inclusion_toCompletedLevel _ (Nat.le_succ m)]

lemma exists_toCompletedLevel_eq_of_isGaugeFixedPerturbedZero {𝒮 : ScaledGaugeSliceSystem SX SY SL SV SA ST} (h : 𝒮.IsWellPosed) (t : ℝ) (w : SX)
    (g : ∀ m, 𝒮.configScale.CompletedLevel m → 𝒮.equationScale.CompletedLevel m)
    (hg : ∀ m, 8 ≤ m → ∀ y, 𝒮.equationScale.inclusion (m + 1) m (g (m + 1) y) = g m (𝒮.configScale.inclusion (m + 1) m y))
    (x : 𝒮.configScale.CompletedLevel (7 + 1)) (hx : IsGaugeFixedPerturbedZero 𝒮 t w g 7 x) : ∃ s, 𝒮.configScale.toCompletedLevel (7 + 1) s = x := by
  have key : ∀ m, 7 ≤ m → ∃ y : 𝒮.configScale.CompletedLevel (m + 1), 𝒮.configScale.inclusion (m + 1) (7 + 1) y = x ∧ IsGaugeFixedPerturbedZero 𝒮 t w g m y := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => exact ⟨x, inclusion_self_apply _ _ _, hx⟩
    | succ m hm ih =>
      obtain ⟨y, hy, hE⟩ := ih
      obtain ⟨y', hy', hE'⟩ := exists_succ_of_isGaugeFixedPerturbedZero h t w g hg m hm y hE
      exact ⟨y', by rw [← inclusion_inclusion 𝒮.configScale (l := m + 1) (by omega) (by omega) y', hy', hy], hE'⟩
  apply ((Fact.out : InclusionProperties) SX 𝒮.configScale).2.2.1 h.isAdmissible_config.hasInjectiveInclusion h.isAdmissible_config.isCompleteAllLevels (7 + 1) x
  intro m hm
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  obtain ⟨y, hy, -⟩ := key k (by omega)
  exact ⟨y, hy⟩

end GaugeFixedZeroRegularity
end MonopoleEquations
