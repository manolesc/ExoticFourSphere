import MonopoleEquations.ThickenedFiniteIndexSystems.LevelCompletion
import MonopoleEquations.ThickenedFiniteIndexSystems.CompletedScaleInclusion
open scoped Topology
noncomputable section
namespace MonopoleEquations
open InnerProductScale
namespace CompletedScaleRegularity

variable {SX SY SL SA ST : Type} [AddCommGroup SX] [Module ℝ SX] [AddCommGroup SY] [Module ℝ SY]
  [AddCommGroup SL] [Module ℝ SL] [AddCommGroup SA] [Module ℝ SA] [AddCommGroup ST] [Module ℝ ST]

section
variable [Fact ContinuousExtensionProperties] {𝒮 : ScaledGaugeSystem SX SY SL SA ST}

lemma isBoundedLinear_linearTerm (h : 𝒮.IsAdmissible) (t : ℝ) (m : ℕ) : 𝒮.configScale.IsBoundedLinear 𝒮.equationScale (m + 1) m (𝒮.linearTerm t) := (h.smoothFirstOrder_linearEquationTerm m).1 t

lemma isBoundedBilinear_quadraticTerm (h : 𝒮.IsAdmissible) (t : ℝ) (m : ℕ) (hm : 7 ≤ m) :
    𝒮.configScale.IsBoundedBilinear 𝒮.configScale 𝒮.equationScale (m + 1) (m + 1) m (𝒮.quadraticTerm t) :=
  isBoundedBilinear_mono _ _ _ _ ((h.quadraticTerm_isTameBilinear t (m + 1) (m + 1) (by omega) le_rfl).1) le_rfl le_rfl (Nat.le_succ m)

lemma isBoundedLinear_sliceOperator (h : 𝒮.IsAdmissible) (t : ℝ) (w : SX) (m : ℕ) (hm : 7 ≤ m) :
    𝒮.configScale.IsBoundedLinear 𝒮.infinitesimalScale (m + 1) m (𝒮.sliceOperator t w) := by
  have hE : 𝒮.configScale.IsBoundedLinear 𝒮.infinitesimalScale (m + 1) m (𝒮.sliceCorrection w) := by
    obtain ⟨C, hC⟩ := (h.sliceCorrection_isTameBilinear (m + 1) (m + 1) (by omega) le_rfl).1
    exact ⟨C * 𝒮.configScale.levelNorm (m + 1) w, fun v => (levelNorm_mono _ (Nat.le_succ m) _).trans (hC w v)⟩
  show 𝒮.configScale.IsBoundedLinear 𝒮.infinitesimalScale (m + 1) m (𝒮.sliceBaseOperator t + 𝒮.sliceCorrection w)
  exact isBoundedLinear_add _ _ _ _ ((h.smoothFirstOrder_linearGaugeFixingTerm m).1 t) hE
end

def PerturbedZeroSliceEquations (𝒮 : ScaledGaugeSystem SX SY SL SA ST) (t : ℝ) (w : SX) (g : ∀ m, 𝒮.configScale.CompletedLevel m → 𝒮.equationScale.CompletedLevel m) (m : ℕ)
    (x : 𝒮.configScale.CompletedLevel (m + 1)) : Prop :=
  𝒮.configScale.continuousExtension 𝒮.equationScale (m + 1) m (𝒮.linearTerm t) x + 𝒮.configScale.bilinearExtension 𝒮.configScale 𝒮.equationScale (m + 1) (m + 1) m (𝒮.quadraticTerm t) x x =
    𝒮.equationScale.inclusion (m + 1) m (g (m + 1) x - 𝒮.equationScale.toCompletedLevel (m + 1) (𝒮.constantTerm t)) ∧
  𝒮.configScale.continuousExtension 𝒮.infinitesimalScale (m + 1) m (𝒮.sliceOperator t w) x = 𝒮.infinitesimalScale.toCompletedLevel m (𝒮.sliceOperator t w w)

variable [Fact ContinuousExtensionProperties] [Fact InclusionProperties] [Fact EllipticRegularityBootstrap]

lemma exists_succ_lift_of_perturbedZeroSliceEquations {𝒮 : ScaledGaugeSystem SX SY SL SA ST} (h : 𝒮.IsAdmissible) (t : ℝ) (w : SX)
    (g : ∀ m, 𝒮.configScale.CompletedLevel m → 𝒮.equationScale.CompletedLevel m)
    (hg : ∀ m, 8 ≤ m → ∀ y, 𝒮.equationScale.inclusion (m + 1) m (g (m + 1) y) = g m (𝒮.configScale.inclusion (m + 1) m y))
    (m : ℕ) (hm : 7 ≤ m) (x : 𝒮.configScale.CompletedLevel (m + 1)) (hx : PerturbedZeroSliceEquations 𝒮 t w g m x) :
    ∃ x' : 𝒮.configScale.CompletedLevel (m + 1 + 1), 𝒮.configScale.inclusion (m + 1 + 1) (m + 1) x' = x ∧ PerturbedZeroSliceEquations 𝒮 t w g (m + 1) x' := by
  obtain ⟨x', hx'⟩ := ((Fact.out : EllipticRegularityBootstrap) SX SY SL SA ST 𝒮 h m hm ∅).1 t w x
    (g (m + 1) x - 𝒮.equationScale.toCompletedLevel (m + 1) (𝒮.constantTerm t)) (𝒮.infinitesimalScale.toCompletedLevel (m + 1) (𝒮.sliceOperator t w w)) hx.1
    (by rw [inclusion_toCompletedLevel _ (Nat.le_succ m)]; exact hx.2)
  refine ⟨x', hx', ?_, ?_⟩
  · apply inclusion_injective 𝒮.equationScale h.equation_isAdmissible.hasInjectiveInclusion (Nat.le_succ m)
    rw [map_add, inclusion_continuousExtension_succ _ _ _ (isBoundedLinear_linearTerm h t (m + 1)) (isBoundedLinear_linearTerm h t m),
      inclusion_bilinearExtension_succ _ _ _ (isBoundedBilinear_quadraticTerm h t (m + 1) (by omega)) (isBoundedBilinear_quadraticTerm h t m hm), hx', hx.1]
    congr 1
    rw [map_sub, hg (m + 1) (by omega), hx', inclusion_toCompletedLevel _ (Nat.le_succ (m + 1))]
  · apply inclusion_injective 𝒮.infinitesimalScale h.infinitesimalGauge_isAdmissible.hasInjectiveInclusion (Nat.le_succ m)
    rw [inclusion_continuousExtension_succ _ _ _ (isBoundedLinear_sliceOperator h t w (m + 1) (by omega)) (isBoundedLinear_sliceOperator h t w m hm), hx', hx.2,
      inclusion_toCompletedLevel _ (Nat.le_succ m)]

lemma exists_toCompletedLevel_eq_of_perturbedZeroSliceEquations {𝒮 : ScaledGaugeSystem SX SY SL SA ST} (h : 𝒮.IsAdmissible) (t : ℝ) (w : SX)
    (g : ∀ m, 𝒮.configScale.CompletedLevel m → 𝒮.equationScale.CompletedLevel m)
    (hg : ∀ m, 8 ≤ m → ∀ y, 𝒮.equationScale.inclusion (m + 1) m (g (m + 1) y) = g m (𝒮.configScale.inclusion (m + 1) m y))
    (k : ℕ) (hk : 7 ≤ k) (x : 𝒮.configScale.CompletedLevel (k + 1)) (hx : PerturbedZeroSliceEquations 𝒮 t w g k x) : ∃ s, 𝒮.configScale.toCompletedLevel (k + 1) s = x := by
  have key : ∀ m, k ≤ m → ∃ y : 𝒮.configScale.CompletedLevel (m + 1), 𝒮.configScale.inclusion (m + 1) (k + 1) y = x ∧ PerturbedZeroSliceEquations 𝒮 t w g m y := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => exact ⟨x, inclusion_self_apply _ _ _, hx⟩
    | succ m hm ih =>
      obtain ⟨y, hy, hE⟩ := ih
      obtain ⟨y', hy', hE'⟩ := exists_succ_lift_of_perturbedZeroSliceEquations h t w g hg m (by omega) y hE
      exact ⟨y', by rw [← inclusion_inclusion 𝒮.configScale (l := m + 1) (by omega) (by omega) y', hy', hy], hE'⟩
  apply ((Fact.out : InclusionProperties) SX 𝒮.configScale).2.2.1 h.config_isAdmissible.hasInjectiveInclusion h.config_isAdmissible.isCompleteAllLevels (k + 1) x
  intro m hm
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
  obtain ⟨y, hy, -⟩ := key j (by omega)
  exact ⟨y, hy⟩

end CompletedScaleRegularity
end MonopoleEquations
