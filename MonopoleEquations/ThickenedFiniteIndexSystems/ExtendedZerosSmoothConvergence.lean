import MonopoleEquations.ThickenedFiniteIndexSystems.PerturbationLevelConvergence
open scoped Topology ContDiff
open Filter Set
noncomputable section
namespace MonopoleEquations
open LevelwiseConvergence PerturbationLevelConvergence

theorem extendedZerosConvergeSmoothly [Fact ContinuousExtensionProperties] [Fact InclusionProperties] : ExtendedZerosConvergeSmoothly := by
  intro SX SY SL SA ST _ _ _ _ _ _ _ _ _ _ 𝒮 h𝒮 k hk J G _ 𝒢 val _ q σ κ hok SW SP _ _ _ _ N Θ hΘ
    O₀ O₁ ε r T _ ix c ι l t u ξ χ t₁ u₁ ξ₁ χ₁ ht hev h1 h3 h4 hu hξ hχ
  have hev1 : ∀ᶠ n in l, 𝒮.equation (t n) (u n) + σ (t n) (u n) = Θ.perturbation (t n) (u n) (ξ n) ∧
      𝒮.sliceOperator (t n) c (u n - c) = 0 :=
    hev.mono fun n hn => ⟨hn.1.1, hn.2.2⟩
  have hev2 : ∀ᶠ n in l, Θ.kernelOperator (t n) (u n) (ξ n) = 0 := hev.mono fun n hn => hn.1.2.1
  have hev3 : ∀ᶠ n in l, Θ.kernelOperator (t n) (u n) (χ n) = 0 := hev.mono fun n hn => hn.2.1
  have hξ1 : ConvergesAtLevel Θ.sectionScale l (k + 1) (fun n => (ξ n).1) ξ₁.1 := hξ.fst_nhds
  have hξ2 : Tendsto (fun n => (ξ n).2) l (𝓝 ξ₁.2) := hξ.snd_nhds
  have hχ1 : ConvergesAtLevel Θ.sectionScale l (k + 1) (fun n => (χ n).1) χ₁.1 := hχ.fst_nhds
  have hχ2 : Tendsto (fun n => (χ n).2) l (𝓝 χ₁.2) := hχ.snd_nhds
  have key : ∀ j, ConvergesAtLevel 𝒮.configScale l (k + j + 1) u u₁ ∧ ConvergesAtLevel Θ.sectionScale l (k + j + 1) (fun n => (ξ n).1) ξ₁.1 ∧
      ConvergesAtLevel Θ.sectionScale l (k + j + 1) (fun n => (χ n).1) χ₁.1 := by
    intro j
    induction j with
    | zero => exact ⟨hu, hξ1, hχ1⟩
    | succ j ih =>
      obtain ⟨a, b, d⟩ := ih
      exact ⟨convergesAtLevel_succ_of_perturbation_eq 𝒮 h𝒮 Θ hΘ σ hok.perturbation_extendsSmoothly (k + j) (by omega) c ht hev1 h1.1 h4 a b hξ2,
        convergesAtLevel_add_two_of_kernelOperator_eq_zero 𝒮 h𝒮 Θ hΘ (k + j) (by omega) ht hev2 h1.2.1 a b hξ2,
        convergesAtLevel_add_two_of_kernelOperator_eq_zero 𝒮 h𝒮 Θ hΘ (k + j) (by omega) ht hev3 h3 a d hχ2⟩
  refine ⟨fun m => ?_, fun m => ?_, fun m => ?_⟩
  · exact (convergesAtLevel_iff _ _ _ _).1 (convergesAtLevel_mono (by omega : m ≤ k + m + 1) (key m).1)
  · exact (convergesAtLevel_iff _ _ _ _).1 (convergesAtLevel_mono (by omega : m ≤ k + m + 1) (key m).2.1)
  · exact (convergesAtLevel_iff _ _ _ _).1 (convergesAtLevel_mono (by omega : m ≤ k + m + 1) (key m).2.2)

instance instFactExtendedZerosConvergeSmoothly [Fact ContinuousExtensionProperties] [Fact InclusionProperties] : Fact ExtendedZerosConvergeSmoothly :=
  ⟨extendedZerosConvergeSmoothly⟩
end MonopoleEquations
