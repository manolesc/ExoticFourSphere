import MonopoleEquations.WeightedAnalysis.FirstOrderOperatorIntegrability
open scoped Topology RealInnerProductSpace ContDiff
open Filter MeasureTheory
noncomputable section
namespace MonopoleEquations
namespace FirstOrderCoercivity
open WeightedPuncturedPlane

section
variable {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W']
  [InnerProductSpace ℝ W']

theorem indicator_eventuallyEq_of_eq_zero_on_annulus {f : ℂ → W} (hann : ∀ w : ℂ, 1 / 4 ≤ ‖w‖ → ‖w‖ ≤ 1 → f w = 0) (z : ℂ) :
    (z ∈ {w : ℂ | ‖w‖ < 1 / 2} → {w : ℂ | ‖w‖ < 1 / 2}.indicator f =ᶠ[𝓝 z] f ∧
      {w : ℂ | ‖w‖ < 1 / 2}ᶜ.indicator f =ᶠ[𝓝 z] 0) ∧
    (z ∉ {w : ℂ | ‖w‖ < 1 / 2} → {w : ℂ | ‖w‖ < 1 / 2}.indicator f =ᶠ[𝓝 z] 0 ∧
      {w : ℂ | ‖w‖ < 1 / 2}ᶜ.indicator f =ᶠ[𝓝 z] f) := by
  have ho : IsOpen {w : ℂ | ‖w‖ < 1 / 2} := isOpen_lt continuous_norm continuous_const
  have ho' : IsOpen {w : ℂ | 1 / 4 < ‖w‖} := isOpen_lt continuous_const continuous_norm
  refine ⟨fun hz => ⟨?_, ?_⟩, fun hz => ⟨?_, ?_⟩⟩
  · filter_upwards [ho.mem_nhds hz] with w hw
    exact Set.indicator_of_mem (show w ∈ {w : ℂ | ‖w‖ < 1 / 2} from hw) f
  · filter_upwards [ho.mem_nhds hz] with w hw
    exact Set.indicator_of_notMem (show w ∉ {w : ℂ | ‖w‖ < 1 / 2}ᶜ from fun h => h hw) f
  · have hz' : z ∈ {w : ℂ | 1 / 4 < ‖w‖} := by
      have : ¬ ‖z‖ < 1 / 2 := hz
      show 1 / 4 < ‖z‖; linarith [not_lt.mp this]
    filter_upwards [ho'.mem_nhds hz'] with w hw
    have hw' : 1 / 4 < ‖w‖ := hw
    by_cases h : ‖w‖ < 1 / 2
    · rw [Set.indicator_of_mem (show w ∈ {w : ℂ | ‖w‖ < 1 / 2} from h)]
      exact hann w hw'.le (by linarith)
    · rw [Set.indicator_of_notMem (show w ∉ {w : ℂ | ‖w‖ < 1 / 2} from h)]; rfl
  · have hz' : z ∈ {w : ℂ | 1 / 4 < ‖w‖} := by
      have : ¬ ‖z‖ < 1 / 2 := hz
      show 1 / 4 < ‖z‖; linarith [not_lt.mp this]
    filter_upwards [ho'.mem_nhds hz'] with w hw
    have hw' : 1 / 4 < ‖w‖ := hw
    by_cases h : ‖w‖ < 1 / 2
    · rw [Set.indicator_of_notMem (show w ∉ {w : ℂ | ‖w‖ < 1 / 2}ᶜ from fun h' => h' h)]
      exact (hann w hw'.le (by linarith)).symm
    · rw [Set.indicator_of_mem (show w ∈ {w : ℂ | ‖w‖ < 1 / 2}ᶜ from h)]

theorem isCoercive_of_isCoerciveOn_innerDisk_outsideUnitDisk (hT : ScaledDerivBoundedCalculus) (hJ : ScaledJetCalculus) (σ : W →L[ℝ] W) (γ : Fin 2 → W →L[ℝ] W')
    {B : ℂ → W →L[ℝ] W'} (hB : IsScaledDerivBounded 0 B) (h1 : IsCoerciveOn innerDisk σ γ B) (h2 : IsCoerciveOn outsideUnitDisk σ γ B) :
    IsGloballyCoercive σ γ B := by
  obtain ⟨R1, c1, hc1, H1⟩ := h1
  obtain ⟨R2, c2, hc2, H2⟩ := h2
  refine ⟨max (max R1 R2) 5, min c1 c2, lt_min hc1 hc2, fun f hf hsupp => ?_⟩
  have hf' : IsRapidlyDecaying f ∧ f 0 = 0 ∧ ∀ z, f z = σ (f (-z)) := hf
  have hann : ∀ w : ℂ, 1 / 4 ≤ ‖w‖ → ‖w‖ ≤ 1 → f w = 0 := fun w ha hb => by
    by_contra hne
    have := (hsupp w hne).1
    have := slowWeight_le_five w ha hb
    have := le_max_right (max R1 R2) 5
    linarith
  have hsm : MeasurableSet {w : ℂ | ‖w‖ < 1 / 2} :=
    (isOpen_lt continuous_norm continuous_const).measurableSet
  set s : Set ℂ := {w : ℂ | ‖w‖ < 1 / 2} with hs
  have hloc := indicator_eventuallyEq_of_eq_zero_on_annulus hann
  have hm : ∀ z, (-z ∈ s ↔ z ∈ s) := fun z => by simp [hs, norm_neg]
  have hR1 : ∀ z, f z ≠ 0 → R1 < slowWeight z := fun z hz =>
    lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) (hsupp z hz).1
  have hR2 : ∀ z, f z ≠ 0 → R2 < slowWeight z := fun z hz =>
    lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) (hsupp z hz).1
  have hS1 : s.indicator f ∈ rapidEquivariantSubmodule σ := by
    refine (⟨isRapidlyDecaying_of_locally_eq_or_zero hJ hf'.1 fun z => ?_, ?_, fun z => ?_⟩ :
      IsRapidlyDecaying (s.indicator f) ∧ s.indicator f 0 = 0 ∧ ∀ z, s.indicator f z = σ (s.indicator f (-z)))
    · by_cases hz : z ∈ s
      · exact Or.inl ((hloc z).1 hz).1
      · exact Or.inr ((hloc z).2 hz).1
    · simp [Set.indicator_apply, hf'.2.1]
    · by_cases h : z ∈ s
      · rw [Set.indicator_of_mem h, Set.indicator_of_mem ((hm z).mpr h)]; exact hf'.2.2 z
      · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (mt (hm z).mp h), map_zero]
  have hS2 : sᶜ.indicator f ∈ rapidEquivariantSubmodule σ := by
    refine (⟨isRapidlyDecaying_of_locally_eq_or_zero hJ hf'.1 fun z => ?_, ?_, fun z => ?_⟩ :
      IsRapidlyDecaying (sᶜ.indicator f) ∧ sᶜ.indicator f 0 = 0 ∧ ∀ z, sᶜ.indicator f z = σ (sᶜ.indicator f (-z)))
    · by_cases hz : z ∈ s
      · exact Or.inr ((hloc z).1 hz).2
      · exact Or.inl ((hloc z).2 hz).2
    · simp [Set.indicator_apply, hf'.2.1]
    · by_cases h : z ∈ s
      · rw [Set.indicator_of_notMem (show z ∉ sᶜ from fun h' => h' h),
          Set.indicator_of_notMem (show -z ∉ sᶜ from fun h' => h' ((hm z).mpr h)),
          map_zero]
      · rw [Set.indicator_of_mem h, Set.indicator_of_mem (mt (hm z).mp h)]; exact hf'.2.2 z
  have E1 := H1 _ hS1 fun z hz => by
    have hzs : z ∈ s := by by_contra h; exact hz (Set.indicator_of_notMem h f)
    have hfz : f z ≠ 0 := by rwa [Set.indicator_of_mem hzs] at hz
    refine ⟨hR1 z hfz, ?_⟩
    show ‖z‖ < 1 / 4
    by_contra h
    exact hfz (hann z (not_lt.mp h) (by simp only [hs, Set.mem_ofPred_eq] at hzs; linarith))
  have E2 := H2 _ hS2 fun z hz => by
    have hzs : z ∈ sᶜ := by by_contra h; exact hz (Set.indicator_of_notMem h f)
    have hfz : f z ≠ 0 := by rwa [Set.indicator_of_mem hzs] at hz
    refine ⟨hR2 z hfz, ?_⟩
    show 1 < ‖z‖
    by_contra h
    simp only [hs, Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt] at hzs
    exact hfz (hann z (by linarith) (not_lt.mp h))
  have hI1 : weightedNormIntegrand 0 0 (s.indicator f) = s.indicator (weightedNormIntegrand 0 0 f) := by
    funext z
    by_cases h : z ∈ s
    · rw [Set.indicator_of_mem h, weightedNormIntegrand_zero_zero, weightedNormIntegrand_zero_zero, Set.indicator_of_mem h]
    · rw [Set.indicator_of_notMem h, weightedNormIntegrand_zero_zero, Set.indicator_of_notMem h]; simp
  have hI2 : weightedNormIntegrand 0 0 (sᶜ.indicator f) = sᶜ.indicator (weightedNormIntegrand 0 0 f) := by
    funext z
    by_cases h : z ∈ sᶜ
    · rw [Set.indicator_of_mem h, weightedNormIntegrand_zero_zero, weightedNormIntegrand_zero_zero, Set.indicator_of_mem h]
    · rw [Set.indicator_of_notMem h, weightedNormIntegrand_zero_zero, Set.indicator_of_notMem h]; simp
  have hL1 : weightedNormIntegrand 0 0 (firstOrderOperator γ B (s.indicator f)) = s.indicator (weightedNormIntegrand 0 0 (firstOrderOperator γ B f)) := by
    funext z
    by_cases h : z ∈ s
    · rw [Set.indicator_of_mem h, weightedNormIntegrand_zero_zero, weightedNormIntegrand_zero_zero, firstOrderOperator_congr γ B ((hloc z).1 h).1]
    · rw [Set.indicator_of_notMem h, weightedNormIntegrand_zero_zero, firstOrderOperator_congr γ B ((hloc z).2 h).1, firstOrderOperator_zero]; simp
  have hL2 : weightedNormIntegrand 0 0 (firstOrderOperator γ B (sᶜ.indicator f)) = sᶜ.indicator (weightedNormIntegrand 0 0 (firstOrderOperator γ B f)) := by
    funext z
    by_cases h : z ∈ s
    · rw [Set.indicator_of_notMem (show z ∉ sᶜ from fun h' => h' h), weightedNormIntegrand_zero_zero,
        firstOrderOperator_congr γ B ((hloc z).1 h).2, firstOrderOperator_zero]; simp
    · rw [Set.indicator_of_mem (show z ∈ sᶜ from h), weightedNormIntegrand_zero_zero, weightedNormIntegrand_zero_zero, firstOrderOperator_congr γ B ((hloc z).2 h).2]
  have eF : weightedNormSq 0 0 (s.indicator f) + weightedNormSq 0 0 (sᶜ.indicator f) = weightedNormSq 0 0 f := by
    unfold weightedNormSq
    rw [hI1, hI2, integral_indicator hsm, integral_indicator hsm.compl]
    exact integral_add_compl hsm (integrable_weightedNormIntegrand_of_isRapidlyDecaying hT hf'.1)
  have eL : weightedNormSq 0 0 (firstOrderOperator γ B (s.indicator f)) + weightedNormSq 0 0 (firstOrderOperator γ B (sᶜ.indicator f)) = weightedNormSq 0 0 (firstOrderOperator γ B f) := by
    unfold weightedNormSq
    rw [hL1, hL2, integral_indicator hsm, integral_indicator hsm.compl]
    exact integral_add_compl hsm (integrable_weightedNormIntegrand_firstOrderOperator hT γ hB hf'.1)
  have n1 : 0 ≤ weightedNormSq 0 0 (s.indicator f) := integral_nonneg fun z => by rw [weightedNormIntegrand_zero_zero]; positivity
  have n2 : 0 ≤ weightedNormSq 0 0 (sᶜ.indicator f) := integral_nonneg fun z => by rw [weightedNormIntegrand_zero_zero]; positivity
  have m1 := mul_le_mul_of_nonneg_right (min_le_left c1 c2) n1
  have m2 := mul_le_mul_of_nonneg_right (min_le_right c1 c2) n2
  rw [← eF, ← eL, mul_add]
  linarith

theorem isCoerciveOn_of_norm_sub_le_eventually (hT : ScaledDerivBoundedCalculus) (σ : W →L[ℝ] W) (γ : Fin 2 → W →L[ℝ] W') (S : Set ℂ)
    {B B' : ℂ → W →L[ℝ] W'} (hB : IsScaledDerivBounded 0 B) (hB' : IsScaledDerivBounded 0 B')
    (hε : ∀ ε > (0 : ℝ), ∃ R, ∀ z ∈ originComplement, z ∈ S → R < slowWeight z → ‖B z - B' z‖ ≤ ε)
    (h : IsCoerciveOn S σ γ B) : IsCoerciveOn S σ γ B' := by
  obtain ⟨R, c, hc, H⟩ := h
  obtain ⟨R', hR'⟩ := hε (√c / 2) (by positivity)
  refine ⟨max R R', c / 4, by positivity, fun f hf hsupp => ?_⟩
  have hf' : IsRapidlyDecaying f ∧ f 0 = 0 ∧ ∀ z, f z = σ (f (-z)) := hf
  have H0 := H f hf fun z hz => ⟨lt_of_le_of_lt (le_max_left _ _) (hsupp z hz).1, (hsupp z hz).2⟩
  have hsq : √c ^ 2 = c := Real.sq_sqrt hc.le
  have hpt : ∀ z, weightedNormIntegrand 0 0 (firstOrderOperator γ B f) z ≤ 2 * weightedNormIntegrand 0 0 (firstOrderOperator γ B' f) z + c / 2 * weightedNormIntegrand 0 0 f z := by
    intro z
    rw [weightedNormIntegrand_zero_zero, weightedNormIntegrand_zero_zero, weightedNormIntegrand_zero_zero]
    have hdiff : firstOrderOperator γ B f z = firstOrderOperator γ B' f z + (B z - B' z) (f z) := by
      simp only [firstOrderOperator, sub_apply]; abel
    have hb : ‖(B z - B' z) (f z)‖ ≤ √c / 2 * ‖f z‖ := by
      by_cases h0 : f z = 0
      · simp [h0]
      · obtain ⟨h1, h2⟩ := hsupp z h0
        have hz : z ∈ originComplement := Set.mem_compl_singleton_iff.mpr (by rintro rfl; exact h0 hf'.2.1)
        exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
          (hR' z hz h2 (lt_of_le_of_lt (le_max_right _ _) h1)) (norm_nonneg _))
    have ht : ‖firstOrderOperator γ B f z‖ ≤ ‖firstOrderOperator γ B' f z‖ + √c / 2 * ‖f z‖ := by
      rw [hdiff]; exact (norm_add_le _ _).trans (by linarith)
    have hn : 0 ≤ ‖firstOrderOperator γ B f z‖ := norm_nonneg _
    have key : ‖firstOrderOperator γ B f z‖ ^ 2 ≤ 2 * ‖firstOrderOperator γ B' f z‖ ^ 2 + c / 2 * ‖f z‖ ^ 2 := by
      have h3 : ‖firstOrderOperator γ B f z‖ ^ 2 ≤ (‖firstOrderOperator γ B' f z‖ + √c / 2 * ‖f z‖) ^ 2 := pow_le_pow_left₀ hn ht 2
      nlinarith [sq_nonneg (‖firstOrderOperator γ B' f z‖ - √c / 2 * ‖f z‖)]
    have he : 0 < lengthScale z ^ 2 := pow_pos (Real.exp_pos _) 2
    calc ‖firstOrderOperator γ B f z‖ ^ 2 / lengthScale z ^ 2 ≤ (2 * ‖firstOrderOperator γ B' f z‖ ^ 2 + c / 2 * ‖f z‖ ^ 2) / lengthScale z ^ 2 :=
          div_le_div_of_nonneg_right key he.le
      _ = _ := by ring
  have i1 := integrable_weightedNormIntegrand_firstOrderOperator hT γ hB hf'.1
  have i2 := integrable_weightedNormIntegrand_firstOrderOperator hT γ hB' hf'.1
  have i3 := integrable_weightedNormIntegrand_of_isRapidlyDecaying hT hf'.1
  have m := integral_mono i1 ((i2.const_mul 2).add (i3.const_mul (c / 2))) hpt
  have e : ∫ z, (2 * weightedNormIntegrand 0 0 (firstOrderOperator γ B' f) z + c / 2 * weightedNormIntegrand 0 0 f z) =
      2 * weightedNormSq 0 0 (firstOrderOperator γ B' f) + c / 2 * weightedNormSq 0 0 f := by
    rw [integral_add (i2.const_mul 2) (i3.const_mul _), integral_const_mul, integral_const_mul]; rfl
  have m' : weightedNormSq 0 0 (firstOrderOperator γ B f) ≤ 2 * weightedNormSq 0 0 (firstOrderOperator γ B' f) + c / 2 * weightedNormSq 0 0 f := by
    exact m.trans_eq e
  linarith

end
end FirstOrderCoercivity

open WeightedPuncturedPlane in
theorem coerciveGluingPerturbation_holds [Fact ScaledDerivBoundedCalculus] [Fact ScaledJetCalculus] : CoerciveGluingPerturbation := by
  intro W _ _ _ W' _ _ _ σ γ B hB
  exact ⟨fun h1 h2 => FirstOrderCoercivity.isCoercive_of_isCoerciveOn_innerDisk_outsideUnitDisk Fact.out Fact.out σ γ hB h1 h2,
    fun S B' hB' hε h => FirstOrderCoercivity.isCoerciveOn_of_norm_sub_le_eventually Fact.out σ γ S hB hB' hε h⟩

instance instFactCoerciveGluingPerturbation [Fact ScaledDerivBoundedCalculus] [Fact ScaledJetCalculus] : Fact CoerciveGluingPerturbation :=
  ⟨coerciveGluingPerturbation_holds⟩

end MonopoleEquations
