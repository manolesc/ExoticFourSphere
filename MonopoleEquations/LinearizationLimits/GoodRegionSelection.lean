import MonopoleEquations.LinearizationLimits.SolutionFamilyOpenConditions
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace GoodRegionSelection
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}

theorem mem_subwords_self (w : OperatorWord 𝒜 r s V) : w ∈ w.subwords := by
  cases w <;> simp [OperatorWord.subwords]

theorem operator_isAdmissible_of_sib {B B' : LiftedPrincipalBundle P 𝒜} (h : HasSameSpinTransitions B B') (o : LinearBundleMap 𝒜 r s V) (ho : o.IsAdmissible B) : o.IsAdmissible B' := by
  cases o with
  | smulByFunction f => exact ho
  | imaginaryQuaternionMul ϖ => exact ⟨ho.1, fun a b x hx => by rw [ho.2 a b x hx]; simp only [LiftedPrincipalBundle.selfDualCocycle, (h a b x hx).1]⟩
  | selfDualToScalar ϖ => exact ⟨ho.1, fun a b x hx => by rw [ho.2 a b x hx]; simp only [LiftedPrincipalBundle.selfDualCocycle, (h a b x hx).1]⟩
  | scalarToSelfDual ϖ => exact ⟨ho.1, fun a b x hx => by rw [ho.2 a b x hx]; simp only [LiftedPrincipalBundle.selfDualCocycle, (h a b x hx).1]⟩
  | couplingScale c => exact ho
  | blockProjection π => exact ho

theorem operatorWord_isAdmissible_of_sib {B B' : LiftedPrincipalBundle P 𝒜} (h : HasSameSpinTransitions B B') : ∀ w : OperatorWord 𝒜 r s V, w.IsAdmissible B → w.IsAdmissible B'
  | .field, _ => trivial
  | .constant _, _ => trivial
  | .applyMap o w, hw => ⟨operator_isAdmissible_of_sib h o hw.1, operatorWord_isAdmissible_of_sib h w hw.2⟩
  | .momentMap w w', hw => ⟨operatorWord_isAdmissible_of_sib h w hw.1, operatorWord_isAdmissible_of_sib h w' hw.2⟩
  | .action w w', hw => ⟨operatorWord_isAdmissible_of_sib h w hw.1, operatorWord_isAdmissible_of_sib h w' hw.2⟩

theorem isNormBoundedBy_mono {W : Type} [NormedAddCommGroup W] {u : 𝒜.LocalFamily W} {C C' : ℝ} (h : 𝒜.IsNormBoundedBy u C) (hC : C ≤ C') :
    𝒜.IsNormBoundedBy u C' := fun a x hx => (h a x hx).trans hC

theorem isNormBoundedBy_of_lt {W : Type} [NormedAddCommGroup W] {u : 𝒜.LocalFamily W} {C : ℝ}
    (h : ∀ a, ∀ x ∈ 𝒜.chartTarget a, ‖u a x‖ < C) : 𝒜.IsNormBoundedBy u C := fun a x hx => (h a x hx).le

theorem wordCombination_isNormBoundedBy [MeasurableSpace X] (p : ThickeningChoice 𝒜 r s V) {B : LiftedPrincipalBundle P 𝒜} (M : CompatibleMetric B) (c : Configuration 𝒜 r s V) (γ : StandardInnerSpace p.numWords)
    {κ : ℝ} (h : ∀ i, 𝒜.IsNormBoundedBy (M.wordValue p.shift c (p.word i)) κ) :
    𝒜.IsNormBoundedBy (p.wordCombination M c γ) (p.numWords * κ * ‖γ‖) := by
  intro a x hx
  unfold ThickeningChoice.wordCombination
  calc ‖∑ i, γ i • M.wordValue p.shift c (p.word i) a x‖ ≤ ∑ i, ‖γ i • M.wordValue p.shift c (p.word i) a x‖ := norm_sum_le _ _
    _ = ∑ i, ‖γ i‖ * ‖M.wordValue p.shift c (p.word i) a x‖ := by simp only [norm_smul]
    _ ≤ ∑ _i : Fin p.numWords, ‖γ‖ * κ := Finset.sum_le_sum fun i _ =>
        mul_le_mul (PiLp.norm_apply_le γ i) (h i a x hx) (norm_nonneg _) (norm_nonneg _)
    _ = p.numWords * κ * ‖γ‖ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

theorem wordCombination_zero [MeasurableSpace X] (p : ThickeningChoice 𝒜 r s V) {B : LiftedPrincipalBundle P 𝒜} (M : CompatibleMetric B) (c : Configuration 𝒜 r s V) :
    p.wordCombination M c 0 = 0 := by
  funext a x; simp [ThickeningChoice.wordCombination]

theorem lt_and_lt_and_le_of_add_sq_lt {n q g gF ε : ℝ} (he : q = n + g ^ 2 + gF ^ 2) (hn : 0 ≤ n) (hq : q < ε ^ 2) (hε : 0 ≤ ε)
    (hg : 0 ≤ g) (hgF : 0 ≤ gF) : g < ε ∧ gF < ε ∧ n ≤ q := by
  refine ⟨?_, ?_, ?_⟩
  · by_contra h; rw [not_lt] at h; nlinarith [mul_le_mul h h hε hg, sq_nonneg gF]
  · by_contra h; rw [not_lt] at h; nlinarith [mul_le_mul h h hε hgF, sq_nonneg g]
  · nlinarith [sq_nonneg g, sq_nonneg gF]

omit [InnerProductSpace ℝ V] in
theorem exists_isNormBoundedBy_of_smoothSection [T2Space X] [CompactSpace X] [IsManifold (𝓡 4) ∞ X] [Fact AtlasPropertiesHold] [Fact HasSmoothSectionCalculus] (G : OrthonormalFrameMetric 𝒜)
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {κ : TransitionCocycle 𝒜 W} (hκ : κ.IsOrthogonalCocycle) {u : 𝒜.LocalFamily W} (hu : κ.IsSmoothSection u) : ∃ C, 0 ≤ C ∧ 𝒜.IsNormBoundedBy u C := by
  have hn := ((@Fact.out HasSmoothSectionCalculus _) G κ κ).isSmooth_norm_sq hκ hu |>.1
  have hc := ((@Fact.out AtlasPropertiesHold _) 𝒜).continuous_globalize hn
  obtain ⟨C, hCb⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun a x hx => ?_⟩
  have e := ((@Fact.out AtlasPropertiesHold _) 𝒜).globalize_chart_symm hn.1 a x hx
  have h := hCb ((𝒜.chart a).symm x) (mem_univ _)
  rw [e] at h
  exact (le_abs_self _).trans (h.trans (le_max_left _ _)) |>.trans' (by simp)

end GoodRegionSelection
end MonopoleEquations
