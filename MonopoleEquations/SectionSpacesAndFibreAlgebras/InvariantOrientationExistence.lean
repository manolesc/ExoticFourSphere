import MonopoleEquations.SectionSpacesAndFibreAlgebras.StabilizationRelativeSign
import MonopoleEquations.SectionSpacesAndFibreAlgebras.DeformationOperatorAtZero
open scoped Topology ContDiff
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace InvariantOrientationSymmetryValuedGauge

theorem sub_div_sub_mem_Icc_zero_one {a b t : ℝ} (ht : t ∈ Icc a b) :
    (t - a) / (b - a) ∈ Icc (0 : ℝ) 1 ∧ a + (t - a) / (b - a) * (b - a) = t := by
  obtain ⟨h1, h2⟩ := ht
  have hab : a ≤ b := h1.trans h2
  rcases hab.eq_or_lt with heq | hlt
  · subst heq
    have : t = a := le_antisymm h2 h1
    subst this; simp
  · refine ⟨⟨div_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 hab),
      div_le_one_of_le₀ (by linarith) (by linarith)⟩, ?_⟩
    rw [div_mul_cancel₀ _ (sub_ne_zero.2 hlt.ne')]; ring

variable {X Y L L' G : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [NormedAddCommGroup L] [NormedSpace ℝ L]
  [NormedAddCommGroup L'] [NormedSpace ℝ L'] [CompleteSpace L'] [Group G]

theorem exists_invariantOrientation_of_autSign_eq_one_on_dense [Fact IndexZeroPathInvertibleLift] [Fact IndexCalculus] [Fact RelativeSignCalculus] [Fact OrientationActionSignEqRelativeSign] [Fact ApproximableIsClosedIdeal]
    (𝒢 : ParametrizedGaugeSystem X Y L L' G) (h : 𝒢.SatisfiesGlobalAxioms) (J : Set ℝ) (a b : ℝ) (r : ℕ)
    (hJ : J ⊆ Icc a b) (hΩ : ∀ t x, (t, x) ∈ 𝒢.domain → t ∈ J)
    (hfred : ∀ t x, IsFiniteIndex (𝒢.deformationOperator t x) ∧ ∀ x', IsFiniteRankLimit (𝒢.deformationOperator t x - 𝒢.deformationOperator t x'))
    (hind : ∀ t x, index (𝒢.deformationOperator t x) = r)
    {V : Type} [TopologicalSpace V] (val : G → V) (D : Set G) (hD : ∀ γ, val γ ∈ closure (val '' D))
    (Ai : V → X →L[ℝ] X) (BY : V → Y →L[ℝ] Y) (AL : V → L' →L[ℝ] L')
    (hAi : Continuous Ai) (hBY : Continuous BY) (hAL : Continuous AL)
    (hAiγ : ∀ γ, (((𝒢.configurationAction γ).symm : X ≃L[ℝ] X) : X →L[ℝ] X) = Ai (val γ))
    (hBYγ : ∀ γ, ((𝒢.equationAction γ : Y ≃L[ℝ] Y) : Y →L[ℝ] Y) = BY (val γ))
    (hALγ : ∀ γ, ((𝒢.gaugeFixingAction γ : L' ≃L[ℝ] L') : L' →L[ℝ] L') = AL (val γ))
    (hsm : ∀ t, ∀ γ ∈ D, orientationActionSign (𝒢.deformationOperator t 0) (𝒢.configurationAction γ) ((𝒢.equationAction γ).prodCongr (𝒢.gaugeFixingAction γ)) = 1) :
    ∃ R, 𝒢.InvariantOrientation r R := by
  set R0 : ℝ → X →L[ℝ] (Y × L') × RealCoordinateSpace r := fun t => (𝒢.deformationOperator t 0).prod (0 : X →L[ℝ] RealCoordinateSpace r) with hR0
  have hR0c : Continuous R0 := continuous_deformationOperator_zero_prod_zero_symmetryValued 𝒢 h r
  have hR0f : ∀ t, IsFiniteIndex (R0 t) ∧ index (R0 t) = 0 := fun t => isFiniteIndex_prod_zero_and_index_eq_zero_of_index_eq (hfred t 0).1 (hind t 0)
  have hPc : Continuous fun s : ℝ => R0 (a + s * (b - a)) :=
    hR0c.comp (continuous_const.add (continuous_id.mul continuous_const))
  obtain ⟨S, hSc, hS⟩ := (Fact.out : IndexZeroPathInvertibleLift) X ((Y × L') × RealCoordinateSpace r) _ hPc.continuousOn
    (fun s _ => hR0f _)
  have hR : ∀ t ∈ J, (S ((t - a) / (b - a))).IsInvertible ∧
      IsFiniteRankLimit (S ((t - a) / (b - a)) - R0 t) := by
    intro t ht
    obtain ⟨h1, h2⟩ := sub_div_sub_mem_Icc_zero_one (hJ ht)
    have := hS _ h1
    rw [h2] at this; exact this
  refine ⟨fun t => S ((t - a) / (b - a)), ⟨?_, ?_, ?_⟩⟩
  · have hcont : ContinuousOn (fun t => S ((t - a) / (b - a))) (Icc a b) :=
      hSc.comp ((continuous_id.sub continuous_const).div_const _).continuousOn
        (fun t ht => (sub_div_sub_mem_Icc_zero_one ht).1)
    refine hcont.mono ?_
    rintro _ ⟨⟨t, x⟩, hz, rfl⟩
    exact hJ (hΩ t x hz)
  · intro t x hz
    obtain ⟨hi, hc⟩ := hR t (hΩ t x hz)
    refine ⟨hi, ?_⟩
    have e : (𝒢.deformationOperator t x).prod (0 : X →L[ℝ] RealCoordinateSpace r) - S ((t - a) / (b - a)) =
        (𝒢.deformationOperator t x - 𝒢.deformationOperator t 0).prod 0 + -(S ((t - a) / (b - a)) - R0 t) := by
      rw [← sub_prod_zero, hR0]; abel
    rw [e]
    exact isFiniteRankLimit_add_of_isFiniteRankLimit (isFiniteRankLimit_prod_zero_of_isFiniteRankLimit r ((hfred t x).2 0)) (isFiniteRankLimit_neg_of_isFiniteRankLimit hc)
  · intro t x γ hz
    obtain ⟨hi, hc⟩ := hR t (hΩ t x hz)
    set Rt := S ((t - a) / (b - a)) with hRt
    have hcpt : ∀ γ : G, IsFiniteRankLimit (conjugate (𝒢.configurationAction γ)
        (((𝒢.equationAction γ).prodCongr (𝒢.gaugeFixingAction γ)).prodCongr (.refl ℝ (RealCoordinateSpace r))) Rt - Rt) := by
      intro γ
      refine isFiniteRankLimit_conjugate_sub_self_of_sub _ _ hc ?_
      rw [hR0, conjugate_prodCongr_refl_prod_zero, sub_prod_zero, ← deformationOperator_action_zero_symmetryValuedGauge 𝒢 h]
      exact isFiniteRankLimit_prod_zero_of_isFiniteRankLimit r ((hfred t _).2 0)
    have hsmooth : ∀ γ ∈ D, relativeSign Rt (conjugate (𝒢.configurationAction γ)
        (((𝒢.equationAction γ).prodCongr (𝒢.gaugeFixingAction γ)).prodCongr (.refl ℝ (RealCoordinateSpace r))) Rt) = 1 := by
      intro γ hγ
      refine relativeSign_conjugate_prodCongr_eq_one_of_compact_sub (hfred t 0).1 hi hc (𝒢.configurationAction γ) ((𝒢.equationAction γ).prodCongr (𝒢.gaugeFixingAction γ)) ?_ (hsm t γ hγ)
      rw [← deformationOperator_action_zero_symmetryValuedGauge 𝒢 h]; exact (hfred t _).2 0
    set Φ : V → X →L[ℝ] (Y × L') × RealCoordinateSpace r := fun v =>
      ((BY v).prodMap (AL v)).prodMap (ContinuousLinearMap.id ℝ (RealCoordinateSpace r)) ∘L Rt ∘L Ai v with hΦ
    have hΦγ : ∀ γ, Φ (val γ) = conjugate (𝒢.configurationAction γ)
        (((𝒢.equationAction γ).prodCongr (𝒢.gaugeFixingAction γ)).prodCongr (.refl ℝ (RealCoordinateSpace r))) Rt := by
      intro γ
      simp only [hΦ, ← hAiγ, ← hBYγ, ← hALγ]
      ext w <;> simp [conjugate]
    have hΦc : Continuous Φ := by
      have h1 : Continuous fun v => (BY v).prodMap (AL v) :=
        (ContinuousLinearMap.prodMapL ℝ Y Y L' L').continuous.comp (hBY.prodMk hAL)
      have h2 : Continuous fun v => ((BY v).prodMap (AL v)).prodMap (ContinuousLinearMap.id ℝ (RealCoordinateSpace r)) :=
        (ContinuousLinearMap.prodMapL ℝ (Y × L') (Y × L') (RealCoordinateSpace r) (RealCoordinateSpace r)).continuous.comp
          (h1.prodMk continuous_const)
      exact h2.clm_comp (continuous_const.clm_comp hAi)
    have := relativeSign_eq_one_of_continuous_of_mem_closure hΦc hi (hD γ) (by rw [hΦγ]; exact isInvertible_conjugate_of_isInvertible _ _ hi) (by rw [hΦγ]; exact hcpt γ)
      (by
        rintro _ ⟨γ', hγ', rfl⟩
        rw [hΦγ]; exact ⟨hcpt γ', hsmooth γ' hγ'⟩)
    rw [hΦγ] at this; exact this

end InvariantOrientationSymmetryValuedGauge
end MonopoleEquations
