import MonopoleEquations.WeightedAnalysis.SliceCompletion
import MonopoleEquations.WeightedAnalysis.FiniteRankLimitExtensions
open scoped Topology ContDiff
noncomputable section
namespace MonopoleEquations
open InnerProductScale
namespace DeformationOperatorFiniteIndexSeparateTarget

section
variable {SX SY SL SV SA ST : Type} [AddCommGroup SX] [Module ℝ SX] [AddCommGroup SY] [Module ℝ SY]
  [AddCommGroup SL] [Module ℝ SL] [AddCommGroup SV] [Module ℝ SV] [AddCommGroup SA] [Module ℝ SA] [AddCommGroup ST] [Module ℝ ST]
  {𝒮 : ScaledGaugeSliceSystem SX SY SL SV SA ST} {k : ℕ} {J : Set ℝ} {G : Type} [Group G]
  {𝒢 : ParametrizedGaugeSystem (𝒮.configScale.CompletedLevel (k + 1)) (𝒮.equationScale.CompletedLevel k) (𝒮.infinitesimalScale.CompletedLevel (k + 2)) (𝒮.sliceScale.CompletedLevel k) G}
  {val : G → 𝒮.algebraScale.CompletedLevel (k + 2)}
  [Fact ContinuousExtensionProperties] [Fact InclusionProperties] [Fact ApproximableIsClosedIdeal] [Fact SliceCompletionValues] [Fact IndexStability] [Fact IndexCalculus]

lemma linearizedEquation_sub (hV : 𝒮.IsWellPosed) (hk : 7 ≤ k) (hR : 𝒮.IsLevelCompletion k J 𝒢 val) (t : ℝ) (x x' : 𝒮.configScale.CompletedLevel (k + 1)) :
    𝒢.linearizedEquation t x - 𝒢.linearizedEquation t x' = 𝒮.configScale.bilinearExtension 𝒮.configScale 𝒮.equationScale (k + 1) (k + 1) k (𝒮.equationQuadratic t) (x - x') +
      (𝒮.configScale.bilinearExtension 𝒮.configScale 𝒮.equationScale (k + 1) (k + 1) k (𝒮.equationQuadratic t)).flip (x - x') := by
  have hD := ((Fact.out : SliceCompletionValues) SX SY SL SV SA ST 𝒮 hV k hk J G 𝒢 val hR).2.2.2.1
  ext v
  simp only [FunLike.coe_sub, FunLike.coe_add, Pi.sub_apply, Pi.add_apply,
    ContinuousLinearMap.flip_apply, hD, map_sub]
  abel

lemma isFiniteRankLimit_linearizedEquation_sub_separateGaugeTarget (hV : 𝒮.IsWellPosed) (hk : 7 ≤ k) (hR : 𝒮.IsLevelCompletion k J 𝒢 val) (t : ℝ)
    (x x' : 𝒮.configScale.CompletedLevel (k + 1)) : IsFiniteRankLimit (𝒢.linearizedEquation t x - 𝒢.linearizedEquation t x') := by
  rw [linearizedEquation_sub hV hk hR]
  have h1 := ((hV.isTameBilinear_quadraticTerm t) (k + 1) k (by omega) (by omega)).1
  have h2 := ((hV.isTameBilinear_quadraticTerm t) (k + 1) k (by omega) (by omega)).2
  have h3 : 𝒮.configScale.IsBoundedBilinear 𝒮.configScale 𝒮.equationScale (k + 1) (k + 1) k (𝒮.equationQuadratic t) :=
    isBoundedBilinear_mono_separateGaugeTarget _ _ _ _ h1 le_rfl (Nat.le_succ k) le_rfl
  exact isFiniteRankLimit_add_separateGaugeTarget (isFiniteRankLimit_bilinearExtension_right_separateGaugeTarget _ _ _ _ hV.isAdmissible_config.hasCompactEmbedding h3 h1 _)
    (isFiniteRankLimit_bilinearExtension_left_separateGaugeTarget _ _ _ _ hV.isAdmissible_config.hasCompactEmbedding h3 h2 _)

lemma gaugeFixing_sub_of_timeDependentPairing (hR : 𝒮.IsLevelCompletion k J 𝒢 val) (t : ℝ) (x x' : 𝒮.configScale.CompletedLevel (k + 1)) :
    𝒢.gaugeFixing t x - 𝒢.gaugeFixing t x' = 𝒮.configScale.bilinearExtension 𝒮.configScale 𝒮.sliceScale (k + 1) (k + 1) k (𝒮.gaugeFixingQuadratic t) (x - x') := by
  rw [hR.gaugeFixing_eq, hR.gaugeFixing_eq, map_sub]; abel

lemma isFiniteRankLimit_gaugeFixing_sub_separateGaugeTarget (hV : 𝒮.IsWellPosed) (hR : 𝒮.IsLevelCompletion k J 𝒢 val) (hk : 7 ≤ k) (t : ℝ)
    (x x' : 𝒮.configScale.CompletedLevel (k + 1)) : IsFiniteRankLimit (𝒢.gaugeFixing t x - 𝒢.gaugeFixing t x') := by
  rw [gaugeFixing_sub_of_timeDependentPairing hR]
  have h1 := (hV.isTameBilinear_gaugeFixingQuadraticTerm t (k + 1) k (by omega) (by omega)).1
  have h3 : 𝒮.configScale.IsBoundedBilinear 𝒮.configScale 𝒮.sliceScale (k + 1) (k + 1) k (𝒮.gaugeFixingQuadratic t) :=
    isBoundedBilinear_mono_separateGaugeTarget _ _ _ _ h1 le_rfl (Nat.le_succ k) le_rfl
  exact isFiniteRankLimit_bilinearExtension_right_separateGaugeTarget _ _ _ _ hV.isAdmissible_config.hasCompactEmbedding h3 h1 _

lemma deformationOperator_sub_separateGaugeTarget (t : ℝ) (x x' : 𝒮.configScale.CompletedLevel (k + 1)) :
    𝒢.deformationOperator t x - 𝒢.deformationOperator t x' = (𝒢.linearizedEquation t x - 𝒢.linearizedEquation t x').prod (𝒢.gaugeFixing t x - 𝒢.gaugeFixing t x') := by
  ext v <;> simp [ParametrizedGaugeSystem.deformationOperator]

lemma isFiniteRankLimit_deformationOperator_sub_separateGaugeTarget (hV : 𝒮.IsWellPosed) (hk : 7 ≤ k) (hR : 𝒮.IsLevelCompletion k J 𝒢 val) (t : ℝ)
    (x x' : 𝒮.configScale.CompletedLevel (k + 1)) : IsFiniteRankLimit (𝒢.deformationOperator t x - 𝒢.deformationOperator t x') := by
  rw [deformationOperator_sub_separateGaugeTarget]; exact isFiniteRankLimit_prod_separateGaugeTarget (isFiniteRankLimit_linearizedEquation_sub_separateGaugeTarget hV hk hR t x x') (isFiniteRankLimit_gaugeFixing_sub_separateGaugeTarget hV hR hk t x x')

lemma deformationOperator_zero_separateGaugeTarget (hV : 𝒮.IsWellPosed) (hk : 7 ≤ k) (hR : 𝒮.IsLevelCompletion k J 𝒢 val) (t : ℝ) :
    𝒢.deformationOperator t 0 = (𝒮.configScale.continuousExtension 𝒮.equationScale (k + 1) k (𝒮.equationLinear t)).prod (𝒮.configScale.continuousExtension 𝒮.sliceScale (k + 1) k (𝒮.gaugeFixingLinear t)) := by
  have hD := ((Fact.out : SliceCompletionValues) SX SY SL SV SA ST 𝒮 hV k hk J G 𝒢 val hR).2.2.2.1
  ext v <;> simp [ParametrizedGaugeSystem.deformationOperator, hD, hR.gaugeFixing_eq]

lemma isFiniteIndex_and_index_eq_separateGauge (hV : 𝒮.IsWellPosed) (hk : 7 ≤ k) (hR : 𝒮.IsLevelCompletion k J 𝒢 val) (t : ℝ)
    (x : 𝒮.configScale.CompletedLevel (k + 1)) : IsFiniteIndex (𝒢.deformationOperator t x) ∧ index (𝒢.deformationOperator t x) = index (𝒢.deformationOperator t 0) := by
  have h0 : IsFiniteIndex (𝒢.deformationOperator t 0) := by rw [deformationOperator_zero_separateGaugeTarget hV hk hR]; exact hV.isFiniteIndex_linearization t k
  have := ((Fact.out : IndexStability) _ _ (𝒢.deformationOperator t 0) h0).2.1 (𝒢.deformationOperator t x - 𝒢.deformationOperator t 0)
    (isCompactOperator_of_isFiniteRankLimit_separateGaugeTarget (isFiniteRankLimit_deformationOperator_sub_separateGaugeTarget hV hk hR t x 0))
  simpa using this

lemma index_deformationOperator_zero_eq_separateGauge (hV : 𝒮.IsWellPosed) (hk : 7 ≤ k) (hR : 𝒮.IsLevelCompletion k J 𝒢 val) (t t' : ℝ) :
    index (𝒢.deformationOperator t 0) = index (𝒢.deformationOperator t' 0) := by
  let R : ℝ → 𝒮.configScale.CompletedLevel (k + 1) →L[ℝ] 𝒮.equationScale.CompletedLevel k × 𝒮.sliceScale.CompletedLevel k := fun s =>
    (𝒮.configScale.continuousExtension 𝒮.equationScale (k + 1) k (𝒮.equationLinear (t + s * (t' - t)))).prod
      (𝒮.configScale.continuousExtension 𝒮.sliceScale (k + 1) k (𝒮.gaugeFixingLinear (t + s * (t' - t))))
  have hc : Continuous R := by
    have h1 := (hV.isSmoothFirstOrderPath_linearTerm k).2.continuous
    have h2 := (hV.isSmoothFirstOrderPath_gaugeFixing k).2.continuous
    exact (ContinuousLinearMap.prodₗᵢ ℝ).continuous.comp
      ((h1.comp (by fun_prop)).prodMk (h2.comp (by fun_prop)))
  have hF : ∀ s ∈ Set.Icc (0 : ℝ) 1, IsFiniteIndex (R s) := fun s _ => hV.isFiniteIndex_linearization _ k
  have := ((Fact.out : IndexStability) _ _ (R 0) (hF 0 (by simp))).2.2 R hc.continuousOn hF
  have e1 : t + 1 * (t' - t) = t' := by ring
  have e0 : t + 0 * (t' - t) = t := by ring
  simp only [R, e1, e0] at this
  rw [deformationOperator_zero_separateGaugeTarget hV hk hR, deformationOperator_zero_separateGaugeTarget hV hk hR]; exact this.symm

lemma infinitesimalAction_sub_zero_separateGaugeTarget (hV : 𝒮.IsWellPosed) (hk : 7 ≤ k) (hR : 𝒮.IsLevelCompletion k J 𝒢 val) (t : ℝ) (x : 𝒮.configScale.CompletedLevel (k + 1)) :
    𝒢.infinitesimalAction t x - 𝒢.infinitesimalAction t 0 = (𝒮.algebraScale.bilinearExtension 𝒮.configScale 𝒮.configScale (k + 2) (k + 1) (k + 1) 𝒮.configAction).flip x ∘L
      𝒮.infinitesimalScale.continuousExtension 𝒮.algebraScale (k + 2) (k + 2) 𝒮.ofInfinitesimalGauge := by
  have hd := ((Fact.out : SliceCompletionValues) SX SY SL SV SA ST 𝒮 hV k hk J G 𝒢 val hR).2.2.1
  ext ξ
  simp [hd]

lemma isFiniteRankLimit_infinitesimalAction_sub_separateGaugeTarget (hV : 𝒮.IsWellPosed) (hk : 7 ≤ k) (hR : 𝒮.IsLevelCompletion k J 𝒢 val) (t : ℝ)
    (x : 𝒮.configScale.CompletedLevel (k + 1)) : IsFiniteRankLimit (𝒢.infinitesimalAction t x - 𝒢.infinitesimalAction t 0) := by
  rw [infinitesimalAction_sub_zero_separateGaugeTarget hV hk hR]
  have h1 := (hV.isTameBilinear_configAction (k + 2) (k + 1) (by omega) (by omega)).1
  have h2 := (hV.isTameBilinear_configAction (k + 1) (k + 1) (by omega) (by omega)).1
  exact isFiniteRankLimit_comp_right _ (isFiniteRankLimit_bilinearExtension_left_separateGaugeTarget (i := k + 1) _ _ _ _ hV.isAdmissible_algebra.hasCompactEmbedding h1 h2 x)

lemma gaugeFixing_comp_infinitesimalAction_zero_separateGauge (hV : 𝒮.IsWellPosed) (hk : 7 ≤ k) (hR : 𝒮.IsLevelCompletion k J 𝒢 val) (t : ℝ) :
    𝒢.gaugeFixing t 0 ∘L 𝒢.infinitesimalAction t 0 = 𝒮.infinitesimalScale.continuousExtension 𝒮.sliceScale (k + 2) k (𝒮.gaugeFixing t 0 ∘ₗ 𝒮.infinitesimalAction t 0) := by
  have h := ((Fact.out : SliceCompletionValues) SX SY SL SV SA ST 𝒮 hV k hk J G 𝒢 val hR).2.2.2.2 t 0
  rw [map_zero] at h
  rw [h.2.2.2.2.1, h.2.2.2.2.2.2, continuousExtension_comp_separateGauge _ _ _ _ _ h.2.1 h.2.2.2.1]

lemma isFiniteIndex_gaugeFixing_comp_index_zero (hV : 𝒮.IsWellPosed) (hk : 7 ≤ k) (hR : 𝒮.IsLevelCompletion k J 𝒢 val) (t : ℝ)
    (x : 𝒮.configScale.CompletedLevel (k + 1)) : IsFiniteIndex (𝒢.gaugeFixing t x ∘L 𝒢.infinitesimalAction t x) ∧ index (𝒢.gaugeFixing t x ∘L 𝒢.infinitesimalAction t x) = 0 := by
  have hl := hV.hasEllipticRegularity_gaugeFixing_comp_infinitesimalAction t 0
  have h0 : IsFiniteIndex (𝒢.gaugeFixing t 0 ∘L 𝒢.infinitesimalAction t 0) ∧ index (𝒢.gaugeFixing t 0 ∘L 𝒢.infinitesimalAction t 0) = 0 := by
    rw [gaugeFixing_comp_infinitesimalAction_zero_separateGauge hV hk hR]; exact ⟨(hl.1.isFiniteIndex_and_index_eq k).1, (hl.1.isFiniteIndex_and_index_eq k).2.trans hl.2.1⟩
  have e : 𝒢.gaugeFixing t x ∘L 𝒢.infinitesimalAction t x - 𝒢.gaugeFixing t 0 ∘L 𝒢.infinitesimalAction t 0 =
      𝒢.gaugeFixing t x ∘L (𝒢.infinitesimalAction t x - 𝒢.infinitesimalAction t 0) + (𝒢.gaugeFixing t x - 𝒢.gaugeFixing t 0) ∘L 𝒢.infinitesimalAction t 0 := by
    rw [ContinuousLinearMap.comp_sub, ContinuousLinearMap.sub_comp]; abel
  have hK : IsFiniteRankLimit (𝒢.gaugeFixing t x ∘L 𝒢.infinitesimalAction t x - 𝒢.gaugeFixing t 0 ∘L 𝒢.infinitesimalAction t 0) := by
    rw [e]
    exact isFiniteRankLimit_add_separateGaugeTarget (isFiniteRankLimit_comp_left _ (isFiniteRankLimit_infinitesimalAction_sub_separateGaugeTarget hV hk hR t x))
      (isFiniteRankLimit_comp_right _ (isFiniteRankLimit_gaugeFixing_sub_separateGaugeTarget hV hR hk t x 0))
  have := ((Fact.out : IndexStability) _ _ _ h0.1).2.1 _ (isCompactOperator_of_isFiniteRankLimit_separateGaugeTarget hK)
  simp only [add_sub_cancel] at this
  exact ⟨this.1, this.2.trans h0.2⟩

lemma isInvertible_gaugeFixing_comp_iff_injective (hV : 𝒮.IsWellPosed) (hk : 7 ≤ k) (hR : 𝒮.IsLevelCompletion k J 𝒢 val) (t : ℝ)
    (x : 𝒮.configScale.CompletedLevel (k + 1)) :
    (𝒢.gaugeFixing t x ∘L 𝒢.infinitesimalAction t x).IsInvertible ↔ Function.Injective (𝒢.gaugeFixing t x ∘L 𝒢.infinitesimalAction t x) := by
  constructor
  · rintro ⟨e, he⟩; rw [← he]; exact e.injective
  · intro hi
    have h := isFiniteIndex_gaugeFixing_comp_index_zero hV hk hR t x
    exact ((Fact.out : IndexCalculus) _ _ _).2.1 h.1 h.2 (Or.inl (LinearMap.ker_eq_bot.mpr hi))

lemma isFiniteRankLimit_fderiv_equationAction_separateGaugeTarget (hV : 𝒮.IsWellPosed) (hR : 𝒮.IsLevelCompletion k J 𝒢 val) (hk : 7 ≤ k) (y : 𝒮.equationScale.CompletedLevel k)
    (ξ₀ : 𝒮.infinitesimalScale.CompletedLevel (k + 2)) : IsFiniteRankLimit (fderiv ℝ (fun ξ => 𝒢.equationAction (𝒢.expMap ξ) y) ξ₀) := by
  set B := (𝒮.algebraScale.bilinearExtension 𝒮.equationScale 𝒮.equationScale (k + 2) k k 𝒮.equationAction).flip y with hBdef
  have hB : IsFiniteRankLimit B := by
    have h1 := (hV.isTameBilinear_equationAction (k + 2) k (by omega) (by omega)).1
    have h2 := (hV.isTameBilinear_equationAction (k + 1) k (by omega) (by omega)).1
    exact isFiniteRankLimit_bilinearExtension_left_separateGaugeTarget (i := k + 1) _ _ _ _ hV.isAdmissible_algebra.hasCompactEmbedding h1 h2 y
  set g : 𝒮.infinitesimalScale.CompletedLevel (k + 2) → 𝒮.algebraScale.CompletedLevel (k + 2) :=
    fun ξ => 𝒮.expCompletedLevel (k + 2) (𝒮.infinitesimalScale.continuousExtension 𝒮.algebraScale (k + 2) (k + 2) 𝒮.ofInfinitesimalGauge ξ) with hgdef
  have hg : DifferentiableAt ℝ g ξ₀ := by
    simp only [hgdef, ScaledGaugeSliceSystem.expCompletedLevel]
    set M := (𝒮.algebraScale.bilinearExtension 𝒮.algebraScale 𝒮.algebraScale (k + 2) (k + 2) (k + 2) 𝒮.mul) ∘L
      𝒮.infinitesimalScale.continuousExtension 𝒮.algebraScale (k + 2) (k + 2) 𝒮.ofInfinitesimalGauge
    have h1 : DifferentiableAt ℝ (fun ξ => M ξ) ξ₀ := M.differentiableAt
    have h2 := (NormedSpace.exp_analytic (𝕂 := ℝ) (M ξ₀)).differentiableAt
    exact (h2.comp ξ₀ h1).clm_apply (differentiableAt_const _)
  have hf : (fun ξ => 𝒢.equationAction (𝒢.expMap ξ) y) = B ∘ g := by
    funext ξ; simp only [Function.comp, hR.equationAction_eq, hR.val_expMap, hBdef, hgdef, ContinuousLinearMap.flip_apply]
  rw [hf, (B.hasFDerivAt.comp ξ₀ hg.hasFDerivAt).fderiv]
  exact isFiniteRankLimit_comp_right _ hB

end
end DeformationOperatorFiniteIndexSeparateTarget
open DeformationOperatorFiniteIndexSeparateTarget

theorem sliceCompletionFiniteIndex_of_indexStability [Fact ContinuousExtensionProperties] [Fact InclusionProperties] [Fact ApproximableIsClosedIdeal] [Fact SliceCompletionValues] [Fact IndexStability]
    [Fact IndexCalculus] : SliceCompletionFiniteIndex := by
  intro SX SY SL SV SA ST _ _ _ _ _ _ _ _ _ _ _ _ 𝒮 hV k hk J G _ 𝒢 val hR
  refine ⟨fun t x => ⟨(isFiniteIndex_and_index_eq_separateGauge hV hk hR t x).1, fun x' => isFiniteRankLimit_deformationOperator_sub_separateGaugeTarget hV hk hR t x x'⟩,
    fun t t' x x' => (isFiniteIndex_and_index_eq_separateGauge hV hk hR t x).2.trans ((index_deformationOperator_zero_eq_separateGauge hV hk hR t t').trans
      (isFiniteIndex_and_index_eq_separateGauge hV hk hR t' x').2.symm),
    fun t x => isInvertible_gaugeFixing_comp_iff_injective hV hk hR t x, fun y => isFiniteRankLimit_fderiv_equationAction_separateGaugeTarget hV hR hk y 0, fun y ξ₀ => isFiniteRankLimit_fderiv_equationAction_separateGaugeTarget hV hR hk y ξ₀⟩

instance instFactSliceCompletionFiniteIndex
    [Fact ContinuousExtensionProperties] [Fact InclusionProperties] [Fact ApproximableIsClosedIdeal] [Fact SliceCompletionValues] [Fact IndexStability]
    [Fact IndexCalculus] : Fact SliceCompletionFiniteIndex := ⟨sliceCompletionFiniteIndex_of_indexStability⟩

end MonopoleEquations
