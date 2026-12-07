import MonopoleEquations.ThickenedFiniteIndexSystems.LevelCompletion
import MonopoleEquations.ThickenedFiniteIndexSystems.CompactLevelInclusions
open scoped Topology ContDiff
noncomputable section
namespace MonopoleEquations
open InnerProductScale
namespace DeformationOperatorFiniteIndexGaugeAlgebraTarget

section
variable {SX SY SL SA ST : Type} [AddCommGroup SX] [Module ℝ SX] [AddCommGroup SY] [Module ℝ SY]
  [AddCommGroup SL] [Module ℝ SL] [AddCommGroup SA] [Module ℝ SA] [AddCommGroup ST] [Module ℝ ST]
  {𝒮 : ScaledGaugeSystem SX SY SL SA ST} {k : ℕ} {J : Set ℝ} {G : Type} [Group G]
  {𝒢 : ParametrizedGaugeSystem (𝒮.configScale.CompletedLevel (k + 1)) (𝒮.equationScale.CompletedLevel k) (𝒮.infinitesimalScale.CompletedLevel (k + 2)) (𝒮.infinitesimalScale.CompletedLevel k) G}
  {val : G → 𝒮.algebraScale.CompletedLevel (k + 2)}
  [Fact ContinuousExtensionProperties] [Fact InclusionProperties] [Fact ApproximableIsClosedIdeal] [Fact LevelCompletionExtendsSmoothData] [Fact IndexStability] [Fact IndexCalculus]

lemma linearizedEquation_sub_eq_bilinearExtension_add_flip (hV : 𝒮.IsAdmissible) (hk : 7 ≤ k) (hR : 𝒮.IsLevelCompletion k J 𝒢 val) (t : ℝ) (x x' : 𝒮.configScale.CompletedLevel (k + 1)) :
    𝒢.linearizedEquation t x - 𝒢.linearizedEquation t x' = 𝒮.configScale.bilinearExtension 𝒮.configScale 𝒮.equationScale (k + 1) (k + 1) k (𝒮.quadraticTerm t) (x - x') +
      (𝒮.configScale.bilinearExtension 𝒮.configScale 𝒮.equationScale (k + 1) (k + 1) k (𝒮.quadraticTerm t)).flip (x - x') := by
  have hD := ((Fact.out : LevelCompletionExtendsSmoothData) SX SY SL SA ST 𝒮 hV k hk J G 𝒢 val hR).2.2.2.1
  ext v
  simp only [FunLike.coe_sub, FunLike.coe_add, Pi.sub_apply, Pi.add_apply,
    ContinuousLinearMap.flip_apply, hD, map_sub]
  abel

lemma isFiniteRankLimit_linearizedEquation_sub_gaugeParameterTarget (hV : 𝒮.IsAdmissible) (hk : 7 ≤ k) (hR : 𝒮.IsLevelCompletion k J 𝒢 val) (t : ℝ)
    (x x' : 𝒮.configScale.CompletedLevel (k + 1)) : IsFiniteRankLimit (𝒢.linearizedEquation t x - 𝒢.linearizedEquation t x') := by
  rw [linearizedEquation_sub_eq_bilinearExtension_add_flip hV hk hR]
  have h1 := ((hV.quadraticTerm_isTameBilinear t) (k + 1) k (by omega) (by omega)).1
  have h2 := ((hV.quadraticTerm_isTameBilinear t) (k + 1) k (by omega) (by omega)).2
  have h3 : 𝒮.configScale.IsBoundedBilinear 𝒮.configScale 𝒮.equationScale (k + 1) (k + 1) k (𝒮.quadraticTerm t) :=
    isBoundedBilinear_mono_gaugeParameterTarget _ _ _ _ h1 le_rfl (Nat.le_succ k) le_rfl
  exact isFiniteRankLimit_add_gaugeParameterTarget (isFiniteRankLimit_bilinearExtension_right_gaugeParameterTarget _ _ _ _ hV.config_isAdmissible.hasCompactEmbedding h3 h1 _)
    (isFiniteRankLimit_bilinearExtension_left_gaugeParameterTarget _ _ _ _ hV.config_isAdmissible.hasCompactEmbedding h3 h2 _)

lemma gaugeFixing_sub_of_constantPairing (hR : 𝒮.IsLevelCompletion k J 𝒢 val) (t : ℝ) (x x' : 𝒮.configScale.CompletedLevel (k + 1)) :
    𝒢.gaugeFixing t x - 𝒢.gaugeFixing t x' = 𝒮.configScale.bilinearExtension 𝒮.configScale 𝒮.infinitesimalScale (k + 1) (k + 1) k 𝒮.sliceCorrection (x - x') := by
  rw [hR.gaugeFixing_eq, hR.gaugeFixing_eq, map_sub]; abel

lemma isFiniteRankLimit_gaugeFixing_sub_gaugeParameterTarget (hV : 𝒮.IsAdmissible) (hR : 𝒮.IsLevelCompletion k J 𝒢 val) (hk : 7 ≤ k) (t : ℝ)
    (x x' : 𝒮.configScale.CompletedLevel (k + 1)) : IsFiniteRankLimit (𝒢.gaugeFixing t x - 𝒢.gaugeFixing t x') := by
  rw [gaugeFixing_sub_of_constantPairing hR]
  have h1 := (hV.sliceCorrection_isTameBilinear (k + 1) k (by omega) (by omega)).1
  have h3 : 𝒮.configScale.IsBoundedBilinear 𝒮.configScale 𝒮.infinitesimalScale (k + 1) (k + 1) k 𝒮.sliceCorrection :=
    isBoundedBilinear_mono_gaugeParameterTarget _ _ _ _ h1 le_rfl (Nat.le_succ k) le_rfl
  exact isFiniteRankLimit_bilinearExtension_right_gaugeParameterTarget _ _ _ _ hV.config_isAdmissible.hasCompactEmbedding h3 h1 _

lemma deformationOperator_sub_gaugeParameterTarget (t : ℝ) (x x' : 𝒮.configScale.CompletedLevel (k + 1)) :
    𝒢.deformationOperator t x - 𝒢.deformationOperator t x' = (𝒢.linearizedEquation t x - 𝒢.linearizedEquation t x').prod (𝒢.gaugeFixing t x - 𝒢.gaugeFixing t x') := by
  ext v <;> simp [ParametrizedGaugeSystem.deformationOperator]

lemma isFiniteRankLimit_deformationOperator_sub_gaugeParameterTarget (hV : 𝒮.IsAdmissible) (hk : 7 ≤ k) (hR : 𝒮.IsLevelCompletion k J 𝒢 val) (t : ℝ)
    (x x' : 𝒮.configScale.CompletedLevel (k + 1)) : IsFiniteRankLimit (𝒢.deformationOperator t x - 𝒢.deformationOperator t x') := by
  rw [deformationOperator_sub_gaugeParameterTarget]; exact isFiniteRankLimit_prod_gaugeParameterTarget (isFiniteRankLimit_linearizedEquation_sub_gaugeParameterTarget hV hk hR t x x') (isFiniteRankLimit_gaugeFixing_sub_gaugeParameterTarget hV hR hk t x x')

lemma deformationOperator_zero_gaugeParameterTarget (hV : 𝒮.IsAdmissible) (hk : 7 ≤ k) (hR : 𝒮.IsLevelCompletion k J 𝒢 val) (t : ℝ) :
    𝒢.deformationOperator t 0 = (𝒮.configScale.continuousExtension 𝒮.equationScale (k + 1) k (𝒮.linearTerm t)).prod (𝒮.configScale.continuousExtension 𝒮.infinitesimalScale (k + 1) k (𝒮.sliceBaseOperator t)) := by
  have hD := ((Fact.out : LevelCompletionExtendsSmoothData) SX SY SL SA ST 𝒮 hV k hk J G 𝒢 val hR).2.2.2.1
  ext v <;> simp [ParametrizedGaugeSystem.deformationOperator, hD, hR.gaugeFixing_eq]

lemma isFiniteIndex_and_index_eq_symmetryValuedGauge (hV : 𝒮.IsAdmissible) (hk : 7 ≤ k) (hR : 𝒮.IsLevelCompletion k J 𝒢 val) (t : ℝ)
    (x : 𝒮.configScale.CompletedLevel (k + 1)) : IsFiniteIndex (𝒢.deformationOperator t x) ∧ index (𝒢.deformationOperator t x) = index (𝒢.deformationOperator t 0) := by
  have h0 : IsFiniteIndex (𝒢.deformationOperator t 0) := by rw [deformationOperator_zero_gaugeParameterTarget hV hk hR]; exact hV.isFiniteIndex_linearization t k
  have := ((Fact.out : IndexStability) _ _ (𝒢.deformationOperator t 0) h0).2.1 (𝒢.deformationOperator t x - 𝒢.deformationOperator t 0)
    (isCompactOperator_of_isFiniteRankLimit_gaugeParameterTarget (isFiniteRankLimit_deformationOperator_sub_gaugeParameterTarget hV hk hR t x 0))
  simpa using this

lemma index_deformationOperator_zero_eq_symmetryValuedGauge (hV : 𝒮.IsAdmissible) (hk : 7 ≤ k) (hR : 𝒮.IsLevelCompletion k J 𝒢 val) (t t' : ℝ) :
    index (𝒢.deformationOperator t 0) = index (𝒢.deformationOperator t' 0) := by
  let R : ℝ → 𝒮.configScale.CompletedLevel (k + 1) →L[ℝ] 𝒮.equationScale.CompletedLevel k × 𝒮.infinitesimalScale.CompletedLevel k := fun s =>
    (𝒮.configScale.continuousExtension 𝒮.equationScale (k + 1) k (𝒮.linearTerm (t + s * (t' - t)))).prod
      (𝒮.configScale.continuousExtension 𝒮.infinitesimalScale (k + 1) k (𝒮.sliceBaseOperator (t + s * (t' - t))))
  have hc : Continuous R := by
    have h1 := (hV.smoothFirstOrder_linearEquationTerm k).2.continuous
    have h2 := (hV.smoothFirstOrder_linearGaugeFixingTerm k).2.continuous
    exact (ContinuousLinearMap.prodₗᵢ ℝ).continuous.comp
      ((h1.comp (by fun_prop)).prodMk (h2.comp (by fun_prop)))
  have hF : ∀ s ∈ Set.Icc (0 : ℝ) 1, IsFiniteIndex (R s) := fun s _ => hV.isFiniteIndex_linearization _ k
  have := ((Fact.out : IndexStability) _ _ (R 0) (hF 0 (by simp))).2.2 R hc.continuousOn hF
  have e1 : t + 1 * (t' - t) = t' := by ring
  have e0 : t + 0 * (t' - t) = t := by ring
  simp only [R, e1, e0] at this
  rw [deformationOperator_zero_gaugeParameterTarget hV hk hR, deformationOperator_zero_gaugeParameterTarget hV hk hR]; exact this.symm

lemma infinitesimalAction_sub_zero_gaugeParameterTarget (hV : 𝒮.IsAdmissible) (hk : 7 ≤ k) (hR : 𝒮.IsLevelCompletion k J 𝒢 val) (t : ℝ) (x : 𝒮.configScale.CompletedLevel (k + 1)) :
    𝒢.infinitesimalAction t x - 𝒢.infinitesimalAction t 0 = (𝒮.algebraScale.bilinearExtension 𝒮.configScale 𝒮.configScale (k + 2) (k + 1) (k + 1) 𝒮.configRep).flip x ∘L
      𝒮.infinitesimalScale.continuousExtension 𝒮.algebraScale (k + 2) (k + 2) 𝒮.infinitesimalEmbedding := by
  have hd := ((Fact.out : LevelCompletionExtendsSmoothData) SX SY SL SA ST 𝒮 hV k hk J G 𝒢 val hR).2.2.1
  ext ξ
  simp [hd]

lemma isFiniteRankLimit_infinitesimalAction_sub_gaugeParameterTarget (hV : 𝒮.IsAdmissible) (hk : 7 ≤ k) (hR : 𝒮.IsLevelCompletion k J 𝒢 val) (t : ℝ)
    (x : 𝒮.configScale.CompletedLevel (k + 1)) : IsFiniteRankLimit (𝒢.infinitesimalAction t x - 𝒢.infinitesimalAction t 0) := by
  rw [infinitesimalAction_sub_zero_gaugeParameterTarget hV hk hR]
  have h1 := (hV.configRep_isTameBilinear (k + 2) (k + 1) (by omega) (by omega)).1
  have h2 := (hV.configRep_isTameBilinear (k + 1) (k + 1) (by omega) (by omega)).1
  exact isFiniteRankLimit_comp_clm _ (isFiniteRankLimit_bilinearExtension_left_gaugeParameterTarget (i := k + 1) _ _ _ _ hV.algebra_isAdmissible.hasCompactEmbedding h1 h2 x)

lemma gaugeFixing_comp_infinitesimalAction_zero_symmetryValued (hV : 𝒮.IsAdmissible) (hk : 7 ≤ k) (hR : 𝒮.IsLevelCompletion k J 𝒢 val) (t : ℝ) :
    𝒢.gaugeFixing t 0 ∘L 𝒢.infinitesimalAction t 0 = 𝒮.infinitesimalScale.continuousExtension 𝒮.infinitesimalScale (k + 2) k (𝒮.sliceOperator t 0 ∘ₗ 𝒮.infinitesimalAction t 0) := by
  have h := ((Fact.out : LevelCompletionExtendsSmoothData) SX SY SL SA ST 𝒮 hV k hk J G 𝒢 val hR).2.2.2.2 t 0
  rw [map_zero] at h
  rw [h.2.2.2.2.1, h.2.2.2.2.2.2, continuousExtension_comp_symmetryValuedGauge _ _ _ _ _ h.2.1 h.2.2.2.1]

lemma isFiniteIndex_gaugeFixing_comp_infinitesimalAction_index_zero (hV : 𝒮.IsAdmissible) (hk : 7 ≤ k) (hR : 𝒮.IsLevelCompletion k J 𝒢 val) (t : ℝ)
    (x : 𝒮.configScale.CompletedLevel (k + 1)) : IsFiniteIndex (𝒢.gaugeFixing t x ∘L 𝒢.infinitesimalAction t x) ∧ index (𝒢.gaugeFixing t x ∘L 𝒢.infinitesimalAction t x) = 0 := by
  have hl := hV.hasEllipticRegularity_gaugeFixing_comp_orbit t 0
  have h0 : IsFiniteIndex (𝒢.gaugeFixing t 0 ∘L 𝒢.infinitesimalAction t 0) ∧ index (𝒢.gaugeFixing t 0 ∘L 𝒢.infinitesimalAction t 0) = 0 := by
    rw [gaugeFixing_comp_infinitesimalAction_zero_symmetryValued hV hk hR]; exact ⟨(hl.1.isFiniteIndex_and_index_eq k).1, (hl.1.isFiniteIndex_and_index_eq k).2.trans hl.2.1⟩
  have e : 𝒢.gaugeFixing t x ∘L 𝒢.infinitesimalAction t x - 𝒢.gaugeFixing t 0 ∘L 𝒢.infinitesimalAction t 0 =
      𝒢.gaugeFixing t x ∘L (𝒢.infinitesimalAction t x - 𝒢.infinitesimalAction t 0) + (𝒢.gaugeFixing t x - 𝒢.gaugeFixing t 0) ∘L 𝒢.infinitesimalAction t 0 := by
    rw [ContinuousLinearMap.comp_sub, ContinuousLinearMap.sub_comp]; abel
  have hK : IsFiniteRankLimit (𝒢.gaugeFixing t x ∘L 𝒢.infinitesimalAction t x - 𝒢.gaugeFixing t 0 ∘L 𝒢.infinitesimalAction t 0) := by
    rw [e]
    exact isFiniteRankLimit_add_gaugeParameterTarget (isFiniteRankLimit_clm_comp _ (isFiniteRankLimit_infinitesimalAction_sub_gaugeParameterTarget hV hk hR t x))
      (isFiniteRankLimit_comp_clm _ (isFiniteRankLimit_gaugeFixing_sub_gaugeParameterTarget hV hR hk t x 0))
  have := ((Fact.out : IndexStability) _ _ _ h0.1).2.1 _ (isCompactOperator_of_isFiniteRankLimit_gaugeParameterTarget hK)
  simp only [add_sub_cancel] at this
  exact ⟨this.1, this.2.trans h0.2⟩

lemma isInvertible_iff_injective_gaugeFixing_comp (hV : 𝒮.IsAdmissible) (hk : 7 ≤ k) (hR : 𝒮.IsLevelCompletion k J 𝒢 val) (t : ℝ)
    (x : 𝒮.configScale.CompletedLevel (k + 1)) :
    (𝒢.gaugeFixing t x ∘L 𝒢.infinitesimalAction t x).IsInvertible ↔ Function.Injective (𝒢.gaugeFixing t x ∘L 𝒢.infinitesimalAction t x) := by
  constructor
  · rintro ⟨e, he⟩; rw [← he]; exact e.injective
  · intro hi
    have h := isFiniteIndex_gaugeFixing_comp_infinitesimalAction_index_zero hV hk hR t x
    exact ((Fact.out : IndexCalculus) _ _ _).2.1 h.1 h.2 (Or.inl (LinearMap.ker_eq_bot.mpr hi))

lemma isFiniteRankLimit_fderiv_equationAction_gaugeParameterTarget (hV : 𝒮.IsAdmissible) (hR : 𝒮.IsLevelCompletion k J 𝒢 val) (hk : 7 ≤ k) (y : 𝒮.equationScale.CompletedLevel k)
    (ξ₀ : 𝒮.infinitesimalScale.CompletedLevel (k + 2)) : IsFiniteRankLimit (fderiv ℝ (fun ξ => 𝒢.equationAction (𝒢.expMap ξ) y) ξ₀) := by
  set B := (𝒮.algebraScale.bilinearExtension 𝒮.equationScale 𝒮.equationScale (k + 2) k k 𝒮.equationRep).flip y with hBdef
  have hB : IsFiniteRankLimit B := by
    have h1 := (hV.equationRep_isTameBilinear (k + 2) k (by omega) (by omega)).1
    have h2 := (hV.equationRep_isTameBilinear (k + 1) k (by omega) (by omega)).1
    exact isFiniteRankLimit_bilinearExtension_left_gaugeParameterTarget (i := k + 1) _ _ _ _ hV.algebra_isAdmissible.hasCompactEmbedding h1 h2 y
  set g : 𝒮.infinitesimalScale.CompletedLevel (k + 2) → 𝒮.algebraScale.CompletedLevel (k + 2) :=
    fun ξ => 𝒮.expLevel (k + 2) (𝒮.infinitesimalScale.continuousExtension 𝒮.algebraScale (k + 2) (k + 2) 𝒮.infinitesimalEmbedding ξ) with hgdef
  have hg : DifferentiableAt ℝ g ξ₀ := by
    simp only [hgdef, ScaledGaugeSystem.expLevel]
    set M := (𝒮.algebraScale.bilinearExtension 𝒮.algebraScale 𝒮.algebraScale (k + 2) (k + 2) (k + 2) 𝒮.mul) ∘L
      𝒮.infinitesimalScale.continuousExtension 𝒮.algebraScale (k + 2) (k + 2) 𝒮.infinitesimalEmbedding
    have h1 : DifferentiableAt ℝ (fun ξ => M ξ) ξ₀ := M.differentiableAt
    have h2 := (NormedSpace.exp_analytic (𝕂 := ℝ) (M ξ₀)).differentiableAt
    exact (h2.comp ξ₀ h1).clm_apply (differentiableAt_const _)
  have hf : (fun ξ => 𝒢.equationAction (𝒢.expMap ξ) y) = B ∘ g := by
    funext ξ; simp only [Function.comp, hR.equationAction_eq, hR.expMap_eq_exp, hBdef, hgdef, ContinuousLinearMap.flip_apply]
  rw [hf, (B.hasFDerivAt.comp ξ₀ hg.hasFDerivAt).fderiv]
  exact isFiniteRankLimit_comp_clm _ hB

end
end DeformationOperatorFiniteIndexGaugeAlgebraTarget
open DeformationOperatorFiniteIndexGaugeAlgebraTarget

theorem levelCompletionFiniteIndex_of_axioms [Fact ContinuousExtensionProperties] [Fact InclusionProperties] [Fact ApproximableIsClosedIdeal] [Fact LevelCompletionExtendsSmoothData] [Fact IndexStability]
    [Fact IndexCalculus] : LevelCompletionFiniteIndex := by
  intro SX SY SL SA ST _ _ _ _ _ _ _ _ _ _ 𝒮 hV k hk J G _ 𝒢 val hR
  refine ⟨fun t x => ⟨(isFiniteIndex_and_index_eq_symmetryValuedGauge hV hk hR t x).1, fun x' => isFiniteRankLimit_deformationOperator_sub_gaugeParameterTarget hV hk hR t x x'⟩,
    fun t t' x x' => (isFiniteIndex_and_index_eq_symmetryValuedGauge hV hk hR t x).2.trans ((index_deformationOperator_zero_eq_symmetryValuedGauge hV hk hR t t').trans
      (isFiniteIndex_and_index_eq_symmetryValuedGauge hV hk hR t' x').2.symm),
    fun t x => isInvertible_iff_injective_gaugeFixing_comp hV hk hR t x, fun y => isFiniteRankLimit_fderiv_equationAction_gaugeParameterTarget hV hR hk y 0, fun y ξ₀ => isFiniteRankLimit_fderiv_equationAction_gaugeParameterTarget hV hR hk y ξ₀⟩

instance instFactLevelCompletionFiniteIndex
    [Fact ContinuousExtensionProperties] [Fact InclusionProperties] [Fact ApproximableIsClosedIdeal] [Fact LevelCompletionExtendsSmoothData] [Fact IndexStability]
    [Fact IndexCalculus] : Fact LevelCompletionFiniteIndex := ⟨levelCompletionFiniteIndex_of_axioms⟩

end MonopoleEquations
