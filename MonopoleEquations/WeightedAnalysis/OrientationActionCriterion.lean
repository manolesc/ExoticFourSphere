import MonopoleEquations.WeightedAnalysis.DeformationOperatorAtZeroIndex
open scoped Topology
open Set
noncomputable section
namespace MonopoleEquations
namespace DeformationOperatorAtZero

variable {SX SY SL SV SA ST : Type} [AddCommGroup SX] [Module ℝ SX] [AddCommGroup SY] [Module ℝ SY]
  [AddCommGroup SL] [Module ℝ SL] [AddCommGroup SV] [Module ℝ SV] [AddCommGroup SA] [Module ℝ SA]
  [AddCommGroup ST] [Module ℝ ST]

set_option maxHeartbeats 1600000 in
theorem orientationActionSign_deformationOperator_eq_one [Fact SliceCompletionValues] [Fact RegularitySplitTarget] [Fact SliceCompletionFiniteIndex] [Fact SliceCompletionGlobalAxioms] [Fact HypoellipticLowerOrderPerturbation] [Fact ContinuousExtensionProperties]
    [Fact InclusionProperties] [Fact ApproximableIsClosedIdeal] [Fact OrientationActionSignCalculus] [Fact OrientationActionSignHomotopyInvariant] [Fact OrientationActionSignComplexAndScalar]
    (𝒮 : ScaledGaugeSliceSystem SX SY SL SV SA ST) (hV : 𝒮.IsWellPosed) (J : Set ℝ) (G : Type) [Group G]
    (𝒢 : ParametrizedGaugeSystem (𝒮.configScale.CompletedLevel (7 + 1)) (𝒮.equationScale.CompletedLevel 7) (𝒮.infinitesimalScale.CompletedLevel (7 + 2)) (𝒮.sliceScale.CompletedLevel 7) G) (val : G → 𝒮.algebraScale.CompletedLevel (7 + 2))
    (hR : 𝒮.IsLevelCompletion 7 J 𝒢 val) (t : ℝ) (hOri : 𝒮.IsComplexOrientableAt t) (g : SA) (hg : g ∈ 𝒮.gaugeGroup) (γ : G)
    (hγ : val γ = 𝒮.algebraScale.toCompletedLevel (7 + 2) g) :
    orientationActionSign (𝒢.deformationOperator t 0) (𝒢.configurationAction γ) ((𝒢.equationAction γ).prodCongr (𝒢.gaugeFixingAction γ)) = 1 := by
  obtain ⟨SW, inst1, inst2, σW, pY, pM, iY, iM, T₀, B, K, Jx, Jx', hσW, hSp, hpYT, hDT, hK, hB, hHy, -,
    hJ, hJ', hJJ, hJJ', hTJ, hGs⟩ := hOri
  obtain ⟨hρJ, hρJ', hρB⟩ := hGs g hg
  set ρW := iY ∘ₗ 𝒮.equationAction g ∘ₗ pY + iM ∘ₗ 𝒮.gaugeFixingAction g ∘ₗ pM with hρW
  have hT₀b : 𝒮.configScale.IsBoundedLinear σW (7 + 1) 7 T₀ := by
    have := (hHy 0 ⟨le_rfl, zero_le_one⟩).isBoundedLinear 7; rwa [zero_smul, add_zero] at this
  have hBb : 𝒮.configScale.IsBoundedLinear σW (7 + 1) 7 B := hB 7
  have hKb : 𝒮.configScale.IsBoundedLinear σW (7 + 1) 7 K := isBoundedLinear_succ _ _ 7 K (hK 7)
  have hHy1 : InnerProductScale.HasEllipticRegularity 𝒮.configScale σW 1 (T₀ + B) := by
    have := hHy 1 ⟨zero_le_one, le_rfl⟩; rwa [one_smul] at this
  have hAdd := (Fact.out : HypoellipticLowerOrderPerturbation) SX 𝒮.configScale SW σW 0 (T₀ + B) K hV.isAdmissible_config hσW hHy1 (fun k => hK k)
  have hHyT : InnerProductScale.HasEllipticRegularity 𝒮.configScale σW 1 (T₀ + B + K) := hAdd.1
  have hWc : IsFiniteRankLimit (𝒮.configScale.continuousExtension σW (7 + 1) 7 K) := hAdd.2.2 7
  have hFT : IsFiniteIndex (𝒮.configScale.continuousExtension σW (7 + 1) 7 (T₀ + B + K)) := (hHyT.isFiniteIndex_and_index_eq 7).1
  obtain ⟨-, e, he, hes, hTe⟩ :=
    deformationOperator_zero_eq_splitting_comp 𝒮 hV J G 𝒢 val hR t σW pY pM iY iM (T₀ + B + K) hσW hSp hHyT hpYT hDT
  obtain ⟨-, -, haX, haY, haL, -⟩ := ((Fact.out : SliceCompletionValues) _ _ _ _ _ _ 𝒮 hV 7 le_rfl J G 𝒢 val hR).2.1 g γ hγ
  have hρXb : 𝒮.configScale.IsBoundedLinear 𝒮.configScale (7 + 1) (7 + 1) (𝒮.configAction g) :=
    isBoundedLinear_of_isBoundedBilinear _ _ _ _ _ _ _ (hV.isTameBilinear_configAction (7 + 1) (7 + 1) (by norm_num) le_rfl).1 g
  have hρYb : 𝒮.equationScale.IsBoundedLinear 𝒮.equationScale 7 7 (𝒮.equationAction g) := isBoundedLinear_of_isBoundedBilinear _ _ _ _ _ _ _ (hV.isTameBilinear_equationAction 7 7 le_rfl le_rfl).1 g
  have hρbd : 𝒮.sliceScale.IsBoundedLinear 𝒮.sliceScale 7 7 (𝒮.gaugeFixingAction g) := isBoundedLinear_of_isBoundedBilinear _ _ _ _ _ _ _ (hV.isTameBilinear_gaugeFixingAction 7 7 le_rfl le_rfl).1 g
  have ha : ∀ u, 𝒢.configurationAction γ (𝒮.configScale.toCompletedLevel (7 + 1) u) = 𝒮.configScale.toCompletedLevel (7 + 1) (𝒮.configAction g u) := fun u => by
    rw [← continuousExtension_toCompletedLevel _ _ _ _ _ hρXb, ← haX]; rfl
  have hbY : ∀ y, 𝒢.equationAction γ (𝒮.equationScale.toCompletedLevel 7 y) = 𝒮.equationScale.toCompletedLevel 7 (𝒮.equationAction g y) := fun y => by
    rw [← continuousExtension_toCompletedLevel _ _ _ _ _ hρYb, ← haY]; rfl
  have hbL : ∀ z, 𝒢.gaugeFixingAction γ (𝒮.sliceScale.toCompletedLevel 7 z) = 𝒮.sliceScale.toCompletedLevel 7 (𝒮.gaugeFixingAction g z) := fun z => by
    rw [← continuousExtension_toCompletedLevel _ _ _ _ _ hρbd, ← haL]; rfl
  have hpYb : σW.IsBoundedLinear 𝒮.equationScale 7 7 pY := hSp.isOrderZeroWithAdjoint_left.adjoint_bounded 7
  have hpbd : σW.IsBoundedLinear 𝒮.sliceScale 7 7 pM := hSp.isOrderZeroWithAdjoint_right.adjoint_bounded 7
  have hiYb : 𝒮.equationScale.IsBoundedLinear σW 7 7 iY := hSp.isOrderZeroWithAdjoint_left.bounded 7
  have hibd : 𝒮.sliceScale.IsBoundedLinear σW 7 7 iM := hSp.isOrderZeroWithAdjoint_right.bounded 7
  have hb' : ∀ w, e.trans (((𝒢.equationAction γ).prodCongr (𝒢.gaugeFixingAction γ)).trans e.symm) (σW.toCompletedLevel 7 w) = σW.toCompletedLevel 7 (ρW w) :=
    fun w => by
      simp only [ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.prodCongr_apply, he]
      rw [continuousExtension_toCompletedLevel _ _ _ _ _ hpYb, continuousExtension_toCompletedLevel _ _ _ _ _ hpbd, hbY, hbL, hes, continuousExtension_toCompletedLevel _ _ _ _ _ hiYb,
        continuousExtension_toCompletedLevel _ _ _ _ _ hibd, ← map_add]
      rfl
  set b' := e.trans (((𝒢.equationAction γ).prodCongr (𝒢.gaugeFixingAction γ)).trans e.symm) with hb'd
  set U := 𝒮.configScale.continuousExtension σW (7 + 1) 7 T₀ with hUd
  set V := 𝒮.configScale.continuousExtension σW (7 + 1) 7 B with hVd
  set W := 𝒮.configScale.continuousExtension σW (7 + 1) 7 K with hWd
  have hUι : ∀ u, U (𝒮.configScale.toCompletedLevel (7 + 1) u) = σW.toCompletedLevel 7 (T₀ u) := fun u => continuousExtension_toCompletedLevel _ _ _ _ _ hT₀b u
  have hVι : ∀ u, V (𝒮.configScale.toCompletedLevel (7 + 1) u) = σW.toCompletedLevel 7 (B u) := fun u => continuousExtension_toCompletedLevel _ _ _ _ _ hBb u
  have hWι : ∀ u, W (𝒮.configScale.toCompletedLevel (7 + 1) u) = σW.toCompletedLevel 7 (K u) := fun u => continuousExtension_toCompletedLevel _ _ _ _ _ hKb u
  have hTsum : 𝒮.configScale.continuousExtension σW (7 + 1) 7 (T₀ + B + K) = U + V + W :=
    ext_toCompletedLevel _ _ _ _ fun u => by
      rw [continuousExtension_toCompletedLevel _ _ _ _ _ (hHyT.isBoundedLinear 7)]
      simp only [ContinuousLinearMap.add_apply]
      rw [hUι, hVι, hWι, ← map_add, ← map_add]; rfl
  have hPre := (Fact.out : SliceCompletionGlobalAxioms) _ _ _ _ _ _ 𝒮 hV 7 le_rfl J G 𝒢 val hR
  have hCT : IsFiniteRankLimit (conjugate (𝒢.configurationAction γ) b' (U + V + W) - (U + V + W)) := by
    have h1 : IsFiniteRankLimit (conjugate (𝒢.configurationAction γ) ((𝒢.equationAction γ).prodCongr (𝒢.gaugeFixingAction γ)) (𝒢.deformationOperator t 0) - 𝒢.deformationOperator t 0) := by
      rw [← InvariantOrientationSeparateGauge.deformationOperator_action_zero_separateGauge 𝒢 hPre t γ]
      exact (((Fact.out : SliceCompletionFiniteIndex) _ _ _ _ _ _ 𝒮 hV 7 le_rfl J G 𝒢 val hR).1 t (𝒢.action t γ 0)).2 0
    have h2 : conjugate (𝒢.configurationAction γ) b' (U + V + W) - (U + V + W) =
        ((e.symm : _ →L[ℝ] σW.CompletedLevel 7)) ∘L
          (conjugate (𝒢.configurationAction γ) ((𝒢.equationAction γ).prodCongr (𝒢.gaugeFixingAction γ)) (𝒢.deformationOperator t 0) - 𝒢.deformationOperator t 0) := by
      rw [hTe, ← hTsum]; ext1 x; simp [conjugate, hb'd]; rfl
    rw [h2]; exact isFiniteRankLimit_clm_comp _ _ h1
  have hCW : IsFiniteRankLimit (conjugate (𝒢.configurationAction γ) b' W - W) := isFiniteRankLimit_sub _ _ (isFiniteRankLimit_conjugate _ _ _ hWc) hWc
  have hM : 𝒮.configScale.IsBoundedLinear σW 7 7 (ρW ∘ₗ B - B ∘ₗ 𝒮.configAction g) := hρB 7
  have hincl : IsFiniteRankLimit (𝒮.configScale.inclusion (7 + 1) 7) :=
    ((Fact.out : InclusionProperties) SX 𝒮.configScale).2.1 hV.isAdmissible_config.hasCompactEmbedding (7 + 1) 7 (by norm_num)
  have hCV : IsFiniteRankLimit (conjugate (𝒢.configurationAction γ) b' V - V) := by
    have h3 : (b' : σW.CompletedLevel 7 →L[ℝ] σW.CompletedLevel 7) ∘L V - V ∘L (𝒢.configurationAction γ : 𝒮.configScale.CompletedLevel (7 + 1) →L[ℝ] 𝒮.configScale.CompletedLevel (7 + 1)) =
        𝒮.configScale.continuousExtension σW 7 7 (ρW ∘ₗ B - B ∘ₗ 𝒮.configAction g) ∘L 𝒮.configScale.inclusion (7 + 1) 7 :=
      ext_toCompletedLevel _ _ _ _ fun u => by
        simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearEquiv.coe_coe]
        rw [inclusion_toCompletedLevel _ _ _ (by norm_num), continuousExtension_toCompletedLevel _ _ _ _ _ hM, hVι, ha, hVι, hb', LinearMap.sub_apply,
          map_sub]; rfl
    have h4 : conjugate (𝒢.configurationAction γ) b' V - V =
        ((b' : σW.CompletedLevel 7 →L[ℝ] σW.CompletedLevel 7) ∘L V - V ∘L (𝒢.configurationAction γ : 𝒮.configScale.CompletedLevel (7 + 1) →L[ℝ] 𝒮.configScale.CompletedLevel (7 + 1))) ∘L
          ((𝒢.configurationAction γ).symm : 𝒮.configScale.CompletedLevel (7 + 1) →L[ℝ] 𝒮.configScale.CompletedLevel (7 + 1)) := by
      ext1 x; simp [conjugate]
    rw [h4, h3]; exact isFiniteRankLimit_comp_clm _ _ (isFiniteRankLimit_clm_comp _ _ hincl)
  have hCU : IsFiniteRankLimit (conjugate (𝒢.configurationAction γ) b' U - U) := by
    have : conjugate (𝒢.configurationAction γ) b' U - U =
        (conjugate (𝒢.configurationAction γ) b' (U + V + W) - (U + V + W)) - (conjugate (𝒢.configurationAction γ) b' V - V) - (conjugate (𝒢.configurationAction γ) b' W - W) := by
      rw [conjugate_add, conjugate_add]; abel
    rw [this]; exact isFiniteRankLimit_sub _ _ (isFiniteRankLimit_sub _ _ hCT hCV) hCW
  have hCR : ∀ s : ℝ, IsFiniteRankLimit (conjugate (𝒢.configurationAction γ) b' (U + s • V) - (U + s • V)) := fun s => by
    have : conjugate (𝒢.configurationAction γ) b' (U + s • V) - (U + s • V) = (conjugate (𝒢.configurationAction γ) b' U - U) + s • (conjugate (𝒢.configurationAction γ) b' V - V) := by
      rw [conjugate_add, conjugate_smul, smul_sub]; abel
    rw [this]; exact isFiniteRankLimit_add _ _ hCU (isFiniteRankLimit_smul _ _ hCV)
  have hFR : ∀ s ∈ Icc (0 : ℝ) 1, IsFiniteIndex (U + s • V) := fun s hs => by
    rw [hUd, hVd, ← continuousExtension_add_smul _ _ _ _ _ _ _ hT₀b hBb]; exact ((hHy s hs).isFiniteIndex_and_index_eq 7).1
  have hstep1 : orientationActionSign (U + V + W) (𝒢.configurationAction γ) b' = orientationActionSign (U + (1 : ℝ) • V) (𝒢.configurationAction γ) b' :=
    (((Fact.out : OrientationActionSignCalculus) _ _ (U + (1 : ℝ) • V) (hFR 1 ⟨zero_le_one, le_rfl⟩)).2 (𝒢.configurationAction γ) b'
      (hCR 1)).1 (U + V + W) (by rw [one_smul, show U + V + W - (U + V) = W by abel]; exact hWc)
  have hstep2 := (Fact.out : OrientationActionSignHomotopyInvariant) _ _ (fun s : ℝ => U + s • V) (𝒢.configurationAction γ) b'
    (continuous_const.add (continuous_id.smul continuous_const)).continuousOn
    (fun s hs => ⟨hFR s hs, hCR s⟩)
  simp only [zero_smul, add_zero] at hstep2
  have hFU : IsFiniteIndex U := by simpa using hFR 0 ⟨le_rfl, zero_le_one⟩
  set 𝕁 := 𝒮.configScale.continuousExtension 𝒮.configScale (7 + 1) (7 + 1) Jx with h𝕁d
  set 𝕁' := σW.continuousExtension σW 7 7 Jx' with h𝕁'd
  have hJι : ∀ u, 𝕁 (𝒮.configScale.toCompletedLevel (7 + 1) u) = 𝒮.configScale.toCompletedLevel (7 + 1) (Jx u) := fun u => continuousExtension_toCompletedLevel _ _ _ _ _ (hJ (7 + 1)) u
  have hJ'ι : ∀ w, 𝕁' (σW.toCompletedLevel 7 w) = σW.toCompletedLevel 7 (Jx' w) := fun w => continuousExtension_toCompletedLevel _ _ _ _ _ (hJ' 7) w
  have c1 : 𝕁 ∘L 𝕁 = -1 := ext_toCompletedLevel _ _ _ _ fun u => by
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.neg_apply, ContinuousLinearMap.one_apply]
    rw [hJι, hJι, hJJ, map_neg]
  have c2 : 𝕁' ∘L 𝕁' = -1 := ext_toCompletedLevel _ _ _ _ fun w => by
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.neg_apply, ContinuousLinearMap.one_apply]
    rw [hJ'ι, hJ'ι, hJJ', map_neg]
  have c3 : U ∘L 𝕁 = 𝕁' ∘L U := ext_toCompletedLevel _ _ _ _ fun u => by
    simp only [ContinuousLinearMap.comp_apply]
    rw [hJι, hUι, hUι, hJ'ι, hTJ]
  have c4 : (𝒢.configurationAction γ : 𝒮.configScale.CompletedLevel (7 + 1) →L[ℝ] 𝒮.configScale.CompletedLevel (7 + 1)) ∘L 𝕁 = 𝕁 ∘L (𝒢.configurationAction γ : _ →L[ℝ] _) :=
    ext_toCompletedLevel _ _ _ _ fun u => by
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
      rw [hJι, ha, ha, hJι, hρJ]
  have c5 : (b' : σW.CompletedLevel 7 →L[ℝ] σW.CompletedLevel 7) ∘L 𝕁' = 𝕁' ∘L (b' : _ →L[ℝ] _) :=
    ext_toCompletedLevel _ _ _ _ fun w => by
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
      rw [hJ'ι, hb', hb', hJ'ι, hρJ']
  have hcx := ((Fact.out : OrientationActionSignComplexAndScalar) _ _ U hFU (𝒢.configurationAction γ) b').1 hCU 𝕁 𝕁' c1 c2 c3 c4 c5
  rw [hTe, orientationActionSign_equiv_comp _ hFT e _ _ (by rw [hTsum]; exact hCT), hTsum, hstep1, hstep2, hcx]

end DeformationOperatorAtZero

theorem orientationActionTrivialCriterion_holds [Fact SliceCompletionValues] [Fact RegularitySplitTarget] [Fact SliceCompletionFiniteIndex] [Fact SliceCompletionGlobalAxioms] [Fact HypoellipticLowerOrderPerturbation]
    [Fact IndexHomotopyAndSymmetry] [Fact ContinuousExtensionProperties] [Fact InclusionProperties] [Fact ApproximableIsClosedIdeal] [Fact OrientationActionSignCalculus] [Fact OrientationActionSignHomotopyInvariant]
    [Fact OrientationActionSignComplexAndScalar] : OrientationActionTrivialCriterion := by
  intro SX SY SL SV SA ST _ _ _ _ _ _ _ _ _ _ _ _ 𝒮 hV J G _ 𝒢 val hR _ t hOri
  exact ⟨fun x => DeformationOperatorAtZero.index_deformationOperator_eq_zero 𝒮 hV J G 𝒢 val hR t hOri x,
    fun g hg γ hγ => DeformationOperatorAtZero.orientationActionSign_deformationOperator_eq_one 𝒮 hV J G 𝒢 val hR t hOri g hg γ hγ⟩

instance instFactOrientationActionTrivialCriterion
    [Fact SliceCompletionValues] [Fact RegularitySplitTarget] [Fact SliceCompletionFiniteIndex] [Fact SliceCompletionGlobalAxioms] [Fact HypoellipticLowerOrderPerturbation]
    [Fact IndexHomotopyAndSymmetry] [Fact ContinuousExtensionProperties] [Fact InclusionProperties] [Fact ApproximableIsClosedIdeal] [Fact OrientationActionSignCalculus] [Fact OrientationActionSignHomotopyInvariant]
    [Fact OrientationActionSignComplexAndScalar] : Fact OrientationActionTrivialCriterion := ⟨orientationActionTrivialCriterion_holds⟩

end MonopoleEquations
