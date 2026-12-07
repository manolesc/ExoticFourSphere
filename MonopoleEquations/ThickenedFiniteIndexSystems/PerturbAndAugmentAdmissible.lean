import MonopoleEquations.ThickenedFiniteIndexSystems.PerturbAndAugmentDerivative
open scoped Topology ContDiff
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace PerturbAndAugmentIndex
open ParametrizedGaugeSystem

section
variable {X Y L L' G : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [NormedAddCommGroup L] [NormedSpace ℝ L]
  [CompleteSpace L] [NormedAddCommGroup L'] [NormedSpace ℝ L'] [CompleteSpace L'] [Group G]
  (𝒢 : ParametrizedGaugeSystem X Y L L' G) {q : ℕ} (σ : ℝ → X → Y) (κ : ℝ → X → RealCoordinateSpace q) (O : Set (ℝ × X))
  [Fact ApproximableIsClosedIdeal] [Fact IndexCalculus] [Fact IndexStability]

theorem perturbAndAugment_isFiniteIndex_index_sub (hV : 𝒢.IsAdmissible) (hO : 𝒢.IsOpenInvariant O) (hσ : 𝒢.IsEquivariantPerturbation (𝒢.domain ∩ O) σ)
    (hκ : ContDiffOn ℝ ∞ (fun z : ℝ × X => κ z.1 z.2) (𝒢.domain ∩ O)) {t : ℝ} {x : X} (h : (t, x) ∈ 𝒢.domain ∩ O) :
    IsFiniteIndex ((𝒢.perturbAndAugment σ κ O).deformationOperator t x) ∧ index ((𝒢.perturbAndAugment σ κ O).deformationOperator t x) = index (𝒢.deformationOperator t x) - q ∧
    ∀ R : ℝ → X →L[ℝ] (Y × L') × RealCoordinateSpace q, IsFiniteRankLimit ((𝒢.deformationOperator t x).prod (0 : X →L[ℝ] RealCoordinateSpace q) - R t) →
      IsFiniteRankLimit (((𝒢.perturbAndAugment σ κ O).deformationOperator t x).prod (0 : X →L[ℝ] RealCoordinateSpace 0) - augmentedLinearMap R t) := by
  have hU := hV.isOpen_domain.inter hO.1
  have hF := differentiableAt_of_contDiffOn_uncurry hV.contDiffOn_equation hV.isOpen_domain h.1
  have hσd := differentiableAt_of_contDiffOn_uncurry hσ.contDiffOn hU h
  have hκd := differentiableAt_of_contDiffOn_uncurry hκ hU h
  rw [perturbAndAugment_deformationOperator_eq 𝒢 σ κ O hF hσd hκd]
  have h1 := isFiniteIndex_add_and_index_eq (hV.isFiniteIndex_deformationOperator t x h.1) (isFiniteRankLimit_prod (hσ.isFiniteRankLimit_fderiv t x h) (isFiniteRankLimit_zero (E := X) (F := L')))
  have h2 := isFiniteIndex_prod_and_index_eq h1.1 (fderiv ℝ (κ t) x)
  have h3 := isFiniteIndex_equiv_comp_and_index_eq (prodRightComm Y L' (RealCoordinateSpace q)) h2.1
  refine ⟨h3.1, by rw [h3.2, h2.2, h1.2], fun R hR => ?_⟩
  convert isFiniteRankLimit_comp_left (prodRightCommProdZero Y L' q : ((Y × L') × RealCoordinateSpace q) →L[ℝ] (((Y × RealCoordinateSpace q) × L') × RealCoordinateSpace 0))
    (isFiniteRankLimit_add hR (isFiniteRankLimit_prod (isFiniteRankLimit_prod (hσ.isFiniteRankLimit_fderiv t x h) (isFiniteRankLimit_zero (E := X) (F := L'))) (isFiniteRankLimit_of_realCoordinateSpace (fderiv ℝ (κ t) x))))
    using 1
  rw [augmentedLinearMap_eq_comp]
  ext v <;> simp [prodRightCommProdZero_apply, prodRightComm_apply] <;> abel

theorem perturbAndAugment_isAdmissible (hV : 𝒢.IsAdmissible) (hO : 𝒢.IsOpenInvariant O) (hσ : 𝒢.IsEquivariantPerturbation (𝒢.domain ∩ O) σ)
    (hκ : ContDiffOn ℝ ∞ (fun z : ℝ × X => κ z.1 z.2) (𝒢.domain ∩ O))
    (hκi : ∀ t x g, (t, x) ∈ 𝒢.domain ∩ O → κ t (𝒢.action t g x) = κ t x) : (𝒢.perturbAndAugment σ κ O).IsAdmissible where
  act_one := hV.act_one
  act_mul := hV.act_mul
  act_sub_act := hV.act_sub_act
  contDiff_act_zero := hV.contDiff_act_zero
  exp_zero := hV.exp_zero
  contDiff_act_exp := hV.contDiff_act_exp
  contDiff_equationAction_exp := by
    show ContDiff ℝ ∞ fun ξ => ((𝒢.perturbAndAugment σ κ O).equationAction (𝒢.expMap ξ) : (Y × RealCoordinateSpace q) →L[ℝ] (Y × RealCoordinateSpace q))
    have : (fun ξ => ((𝒢.perturbAndAugment σ κ O).equationAction (𝒢.expMap ξ) : (Y × RealCoordinateSpace q) →L[ℝ] (Y × RealCoordinateSpace q))) =
        fun ξ => ContinuousLinearMap.prodMapL ℝ Y Y (RealCoordinateSpace q) (RealCoordinateSpace q)
          ((𝒢.equationAction (𝒢.expMap ξ) : Y →L[ℝ] Y), ContinuousLinearMap.id ℝ (RealCoordinateSpace q)) := by
      funext ξ; exact ContinuousLinearMap.ext fun p => rfl
    rw [this]
    exact (ContinuousLinearMap.prodMapL ℝ Y Y (RealCoordinateSpace q) (RealCoordinateSpace q)).contDiff.comp (hV.contDiff_equationAction_exp.prodMk contDiff_const)
  isOpen_domain := hV.isOpen_domain.inter hO.1
  act_mem_domain t x g h := ⟨hV.act_mem_domain t x g h.1, hO.2 t x g h.2⟩
  contDiffOn_equation := ((hV.contDiffOn_equation.mono inter_subset_left).add hσ.contDiffOn).prodMk hκ
  equation_act t x g h := by
    show (𝒢.fieldEquation t (𝒢.action t g x) + σ t (𝒢.action t g x), κ t (𝒢.action t g x)) =
      ((𝒢.equationAction g) (𝒢.fieldEquation t x + σ t x), κ t x)
    rw [hV.equation_act t x g h.1, hσ.apply_action_eq t x g h, hκi t x g h, map_add]
  continuousOn_gaugeFixing := hV.continuousOn_gaugeFixing.mono inter_subset_left
  gaugeFixing_act t x g v h := hV.gaugeFixing_act t x g v h.1
  isInvertible_gaugeFixing_comp_infinitesimalAction t x h := hV.isInvertible_gaugeFixing_comp_infinitesimalAction t x h.1
  isFiniteIndex_deformationOperator t x h := (perturbAndAugment_isFiniteIndex_index_sub 𝒢 σ κ O hV hO hσ hκ h).1
  actsTrivially_of_act_eq_self t x g h hx := by
    obtain ⟨h1, h2, h3⟩ := hV.actsTrivially_of_act_eq_self t x g h.1 hx
    refine ⟨h1, ?_, h3⟩
    rw [perturbAndAugment_equationAction, h2]
    exact ContinuousLinearEquiv.ext (funext fun p => rfl)
  exists_subseq_eq_mul_exp_of_tendsto_act z g z₀ y h := hV.exists_subseq_eq_mul_exp_of_tendsto_act z g z₀ y h.1

theorem perturbAndAugment_admitsCutoffPerturbation (hA : 𝒢.AdmitsCutoffPerturbation) : (𝒢.perturbAndAugment σ κ O).AdmitsCutoffPerturbation where
  hasSmoothBumpFunction := hA.hasSmoothBumpFunction
  isFiniteRankLimit_fderiv_equationAction ξ y := isFiniteRankLimit_fderiv_prod_const (fun η => 𝒢.equationAction (𝒢.expMap η) y.1) y.2 ξ (hA.isFiniteRankLimit_fderiv_equationAction ξ y.1)
  exists_norm_equationAction_le z g z₀ C hz₀ hz hb := by
    obtain ⟨C', hC'⟩ := hA.exists_norm_equationAction_le z g z₀ C hz₀.1 hz hb
    exact ⟨max C' 1, fun n => ⟨(norm_prodCongr_refl_le (𝒢.equationAction (g n)⁻¹)).trans (max_le_max (hC' n).1 le_rfl),
      (norm_prodCongr_refl_le (𝒢.equationAction (g n))).trans (max_le_max (hC' n).2 le_rfl)⟩⟩

theorem perturbAndAugment_invariantOrientation (hV : 𝒢.IsAdmissible) (hO : 𝒢.IsOpenInvariant O) (hσ : 𝒢.IsEquivariantPerturbation (𝒢.domain ∩ O) σ)
    (hκ : ContDiffOn ℝ ∞ (fun z : ℝ × X => κ z.1 z.2) (𝒢.domain ∩ O)) (R : ℝ → X →L[ℝ] (Y × L') × RealCoordinateSpace q)
    (hR : 𝒢.InvariantOrientation q R) : (𝒢.perturbAndAugment σ κ O).InvariantOrientation 0 (augmentedLinearMap R) where
  continuousOn := by
    have : augmentedLinearMap R = fun t => (prodRightCommProdZero Y L' q : ((Y × L') × RealCoordinateSpace q) →L[ℝ] (((Y × RealCoordinateSpace q) × L') × RealCoordinateSpace 0)) ∘L R t :=
      funext (augmentedLinearMap_eq_comp R)
    rw [this]
    exact continuousOn_const.clm_comp (hR.continuousOn.mono (image_mono inter_subset_left))
  isInvertible_and_isFiniteRankLimit_sub t x h := by
    refine ⟨?_, (perturbAndAugment_isFiniteIndex_index_sub 𝒢 σ κ O hV hO hσ hκ h).2.2 R (hR.isInvertible_and_isFiniteRankLimit_sub t x h.1).2⟩
    rw [augmentedLinearMap_eq_comp]
    exact ContinuousLinearMap.isInvertible_equiv.comp (hR.isInvertible_and_isFiniteRankLimit_sub t x h.1).1
  relativeSign_conjugate_eq_one t x g h := by
    have hg := hR.relativeSign_conjugate_eq_one t x g h.1
    rw [augmentedLinearMap_eq_comp]
    have hc : conjugate (𝒢.configurationAction g) ((((𝒢.perturbAndAugment σ κ O).equationAction g).prodCongr (𝒢.gaugeFixingAction g)).prodCongr (.refl ℝ (RealCoordinateSpace 0)))
        ((prodRightCommProdZero Y L' q : ((Y × L') × RealCoordinateSpace q) →L[ℝ] (((Y × RealCoordinateSpace q) × L') × RealCoordinateSpace 0)) ∘L R t) =
        (prodRightCommProdZero Y L' q : ((Y × L') × RealCoordinateSpace q) →L[ℝ] (((Y × RealCoordinateSpace q) × L') × RealCoordinateSpace 0)) ∘L
          conjugate (𝒢.configurationAction g) (((𝒢.equationAction g).prodCongr (𝒢.gaugeFixingAction g)).prodCongr (.refl ℝ (RealCoordinateSpace q))) (R t) := by
      ext v <;> rfl
    show relativeSign _ (conjugate (𝒢.configurationAction g) ((((𝒢.perturbAndAugment σ κ O).equationAction g).prodCongr (𝒢.gaugeFixingAction g)).prodCongr (.refl ℝ (RealCoordinateSpace 0))) _) = 1
    rw [hc]
    unfold relativeSign at hg ⊢
    rw [ContinuousLinearMap.IsInvertible.inverse_comp_of_left ContinuousLinearMap.isInvertible_equiv,
      ContinuousLinearMap.inverse_equiv]
    convert hg using 2
    ext v; simp

theorem augment_isAdmissible {Λ H : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [CompleteSpace Λ]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H] (T : EquivariantKernelBundle X Y G Λ H) (r : ℕ)
    (E : Λ →L[ℝ] RealCoordinateSpace q) (hT : T.IsSmoothEquivariantSurjectiveFiniteKernel 𝒢 r) (hsub : T.domain ⊆ O) (hE : ∀ g ξ, E (T.extensionAction g ξ) = E ξ) :
    (T.augment E).IsSmoothEquivariantSurjectiveFiniteKernel (𝒢.perturbAndAugment σ κ O) r where
  radius_pos := hT.radius_pos
  isOpen_domain := hT.isOpen_domain
  domain_subset z hz := ⟨hT.domain_subset hz, hsub hz⟩
  action_mem_domain := hT.action_mem_domain
  actions_eq_one_of_actsTrivially g hg := hT.actions_eq_one_of_actsTrivially g ⟨hg.1, ContinuousLinearEquiv.ext (funext fun y =>
    congrArg Prod.fst (DFunLike.congr_fun hg.2.1 (y, (0 : RealCoordinateSpace q)))), hg.2.2⟩
  contDiff_extensionAction_expMap := hT.contDiff_extensionAction_expMap
  contDiff_targetAction_expMap := hT.contDiff_targetAction_expMap
  contDiffOn_kernelOperator := hT.contDiffOn_kernelOperator
  contDiffOn_perturbation := by
    show ContDiffOn ℝ ∞ (fun z : ℝ × X => (T.perturbation z.1 z.2).prod E) T.domain
    have : (fun z : ℝ × X => (T.perturbation z.1 z.2).prod E) =
        fun z => (ContinuousLinearMap.inl ℝ Y (RealCoordinateSpace q)) ∘L T.perturbation z.1 z.2 + (ContinuousLinearMap.inr ℝ Y (RealCoordinateSpace q)) ∘L E := by
      funext z; ext v <;> simp
    rw [this]
    exact (contDiffOn_const.clm_comp hT.contDiffOn_perturbation).add contDiffOn_const
  contDiff_innerProduct := hT.contDiff_innerProduct
  innerProduct_comm := hT.innerProduct_comm
  innerProduct_self_pos := hT.innerProduct_self_pos
  innerProduct_map_action := hT.innerProduct_map_action
  kernelOperator_equivariant := hT.kernelOperator_equivariant
  perturbation_equivariant t x g ξ h := Prod.ext (hT.perturbation_equivariant t x g ξ h) (hE g ξ)
  surjective_kernelOperator_and_finrank_ker := hT.surjective_kernelOperator_and_finrank_ker
  isFiniteRankLimit_perturbation_and_fderiv t x ξ h := ⟨isFiniteRankLimit_prod (hT.isFiniteRankLimit_perturbation_and_fderiv t x ξ h).1 (isFiniteRankLimit_of_realCoordinateSpace E),
    isFiniteRankLimit_fderiv_prod_const (fun y => T.perturbation t y ξ) (E ξ) x (hT.isFiniteRankLimit_perturbation_and_fderiv t x ξ h).2.1, (hT.isFiniteRankLimit_perturbation_and_fderiv t x ξ h).2.2⟩
end
end PerturbAndAugmentIndex
end MonopoleEquations
