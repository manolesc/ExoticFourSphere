import MonopoleEquations.WeightedAnalysis.AlgebraicWellPosedness
open scoped Topology ContDiff
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace GaugeFixedOperatorRegularity
variable {SX SY SL SQ SA ST : Type} [AddCommGroup SX] [Module ℝ SX] [AddCommGroup SY] [Module ℝ SY]
  [AddCommGroup SL] [Module ℝ SL] [AddCommGroup SQ] [Module ℝ SQ] [AddCommGroup SA] [Module ℝ SA]
  [AddCommGroup ST] [Module ℝ ST] (𝒮 : ScaledGaugeSliceSystem SX SY SL SQ SA ST)

theorem equationDeriv_zero (t : ℝ) : 𝒮.equationDeriv t 0 = 𝒮.equationLinear t := by
  ext v
  simp [ScaledGaugeSliceSystem.equationDeriv]

theorem gaugeFixing_zero (t : ℝ) : 𝒮.gaugeFixing t 0 = 𝒮.gaugeFixingLinear t := by
  ext v
  simp [ScaledGaugeSliceSystem.gaugeFixing]

section
variable {S S' S'' : Type} [AddCommGroup S] [Module ℝ S] [AddCommGroup S'] [Module ℝ S']
  [AddCommGroup S''] [Module ℝ S''] {σ : InnerProductScale S} {σ' : InnerProductScale S'} {σ'' : InnerProductScale S''}

theorem isOrderOne_of_isOrderZero [Fact OperatorPathLaws] {P : S →ₗ[ℝ] S'} (h : σ.IsBoundedOfDegreeZero σ' P) : σ.IsOrderOne σ' P :=
  (((Fact.out : OperatorPathLaws) S σ S' σ').2.2.2.2.1 P).1 h |>.1

theorem isOrderZero_comp [Fact OperatorPathLaws] {P : S →ₗ[ℝ] S'} {R : S' →ₗ[ℝ] S''} (hP : σ.IsBoundedOfDegreeZero σ' P) (hR : σ'.IsBoundedOfDegreeZero σ'' R) :
    σ.IsBoundedOfDegreeZero σ'' (R ∘ₗ P) :=
  (((Fact.out : OperatorPathLaws) S σ S' σ').2.2.2.2.2.2 S'' σ'').2.1 P R |>.1 hP hR

theorem isOrderOne_comp_of_isOrderZero_left [Fact OperatorPathLaws] {P : S →ₗ[ℝ] S'} {R : S' →ₗ[ℝ] S''} (hP : σ.IsOrderOne σ' P) (hR : σ'.IsBoundedOfDegreeZero σ'' R) :
    σ.IsOrderOne σ'' (R ∘ₗ P) :=
  (((Fact.out : OperatorPathLaws) S σ S' σ').2.2.2.2.2.2 S'' σ'').2.1 P R |>.2.1 hP hR

theorem isOrderOne_comp_of_isOrderZero_right [Fact OperatorPathLaws] {P : S →ₗ[ℝ] S'} {R : S' →ₗ[ℝ] S''} (hP : σ.IsBoundedOfDegreeZero σ' P) (hR : σ'.IsOrderOne σ'' R) :
    σ.IsOrderOne σ'' (R ∘ₗ P) :=
  (((Fact.out : OperatorPathLaws) S σ S' σ').2.2.2.2.2.2 S'' σ'').2.1 P R |>.2.2 hP hR

theorem isOrderOne_add [Fact OperatorPathLaws] {P P' : S →ₗ[ℝ] S'} (hP : σ.IsOrderOne σ' P) (hP' : σ.IsOrderOne σ' P') :
    σ.IsOrderOne σ' (P + P') := by
  have h := ((((Fact.out : OperatorPathLaws) S σ S' σ').2.2.1 P P' 1).2 hP hP').1
  simpa using h

theorem isOrderZero_apply_of_isTameBilinear [Fact BoundedBilinearLaws] {Q : S →ₗ[ℝ] S' →ₗ[ℝ] S''} (h : σ.IsTameBilinear σ' σ'' Q) (u : S) : σ'.IsBoundedOfDegreeZero σ'' (Q u) :=
  (((Fact.out : BoundedBilinearLaws) S σ S' σ' S'' σ'').2 Q).2 h |>.2.1 u

theorem isOrderZero_flip_apply_of_isTameBilinear [Fact BoundedBilinearLaws] {Q : S →ₗ[ℝ] S' →ₗ[ℝ] S''} (h : σ.IsTameBilinear σ' σ'' Q) (v : S') : σ.IsBoundedOfDegreeZero σ'' (Q.flip v) :=
  (((Fact.out : BoundedBilinearLaws) S σ S' σ' S'' σ'').2 Q).2 h |>.2.2.1 v
end

variable {𝒮}

theorem isOrderOne_infinitesimalAction [Fact BoundedBilinearLaws] [Fact OperatorPathLaws] (v : 𝒮.IsAlgebraicallyWellPosed) (t : ℝ) (u : SX) : 𝒮.infinitesimalScale.IsOrderOne 𝒮.configScale (𝒮.infinitesimalAction t u) := by
  have hj : 𝒮.infinitesimalScale.IsBoundedOfDegreeZero 𝒮.algebraScale 𝒮.ofInfinitesimalGauge := v.isBoundedLinear_ofInfinitesimalGauge
  have hn : 𝒮.algebraScale.IsOrderOne 𝒮.formScale (𝒮.covariantDeriv t) := fun k => (v.isSmoothFirstOrderPath_covariantDeriv k).1 t
  have h1 : 𝒮.infinitesimalScale.IsOrderOne 𝒮.configScale (𝒮.configAction.flip u ∘ₗ 𝒮.ofInfinitesimalGauge) := isOrderOne_of_isOrderZero (isOrderZero_comp hj (isOrderZero_flip_apply_of_isTameBilinear v.configAction_isTameBilinear u))
  have h2 : 𝒮.infinitesimalScale.IsOrderOne 𝒮.configScale (𝒮.inhomogeneousTerm.flip 𝒮.one ∘ₗ 𝒮.covariantDeriv t ∘ₗ 𝒮.ofInfinitesimalGauge) :=
    isOrderOne_comp_of_isOrderZero_left (isOrderOne_comp_of_isOrderZero_right hj hn) (isOrderZero_flip_apply_of_isTameBilinear v.inhomogeneousTerm_isTameBilinear 𝒮.one)
  exact isOrderOne_add h1 h2

def gaugeFixedActionDifference (𝒮 : ScaledGaugeSliceSystem SX SY SL SQ SA ST) (t : ℝ) (u : SX) : SL →ₗ[ℝ] SQ :=
  𝒮.gaugeFixingLinear t ∘ₗ (𝒮.configAction.flip u ∘ₗ 𝒮.ofInfinitesimalGauge) + 𝒮.gaugeFixingQuadratic t u ∘ₗ 𝒮.infinitesimalAction t u

theorem isOrderOne_gaugeFixedActionDifference [Fact BoundedBilinearLaws] [Fact OperatorPathLaws] (v : 𝒮.IsAlgebraicallyWellPosed) (t : ℝ) (u : SX) : 𝒮.infinitesimalScale.IsOrderOne 𝒮.sliceScale (gaugeFixedActionDifference 𝒮 t u) := by
  have hj : 𝒮.infinitesimalScale.IsBoundedOfDegreeZero 𝒮.algebraScale 𝒮.ofInfinitesimalGauge := v.isBoundedLinear_ofInfinitesimalGauge
  have hD : 𝒮.configScale.IsOrderOne 𝒮.sliceScale (𝒮.gaugeFixingLinear t) := fun k => (v.isSmoothFirstOrderPath_gaugeFixingLinear k).1 t
  exact isOrderOne_add (isOrderOne_comp_of_isOrderZero_right (isOrderZero_comp hj (isOrderZero_flip_apply_of_isTameBilinear v.configAction_isTameBilinear u)) hD) (isOrderOne_comp_of_isOrderZero_left (isOrderOne_infinitesimalAction v t u) (isOrderZero_apply_of_isTameBilinear (v.gaugeFixingQuadratic_isTameBilinear t) u))

theorem gaugeFixing_comp_infinitesimalAction_eq_zero_add (t : ℝ) (u : SX) : 𝒮.gaugeFixing t u ∘ₗ 𝒮.infinitesimalAction t u = 𝒮.gaugeFixing t 0 ∘ₗ 𝒮.infinitesimalAction t 0 + gaugeFixedActionDifference 𝒮 t u := by
  ext ξ
  simp only [gaugeFixedActionDifference, ScaledGaugeSliceSystem.gaugeFixing, ScaledGaugeSliceSystem.infinitesimalAction, LinearMap.comp_apply, LinearMap.add_apply, map_add, map_zero,
    LinearMap.flip_apply, LinearMap.zero_apply, add_zero, zero_add]
  abel

theorem hasEllipticRegularity_gaugeFixing_comp_infinitesimalAction [Fact HypoellipticLowerOrderPerturbation] [Fact BoundedBilinearLaws] [Fact OperatorPathLaws] (G : 𝒮.IsAdmissible) (t : ℝ) (u : SX) :
    InnerProductScale.HasEllipticRegularity 𝒮.infinitesimalScale 𝒮.sliceScale 2 (𝒮.gaugeFixing t u ∘ₗ 𝒮.infinitesimalAction t u) ∧ InnerProductScale.algebraicIndex (𝒮.gaugeFixing t u ∘ₗ 𝒮.infinitesimalAction t u) = 0 ∧
      LinearMap.ker (𝒮.gaugeFixing t u ∘ₗ 𝒮.infinitesimalAction t u) = LinearMap.ker (𝒮.infinitesimalAction t u) := by
  have h := (Fact.out : HypoellipticLowerOrderPerturbation) SL 𝒮.infinitesimalScale SQ 𝒮.sliceScale 1 (𝒮.gaugeFixing t 0 ∘ₗ 𝒮.infinitesimalAction t 0) (gaugeFixedActionDifference 𝒮 t u) G.valid.infinitesimalScale_isAdmissible G.valid.sliceScale_isAdmissible
    (G.gaugeFixing_comp_infinitesimalAction_zero_index_zero t).1 (isOrderOne_gaugeFixedActionDifference G.valid t u)
  rw [← gaugeFixing_comp_infinitesimalAction_eq_zero_add] at h
  refine ⟨h.1, h.2.1.trans (G.gaugeFixing_comp_infinitesimalAction_zero_index_zero t).2, ?_⟩
  ext ξ
  simp only [LinearMap.mem_ker, LinearMap.comp_apply]
  exact ⟨G.infinitesimalAction_eq_zero_of_gaugeFixing_eq_zero t u ξ, fun h0 => by rw [h0, map_zero]⟩

theorem isFiniteIndex_prod_and_exists_inclusion_eq [Fact EllipticRangeKernelDecomposition] [Fact RegularitySplitTarget] (G : 𝒮.IsAdmissible) (t : ℝ) (k : ℕ) :
    IsFiniteIndex ((𝒮.configScale.continuousExtension 𝒮.equationScale (k + 1) k (𝒮.equationLinear t)).prod (𝒮.configScale.continuousExtension 𝒮.sliceScale (k + 1) k (𝒮.gaugeFixingLinear t))) ∧
    ∀ (x : 𝒮.configScale.CompletedLevel (k + 1)) (y : 𝒮.equationScale.CompletedLevel (k + 1)) (z : 𝒮.sliceScale.CompletedLevel (k + 1)),
      𝒮.configScale.continuousExtension 𝒮.equationScale (k + 1) k (𝒮.equationLinear t) x = 𝒮.equationScale.inclusion (k + 1) k y →
      𝒮.configScale.continuousExtension 𝒮.sliceScale (k + 1) k (𝒮.gaugeFixingLinear t) x = 𝒮.sliceScale.inclusion (k + 1) k z →
      ∃ w : 𝒮.configScale.CompletedLevel (k + 2), 𝒮.configScale.inclusion (k + 2) (k + 1) w = x := by
  obtain ⟨SW, i1, i2, σW, pY, pM, iY, iM, T, Ts, gW, hS, hE, hP, hD⟩ := G.isEllipticAt t 0
  rw [equationDeriv_zero] at hP
  rw [gaugeFixing_zero] at hD
  have hH := ((Fact.out : EllipticRangeKernelDecomposition) SX 𝒮.configScale SW σW T Ts G.valid.configScale_isAdmissible gW hE).1
  have h := (Fact.out : RegularitySplitTarget) SX 𝒮.configScale SW σW SY 𝒮.equationScale SQ 𝒮.sliceScale T pY pM iY iM G.valid.configScale_isAdmissible gW G.valid.equationScale_isAdmissible G.valid.sliceScale_isAdmissible hS hH k
  rw [hP, hD] at h
  exact ⟨h.1.1, h.2.1⟩
end GaugeFixedOperatorRegularity
open GaugeFixedOperatorRegularity

theorem isWellPosedOfHypotheses_true [Fact EllipticRangeKernelDecomposition] [Fact HypoellipticLowerOrderPerturbation] [Fact RegularitySplitTarget] [Fact BoundedBilinearLaws] [Fact OperatorPathLaws] : IsWellPosedOfHypotheses := by
  intro SX SY SL SQ SA ST _ _ _ _ _ _ _ _ _ _ _ _ 𝒮 G
  have v := G.valid
  exact
  { isAdmissible_config := v.configScale_isAdmissible, isAdmissible_equation := v.equationScale_isAdmissible, isAdmissible_infinitesimalGauge := v.infinitesimalScale_isAdmissible, isAdmissible_gaugeFixing := v.sliceScale_isAdmissible, isAdmissible_algebra := v.algebraScale_isAdmissible, isAdmissible_oneForm := v.formScale_isAdmissible, isTameBilinear_mul := v.mul_isTameBilinear, isTameBilinear_configAction := v.configAction_isTameBilinear,
    isTameBilinear_equationAction := v.equationAction_isTameBilinear, isTameBilinear_infinitesimalGaugeAction := v.infinitesimalGaugeAction_isTameBilinear, isTameBilinear_gaugeFixingAction := v.gaugeFixingAction_isTameBilinear, isTameBilinear_inhomogeneousTerm := v.inhomogeneousTerm_isTameBilinear, isTameBilinear_configRightMul := v.configRightMul_isTameBilinear, isTameBilinear_configLeftMul := v.configLeftMul_isTameBilinear, isTameBilinear_quadraticTerm := v.equationQuadratic_isTameBilinear, contDiff_bilinearExtension_quadraticTerm := v.contDiff_bilinearExtension_equationQuadratic,
    isTameBilinear_gaugeFixingQuadraticTerm := v.gaugeFixingQuadratic_isTameBilinear, contDiff_bilinearExtension_gaugeFixingQuadraticTerm := v.contDiff_gaugeFixingQuadratic, isBoundedLinear_star := v.isBoundedLinear_star, isBoundedLinear_generatorEmbedding := v.isBoundedLinear_ofInfinitesimalGauge, isBoundedLinear_generatorProjection := v.isBoundedLinear_toInfinitesimalGauge, isSmoothFirstOrderPath_covariantDeriv := v.isSmoothFirstOrderPath_covariantDeriv, isSmoothFirstOrderPath_linearTerm := v.isSmoothFirstOrderPath_equationLinear,
    isSmoothFirstOrderPath_gaugeFixing := v.isSmoothFirstOrderPath_gaugeFixingLinear, contDiff_constantTerm := v.contDiff_equationConst, generatorProjection_generatorEmbedding_apply := v.toInfinitesimalGauge_ofInfinitesimalGauge, mul_assoc := v.mul_assoc, one_mul_and_mul_one := v.one_mul_and_mul_one, representation_one := v.action_one,
    representation_mul := v.action_mul, gaugeFixingRepresentation_one := v.gaugeFixingAction_one, gaugeFixingRepresentation_mul := v.gaugeFixingAction_mul, covariantDeriv_one := v.covariantDeriv_one, one_mem := v.one_mem_gaugeGroup,
    mul_mem := v.mul_mem_gaugeGroup, star_mem_and_mul_star_eq_one := v.star_mem_gaugeGroup_and_mul_star, act_mul := v.gaugeAct_mul, equation_act := v.equation_gaugeAct, gaugeFixing_act := v.gaugeFixing_gaugeAct,
    infinitesimalAction_act := v.infinitesimalAction_gaugeAct, covariantDeriv_eq_sub := v.covariantDeriv_eq_sub, exists_levelNorm_succ_le_covariantDeriv := v.levelNorm_succ_le_covariantDeriv, regularity_covariantDeriv := v.covariantDeriv_elliptic_regularity, exists_uniform_bound_act := v.exists_bound_gaugeAct,
    mem_of_mem_closure := v.mem_gaugeGroup_of_mem_closure, exp_mem := v.expCompletedLevel_mem, exists_log_mem := v.mem_range_of_expCompletedLevel_mem,
    isFiniteIndex_linearization := fun t k => (isFiniteIndex_prod_and_exists_inclusion_eq G t k).1
    regularity_linearization := fun t k => (isFiniteIndex_prod_and_exists_inclusion_eq G t k).2
    hasEllipticRegularity_gaugeFixing_comp_infinitesimalAction := fun t u => hasEllipticRegularity_gaugeFixing_comp_infinitesimalAction G t u }

instance instFactIsWellPosedOfHypotheses
    [Fact EllipticRangeKernelDecomposition] [Fact HypoellipticLowerOrderPerturbation] [Fact RegularitySplitTarget] [Fact BoundedBilinearLaws] [Fact OperatorPathLaws] : Fact IsWellPosedOfHypotheses :=
  ⟨isWellPosedOfHypotheses_true⟩
end MonopoleEquations
