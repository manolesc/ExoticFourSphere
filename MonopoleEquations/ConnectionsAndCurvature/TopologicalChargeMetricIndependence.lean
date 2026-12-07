import MonopoleEquations.ConnectionsAndCurvature.AssociatedBundleStructure
import MonopoleEquations.ConnectionsAndCurvature.FrameStructureCoefficients
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory
noncomputable section
namespace MonopoleEquations
namespace TopologicalChargeFrameChange

theorem cotangentTensorMap_apply_eq_sum {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] (O : RealFourSpace →L[ℝ] RealFourSpace) (κ : W →L[ℝ] W')
    (w : CotangentTensor W) (i : Fin 4) :
    pullbackTensorMap O κ w i = ∑ j, O (EuclideanSpace.single i 1) j • κ (w j) := by
  simp [pullbackTensorMap, piLpCLM]

theorem continuousLinearMap_apply_eq_sum_single (L : RealFourSpace →L[ℝ] RealFourSpace) (v : RealFourSpace) (k : Fin 4) :
    L v k = ∑ j, v j * L (EuclideanSpace.single j 1) k := by
  have := Frame.apply_eq_sum_basisVector (fun _ => L) 0 v
  simp only [Frame.basisVector] at this
  rw [this]
  simp

theorem cotangentTensorMap_id_comp {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (O H : RealFourSpace →L[ℝ] RealFourSpace) (w : CotangentTensor W) :
    pullbackTensorMap O (ContinuousLinearMap.id ℝ W) (pullbackTensorMap H (ContinuousLinearMap.id ℝ W) w) =
      pullbackTensorMap (H ∘L O) (ContinuousLinearMap.id ℝ W) w := by
  ext i
  simp only [cotangentTensorMap_apply_eq_sum, ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply]
  simp_rw [continuousLinearMap_apply_eq_sum_single H (O _), Finset.smul_sum, Finset.sum_smul, mul_smul]
  exact Finset.sum_comm

theorem coframe_comp_comp_eq_comp_of_isLocalIsometry {e e' eb eb' : Frame} {U Ub : Set RealFourSpace} {ψ : RealFourSpace → RealFourSpace} {O : RealFourSpace → (RealFourSpace →L[ℝ] RealFourSpace)}
    (h1 : e.IsLocalIsometry U eb Ub ψ O) (h2 : e'.IsLocalIsometry U eb' Ub ψ O) {x : RealFourSpace} (hx : x ∈ U) :
    (eb.coframe (ψ x) ∘L eb' (ψ x)) ∘L O x = O x ∘L (e.coframe x ∘L e' x) := by
  ext1 v
  have e1 := congrArg (fun L => L (e.coframe x (e' x v))) (h1.fderiv_comp_frame_eq x hx)
  have e2 := congrArg (fun L => L v) (h2.fderiv_comp_frame_eq x hx)
  simp only [ContinuousLinearMap.comp_apply] at e1 e2 ⊢
  rw [h1.source_smoothOn.frame_apply_coframe hx] at e1
  rw [← e2, e1, h1.target_smoothOn.coframe_apply_frame (h1.mapsTo hx)]

theorem directionalDeriv_eq_sum_coframe_comp {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {e e' : Frame} {U : Set RealFourSpace}
    (he : e.IsSmoothOn U) {x : RealFourSpace} (hx : x ∈ U) (g : RealFourSpace → A) (i : Fin 4) :
    e'.directionalDeriv i g x = ∑ j, (e.coframe x ∘L e' x) (EuclideanSpace.single i 1) j • e.directionalDeriv j g x := by
  unfold Frame.directionalDeriv
  conv_lhs => rw [Frame.basisVector, ← he.frame_apply_coframe hx (e' x _), Frame.apply_eq_sum_basisVector e x]
  simp [map_sum, map_smul, Frame.basisVector]

variable {r s : ℕ}

theorem changeFrame_eq_transitionPotential_of_isTransition {e e' eb eb' : Frame} {U Ub : Set RealFourSpace} {ψ : RealFourSpace → RealFourSpace} {k : RealFourSpace → SpinGaugeMonoid r s}
    (h1 : IsTransition e U eb Ub ψ k) (h2 : IsTransition e' U eb' Ub ψ k) {Aa Ab : GaugePotential r s} {x : RealFourSpace}
    (hx : x ∈ U) (hc : Aa x = transitionPotential e ψ k Ab x) :
    changeFrame e e' Aa x = transitionPotential e' ψ k (changeFrame eb eb' Ab) x := by
  have hc2 := coframe_comp_comp_eq_comp_of_isLocalIsometry h1.isLocalIsometry h2.isLocalIsometry hx
  unfold changeFrame
  rw [hc]
  unfold transitionPotential gaugeTransform pullbackPotential
  have key : pullbackTensorMap (SpinGaugeMonoid.frameChange k x) (ContinuousLinearMap.id ℝ (InfinitesimalGaugeAlgebra r s))
      (pullbackTensorMap (eb.coframe (ψ x) ∘L eb' (ψ x)) (ContinuousLinearMap.id ℝ (InfinitesimalGaugeAlgebra r s)) (Ab (ψ x))) =
      pullbackTensorMap (e.coframe x ∘L e' x) (ContinuousLinearMap.id ℝ (InfinitesimalGaugeAlgebra r s))
        (pullbackTensorMap (SpinGaugeMonoid.frameChange k x) (ContinuousLinearMap.id ℝ (InfinitesimalGaugeAlgebra r s)) (Ab (ψ x))) := by
    rw [cotangentTensorMap_id_comp, cotangentTensorMap_id_comp, hc2]
  rw [key]
  generalize pullbackTensorMap (SpinGaugeMonoid.frameChange k x) (ContinuousLinearMap.id ℝ (InfinitesimalGaugeAlgebra r s)) (Ab (ψ x)) = w
  refine PiLp.ext fun i => ?_
  simp only [cotangentTensorMap_apply_eq_sum, ContinuousLinearMap.id_apply]
  rw [directionalDeriv_eq_sum_coframe_comp h1.isLocalIsometry.source_smoothOn hx]
  simp only [smul_sub, Finset.sum_sub_distrib, map_sum,
    map_smul, Finset.sum_mul, smul_mul_assoc]

theorem det_ne_zero_of_isInvertible {L : RealFourSpace →L[ℝ] RealFourSpace} (h : L.IsInvertible) : L.det ≠ 0 :=
  Frame.IsSmoothOn.det_ne_zero (e := fun _ => L) (U := Set.univ) (x := 0)
    ⟨isOpen_univ, contDiffOn_const, fun _ _ => h⟩ trivial

theorem continuous_det_comp {F : ℝ → (RealFourSpace →L[ℝ] RealFourSpace)} (hF : Continuous F) :
    Continuous fun t => (F t).det := by
  have : (fun t => (F t).det) = fun t =>
      ∑ σ : Equiv.Perm (Fin 4), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        ∏ i, F t (EuclideanSpace.single i 1) (σ i) := by
    funext t
    exact FrameVectorFieldBracket.det_eq_sum_perm (fun _ => F t) 0
  rw [this]
  refine continuous_finsetSum _ fun σ _ => continuous_const.mul
    (continuous_finsetProd _ fun i _ => ?_)
  exact (PiLp.continuous_apply 2 _ _).comp (hF.clm_apply continuous_const)

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [T2Space X] [CompactSpace X]
    [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X]
    {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜}

theorem isConnection_changeFrame [Fact FieldStrengthChangeOfFrame] (M M' : CompatibleMetric B) (A : Fin 𝒜.numCharts → GaugePotential r s) (hA : M.IsConnection A) :
    M'.IsConnection fun a => changeFrame (M.frame a) (M'.frame a) (A a) :=
  ⟨fun a => ((Fact.out (p := FieldStrengthChangeOfFrame)) (M.frame_isSmoothOn a) (M'.frame_isSmoothOn a) (hA.smooth a)).1,
    fun a b x hx => changeFrame_eq_transitionPotential_of_isTransition (M.isTransition a b) (M'.isTransition a b) hx (hA.eq_transitionPotential a b x hx)⟩

theorem topologicalCharge_changeFrame [Fact AtlasPropertiesHold] [Fact IntegralPropertiesHold] [Fact HasSmoothOperations] [Fact FieldStrengthChangeOfFrame] (hP : P.IsQuaternionicUnitary)
    (M M' : CompatibleMetric B) (A : Fin 𝒜.numCharts → GaugePotential r s) (hA : M.IsConnection A)
    (hdet : ∀ a, ∀ x ∈ 𝒜.chartTarget a, 0 < ((M.frame a).coframe x ∘L M'.frame a x).det) (f : GaugeFactor r s) :
    M'.topologicalCharge f (fun a => changeFrame (M.frame a) (M'.frame a) (A a)) = M.topologicalCharge f A := by
  unfold CompatibleMetric.topologicalCharge
  congr 1
  obtain ⟨χ, hχ⟩ := ((Fact.out (p := AtlasPropertiesHold)) 𝒜).exists_isPartitionOfUnity
  rw [((Fact.out (p := IntegralPropertiesHold)) M'.frameGeometry).integral_eq_sum_partitionOfUnity hχ
      (((Fact.out (p := HasSmoothOperations)) M' (fun _ => 0) hP).isContinuous_topologicalChargeDensity (isConnection_changeFrame M M' A hA) f),
    ((Fact.out (p := IntegralPropertiesHold)) M.frameGeometry).integral_eq_sum_partitionOfUnity hχ (((Fact.out (p := HasSmoothOperations)) M (fun _ => 0) hP).isContinuous_topologicalChargeDensity hA f)]
  refine Finset.sum_congr rfl fun a _ => ?_
  refine setIntegral_congr_fun (M.frame_isSmoothOn a).isOpen.measurableSet fun x hx => ?_
  have := (((Fact.out (p := FieldStrengthChangeOfFrame)) (M.frame_isSmoothOn a) (M'.frame_isSmoothOn a) (hA.smooth a)).2 x hx).2.2
    (hdet a x hx) f
  simp only [CompatibleMetric.frameGeometry, mul_assoc] at this ⊢
  rw [this]

theorem det_coframe_comp_pos_of_isSmoothFamily (M : ℝ → CompatibleMetric B) (hM : CompatibleMetric.IsSmoothFamily M) (τ τ' : ℝ) (a : Fin 𝒜.numCharts) (x : RealFourSpace)
    (hx : x ∈ 𝒜.chartTarget a) : 0 < (((M τ).frame a).coframe x ∘L (M τ').frame a x).det := by
  set F : ℝ → ℝ := fun t => (((M τ).frame a).coframe x ∘L (M t).frame a x).det with hFdef
  have he : Continuous fun t => (M t).frame a x :=
    (hM a).continuousOn.comp_continuous (continuous_id.prodMk continuous_const)
      fun t => Set.mk_mem_prod trivial hx
  have hc : Continuous F := continuous_det_comp (continuous_const.clm_comp he)
  have hne : ∀ t, F t ≠ 0 := fun t => det_ne_zero_of_isInvertible
    ((((M τ).frame_isSmoothOn a).isInvertible x hx).inverse.comp (((M t).frame_isSmoothOn a).isInvertible x hx))
  have h1 : F τ = 1 := by
    have : ((M τ).frame a).coframe x ∘L (M τ).frame a x = ContinuousLinearMap.id ℝ RealFourSpace := by
      ext1 v
      exact ((M τ).frame_isSmoothOn a).coframe_apply_frame hx v
    simp only [hFdef, this]
    exact LinearMap.det_id
  by_contra hneg
  push Not at hneg
  have hmem : (0 : ℝ) ∈ Set.uIcc (F τ) (F τ') := by
    rw [h1]; exact Set.mem_uIcc.mpr (Or.inr ⟨hneg, zero_le_one⟩)
  obtain ⟨c, -, hc0⟩ := intermediate_value_uIcc hc.continuousOn hmem
  exact hne c hc0

end
end TopologicalChargeFrameChange

open TopologicalChargeFrameChange in
theorem topologicalChargeIndepMetric_of_indepConnection [Fact AtlasPropertiesHold] [Fact IntegralPropertiesHold] [Fact HasSmoothOperations] [Fact FieldStrengthChangeOfFrame] [Fact TopologicalChargeIndepConnection] :
    TopologicalChargeIndepMetric := by
  intro X _ _ _ _ _ _ _ r s V _ _ _ P 𝒜 B hP
  refine ⟨fun M M' A hA => ⟨isConnection_changeFrame M M' A hA, fun hdet A' hA' f => ?_⟩, det_coframe_comp_pos_of_isSmoothFamily⟩
  rw [(Fact.out (p := TopologicalChargeIndepConnection)) M' hP hA' (isConnection_changeFrame M M' A hA) f]
  exact topologicalCharge_changeFrame hP M M' A hA hdet f

instance instFactTopologicalChargeIndepMetric
    [Fact AtlasPropertiesHold] [Fact IntegralPropertiesHold] [Fact HasSmoothOperations] [Fact FieldStrengthChangeOfFrame] [Fact TopologicalChargeIndepConnection] :
    Fact TopologicalChargeIndepMetric := ⟨topologicalChargeIndepMetric_of_indepConnection⟩

end MonopoleEquations
