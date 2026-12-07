import MonopoleEquations.BubbleTreeModels.BubbleTreeIsomorphism
import MonopoleEquations.ConnectionsAndCurvature.TransitionCovarianceAndDeformation
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion NNReal ENNReal
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace GaugeSimilarityInvariance
variable {r s : ℕ}

theorem leftRightMulCLM_apply_leftRightMulCLM [Fact LeftRightMulIsDoubleCover] (p q p' q' : ℍ) (x : RealFourSpace) :
    leftRightMulCLM p q (leftRightMulCLM p' q' x) = leftRightMulCLM (p * p') (q * q') x := by
  rw [(Fact.out : LeftRightMulIsDoubleCover).1]; rfl
theorem leftRightMulCLM_one_one [Fact LeftRightMulIsDoubleCover] : leftRightMulCLM 1 1 = ContinuousLinearMap.id ℝ RealFourSpace := (Fact.out : LeftRightMulIsDoubleCover).2.1
theorem norm_leftRightMulCLM_apply [Fact LeftRightMulIsDoubleCover] {p q : ℍ} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (x : RealFourSpace) : ‖leftRightMulCLM p q x‖ = ‖x‖ :=
  ((Fact.out : LeftRightMulIsDoubleCover).2.2.1 p q hp hq).1 x
theorem det_leftRightMulCLM [Fact LeftRightMulIsDoubleCover] {p q : ℍ} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) : (leftRightMulCLM p q).det = 1 :=
  ((Fact.out : LeftRightMulIsDoubleCover).2.2.1 p q hp hq).2.1
theorem star_mul_self_of_norm_eq_one {p : ℍ} (hp : ‖p‖ = 1) : star p * p = 1 := by
  rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, hp]; simp
theorem mul_star_self_of_norm_eq_one {p : ℍ} (hp : ‖p‖ = 1) : p * star p = 1 := by
  rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, hp]; simp

def smulLeftRightMulEquiv [Fact LeftRightMulIsDoubleCover] {c : ℝ} (hc : c ≠ 0) {p q : ℍ} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) : RealFourSpace ≃L[ℝ] RealFourSpace :=
  ContinuousLinearEquiv.equivOfInverse (c • leftRightMulCLM p q) (c⁻¹ • leftRightMulCLM (star p) (star q))
    (fun x => by simp [leftRightMulCLM_apply_leftRightMulCLM, star_mul_self_of_norm_eq_one hp, star_mul_self_of_norm_eq_one hq, leftRightMulCLM_one_one, smul_smul, hc])
    (fun x => by simp [leftRightMulCLM_apply_leftRightMulCLM, mul_star_self_of_norm_eq_one hp, mul_star_self_of_norm_eq_one hq, leftRightMulCLM_one_one, smul_smul, hc])

def IsSimilarityParameter (w : RealFourSpace × ℝ × ℍ) : Prop := 0 < w.2.1 ∧ ‖w.2.2‖ = 1

def similarityHomeomorph [Fact LeftRightMulIsDoubleCover] {w : RealFourSpace × ℝ × ℍ} (hw : IsSimilarityParameter w) : RealFourSpace ≃ₜ RealFourSpace :=
  (smulLeftRightMulEquiv hw.1.ne' hw.2 (norm_one : ‖(1 : ℍ)‖ = 1)).toHomeomorph.trans (Homeomorph.addLeft w.1)
theorem similarityHomeomorph_apply [Fact LeftRightMulIsDoubleCover] {w : RealFourSpace × ℝ × ℍ} (hw : IsSimilarityParameter w) (y : RealFourSpace) : similarityHomeomorph hw y = similarityMap w y := rfl

theorem measurePreserving_similarityMap [Fact LeftRightMulIsDoubleCover] {w : RealFourSpace × ℝ × ℍ} (hw : IsSimilarityParameter w) :
    MeasurePreserving (similarityMap w) volume (((w.2.1 ^ 4)⁻¹).toNNReal • (volume : Measure RealFourSpace)) := by
  refine ⟨(similarityHomeomorph hw).continuous.measurable, ?_⟩
  have hd : LinearMap.det ((w.2.1 • leftRightMulCLM w.2.2 1 : RealFourSpace →L[ℝ] RealFourSpace) : RealFourSpace →ₗ[ℝ] RealFourSpace) = w.2.1 ^ 4 := by
    have := det_leftRightMulCLM hw.2 (norm_one : ‖(1 : ℍ)‖ = 1)
    rw [ContinuousLinearMap.toLinearMap_smul, LinearMap.det_smul]
    simp only [ContinuousLinearMap.det] at this
    rw [this]; simp
  have h4 : 0 < w.2.1 ^ 4 := pow_pos hw.1 4
  have h1 := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure RealFourSpace)
    (f := ((w.2.1 • leftRightMulCLM w.2.2 1 : RealFourSpace →L[ℝ] RealFourSpace) : RealFourSpace →ₗ[ℝ] RealFourSpace)) (by rw [hd]; exact h4.ne')
  have h2 : similarityMap w = (fun y => w.1 + y) ∘
    ((w.2.1 • leftRightMulCLM w.2.2 1 : RealFourSpace →L[ℝ] RealFourSpace) : RealFourSpace →ₗ[ℝ] RealFourSpace) := rfl
  have h3 : Measurable ((w.2.1 • leftRightMulCLM w.2.2 1 : RealFourSpace →L[ℝ] RealFourSpace) : RealFourSpace →ₗ[ℝ] RealFourSpace) :=
    (w.2.1 • leftRightMulCLM w.2.2 1).continuous.measurable
  rw [h2, ← Measure.map_map (measurable_const_add _) h3, h1,
    Measure.map_smul, map_add_left_eq_self, hd, abs_of_pos (inv_pos.2 h4)]
  rfl

theorem integral_pow_four_mul_comp_similarityMap [Fact LeftRightMulIsDoubleCover] {w : RealFourSpace × ℝ × ℍ} (hw : IsSimilarityParameter w) (f : RealFourSpace → ℝ) :
    ∫ y, w.2.1 ^ 4 * f (similarityMap w y) = ∫ y, f y := by
  have h := (measurePreserving_similarityMap hw).integral_comp (similarityHomeomorph hw).measurableEmbedding f
  have h4 : 0 < w.2.1 ^ 4 := pow_pos hw.1 4
  rw [integral_const_mul, h, integral_smul_nnreal_measure, NNReal.smul_def,
    Real.coe_toNNReal _ (inv_pos.2 h4).le, smul_eq_mul, mul_inv_cancel_left₀ h4.ne']

theorem measurePreserving_const_mul_restrict_Ioi {c : ℝ} (hc : 0 < c) : MeasurePreserving (fun x : ℝ => c * x)
    (volume.restrict (Ioi 0)) ((c⁻¹).toNNReal • (volume.restrict (Ioi (0 : ℝ)))) := by
  refine ⟨measurable_const_mul c, ?_⟩
  have h : Ioi (0 : ℝ) = (fun x : ℝ => c * x) ⁻¹' Ioi 0 := by
    ext x; simp [hc]
  conv_lhs => rw [h]
  rw [← Measure.restrict_map (measurable_const_mul c) measurableSet_Ioi, Real.map_volume_mul_left hc.ne',
    Measure.restrict_smul, abs_of_pos (inv_pos.2 hc)]
  rfl

theorem measure_pi_smul {ι α : Type} [Fintype ι] [MeasurableSpace α] (μ : Measure α) [SigmaFinite μ]
    (c : ι → ℝ≥0) : Measure.pi (fun i => c i • μ) = (∏ i, c i) • Measure.pi fun _ : ι => μ := by
  refine Measure.pi_eq fun t _ => ?_
  simp only [Measure.smul_apply, Measure.pi_pi, ENNReal.smul_def, smul_eq_mul, Finset.prod_mul_distrib,
    ENNReal.ofNNReal_finsetProd]

theorem prod_smul_left {α β : Type} [MeasurableSpace α] [MeasurableSpace β] (μ : Measure α) (ν : Measure β)
    [SFinite μ] [SFinite ν] (c : ℝ≥0) : (c • μ).prod ν = c • μ.prod ν :=
  Measure.prod_smul_left (c : ℝ≥0∞)
theorem prod_smul_right {α β : Type} [MeasurableSpace α] [MeasurableSpace β] (μ : Measure α) (ν : Measure β)
    [SFinite μ] [SFinite ν] (c : ℝ≥0) : μ.prod (c • ν) = c • μ.prod ν :=
  Measure.prod_smul_right (c : ℝ≥0∞)

abbrev bubbleParameterMeasure (H : InvariantProbabilityMeasures r s) : Measure (BubbleParameters r s) :=
  volume.prod ((volume.restrict (Ioi 0)).prod (H.unitQuaternionMeasure.prod H.gaugeGroupMeasure))

def similarityGaugeMeasurableEquiv [Fact LeftRightMulIsDoubleCover] {w : RealFourSpace × ℝ × ℍ} (hw : IsSimilarityParameter w) (k : GaugeGroup 1 0) {γ : RealFourSpace → GaugeGroup r s} (hγ : Measurable γ) :
    BubbleParameters r s ≃ᵐ BubbleParameters r s where
  toFun ξ := (similarityMap w ξ.1, w.2.1 * ξ.2.1, k * ξ.2.2.1, γ ξ.1 * ξ.2.2.2)
  invFun ξ := ((similarityHomeomorph hw).symm ξ.1, w.2.1⁻¹ * ξ.2.1, k⁻¹ * ξ.2.2.1, (γ ((similarityHomeomorph hw).symm ξ.1))⁻¹ * ξ.2.2.2)
  left_inv ξ := by simp [← similarityHomeomorph_apply hw, hw.1.ne']
  right_inv ξ := by simp [← similarityHomeomorph_apply hw, hw.1.ne']
  measurable_toFun := by
    have h1 : Measurable (similarityMap w) := (similarityHomeomorph hw).continuous.measurable
    simp only [Equiv.coe_fn_mk]
    fun_prop
  measurable_invFun := by
    have h1 : Measurable (similarityHomeomorph hw).symm := (similarityHomeomorph hw).symm.continuous.measurable
    simp only [Equiv.coe_fn_symm_mk]
    fun_prop

theorem measurePreserving_similarityGaugeMeasurableEquiv [Fact LeftRightMulIsDoubleCover] (H : InvariantProbabilityMeasures r s) {w : RealFourSpace × ℝ × ℍ} (hw : IsSimilarityParameter w) (k : GaugeGroup 1 0)
    {γ : RealFourSpace → GaugeGroup r s} (hγ : Measurable γ) :
    MeasurePreserving (similarityGaugeMeasurableEquiv hw k hγ) (bubbleParameterMeasure H) (((w.2.1 ^ 5)⁻¹).toNNReal • bubbleParameterMeasure H) := by
  have := H.gaugeGroupMeasure_isInvariant_isProbability.1; have := H.gaugeGroupMeasure_isInvariant_isProbability.2; have := H.unitQuaternionMeasure_isInvariant_isProbability.1; have := H.unitQuaternionMeasure_isInvariant_isProbability.2
  have h := (measurePreserving_similarityMap hw).skew_product (μc := (volume.restrict (Ioi 0)).prod (H.unitQuaternionMeasure.prod H.gaugeGroupMeasure))
    (μd := ((w.2.1⁻¹).toNNReal • (volume.restrict (Ioi (0 : ℝ)))).prod (H.unitQuaternionMeasure.prod H.gaugeGroupMeasure))
    (g := fun y (q : ℝ × GaugeGroup 1 0 × GaugeGroup r s) => (w.2.1 * q.1, k * q.2.1, γ y * q.2.2))
    (by unfold Function.uncurry; fun_prop)
    (Eventually.of_forall fun y => ((measurePreserving_const_mul_restrict_Ioi hw.1).prod ((measurePreserving_mul_left H.unitQuaternionMeasure k).prod
      (measurePreserving_mul_left H.gaugeGroupMeasure (γ y)))).map_eq)
  have e : ((w.2.1 ^ 5)⁻¹).toNNReal = ((w.2.1 ^ 4)⁻¹).toNNReal * (w.2.1⁻¹).toNNReal := by
    rw [← Real.toNNReal_mul (inv_pos.2 (pow_pos hw.1 4)).le, ← mul_inv, ← pow_succ]
  rw [e, mul_smul]
  rw [prod_smul_left, prod_smul_left, prod_smul_right] at h
  exact h

def leftMulGaugeMeasurableEquiv {γ : RealFourSpace → GaugeGroup r s} (hγ : Measurable γ) : RealFourSpace × GaugeGroup r s ≃ᵐ RealFourSpace × GaugeGroup r s where
  toFun ξ := (ξ.1, γ ξ.1 * ξ.2)
  invFun ξ := (ξ.1, (γ ξ.1)⁻¹ * ξ.2)
  left_inv ξ := by simp
  right_inv ξ := by simp
  measurable_toFun := by simp only [Equiv.coe_fn_mk]; fun_prop
  measurable_invFun := by simp only [Equiv.coe_fn_symm_mk]; fun_prop

theorem measurePreserving_leftMulGaugeMeasurableEquiv (H : InvariantProbabilityMeasures r s) {γ : RealFourSpace → GaugeGroup r s} (hγ : Measurable γ) :
    MeasurePreserving (leftMulGaugeMeasurableEquiv hγ) (volume.prod H.gaugeGroupMeasure) (volume.prod H.gaugeGroupMeasure) := by
  have := H.gaugeGroupMeasure_isInvariant_isProbability.1; have := H.gaugeGroupMeasure_isInvariant_isProbability.2
  exact (MeasurePreserving.id volume).skew_product (μc := H.gaugeGroupMeasure) (μd := H.gaugeGroupMeasure)
    (g := fun y (q : GaugeGroup r s) => γ y * q) (by unfold Function.uncurry; fun_prop)
    (Eventually.of_forall fun y => (measurePreserving_mul_left H.gaugeGroupMeasure (γ y)).map_eq)

theorem exists_measurable_gaugeGroup_eq_star {U : Set RealFourSpace} (hU : IsOpen U) {u : RealFourSpace → GaugeAmbientAlgebra r s} (hu : IsSmoothUnitaryOn u U) :
    ∃ γ : RealFourSpace → GaugeGroup r s, Measurable γ ∧ ∀ y ∈ U, (γ y).1 = star (u y) := by
  classical
  let f : RealFourSpace → GaugeGroup r s := fun y => if h : y ∈ U then ⟨star (u y), Unitary.star_mem (hu.mem_unitary y h)⟩ else 1
  have hf : ∀ y ∈ U, (f y).1 = star (u y) := fun y hy => by simp [f, hy]
  have hc : ContinuousOn f U := by
    rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
    exact hu.contDiffOn.continuousOn.star.congr hf
  refine ⟨U.piecewise f fun _ => 1, hc.measurable_piecewise continuousOn_const hU.measurableSet,
    fun y hy => ?_⟩
  rw [piecewise_eq_of_mem _ _ _ hy, hf y hy]

theorem exists_gaugeGroup_one_zero_apply_eq {k : ℍ} (hk : ‖k‖ = 1) : ∃ g : GaugeGroup 1 0, g.1.1 0 = k :=
  ⟨⟨(fun _ => k, fun _ => 1), by
    rw [Unitary.mem_iff]
    constructor <;> refine Prod.ext (funext fun _ => ?_) (funext fun j => j.elim0)
    · exact star_mul_self_of_norm_eq_one hk
    · exact mul_star_self_of_norm_eq_one hk⟩, rfl⟩

def CorrespondingParameters (U : Set RealFourSpace) (w : RealFourSpace × ℝ × ℍ) (k : ℍ) (u : RealFourSpace → GaugeAmbientAlgebra r s) (ξ ξ' : BubbleParameters r s) : Prop :=
  ξ'.1 = similarityMap w ξ.1 ∧ ξ'.2.1 = w.2.1 * ξ.2.1 ∧ ξ'.2.2.1.1.1 0 = k * ξ.2.2.1.1.1 0 ∧
    (ξ.1 ∈ U → ξ'.2.2.2.1 = star (u ξ.1) * ξ.2.2.2.1)

variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X}
theorem integral_parameterMeasure_eq_of_correspond [Fact LeftRightMulIsDoubleCover] (H : InvariantProbabilityMeasures r s) (σ : BubbleTreeShape 𝒜) (h : 𝒜.LocalFamily (GaugeAmbientAlgebra r s))
    (hh : ∀ a, IsSmoothUnitaryOn (h a) (𝒜.chartTarget a)) (U : Fin σ.numNodes → Set RealFourSpace) (w : Fin σ.numNodes → RealFourSpace × ℝ × ℍ) (k : Fin σ.numNodes → ℍ)
    (u : Fin σ.numNodes → RealFourSpace → GaugeAmbientAlgebra r s) (hU : ∀ i, IsOpen (U i)) (hw : ∀ i, IsSimilarityParameter (w i)) (hk : ∀ i, ‖k i‖ = 1)
    (hu : ∀ i, IsSmoothUnitaryOn (u i) (U i)) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (F F' : σ.ParameterSpace r s → E)
    (hF : ∀ θ θ' : σ.ParameterSpace r s, (∀ a, (θ'.1 a).1 = (θ.1 a).1 ∧
      ((θ.1 a).1 ∈ 𝒜.chartTarget a → (θ'.1 a).2.1 = star (h a (θ.1 a).1) * (θ.1 a).2.1)) →
      (∀ i, CorrespondingParameters (U i) (w i) (k i) (u i) (θ.2 i) (θ'.2 i)) → F θ = (∏ i, (w i).2.1 ^ 5) • F' θ') :
    ∫ θ, F θ ∂(σ.parameterMeasure H) = ∫ θ, F' θ ∂(σ.parameterMeasure H) := by
  have := H.gaugeGroupMeasure_isInvariant_isProbability.1; have := H.gaugeGroupMeasure_isInvariant_isProbability.2; have := H.unitQuaternionMeasure_isInvariant_isProbability.1; have := H.unitQuaternionMeasure_isInvariant_isProbability.2
  choose γ0 hγ0 eγ0 using fun a => exists_measurable_gaugeGroup_eq_star (𝒜.chart a).open_target (hh a)
  choose γ hγ eγ using fun i => exists_measurable_gaugeGroup_eq_star (hU i) (hu i)
  choose κ hκ using fun i => exists_gaugeGroup_one_zero_apply_eq (hk i)
  let Φ : σ.ParameterSpace r s ≃ᵐ σ.ParameterSpace r s := (MeasurableEquiv.piCongrRight fun a => leftMulGaugeMeasurableEquiv (hγ0 a)).prodCongr
    (MeasurableEquiv.piCongrRight fun i => similarityGaugeMeasurableEquiv (hw i) (κ i) (hγ i))
  have i1 : SigmaFinite ((volume : Measure RealFourSpace).prod H.gaugeGroupMeasure) := inferInstance
  have i3 : SigmaFinite (H.unitQuaternionMeasure.prod H.gaugeGroupMeasure) := inferInstance
  have i4 : SigmaFinite ((volume.restrict (Ioi (0 : ℝ))).prod (H.unitQuaternionMeasure.prod H.gaugeGroupMeasure)) := inferInstance
  have i2 : SigmaFinite (bubbleParameterMeasure H) := Measure.prod.instSigmaFinite
  have h1 := (measurePreserving_pi (fun _ => volume.prod H.gaugeGroupMeasure) (fun _ => volume.prod H.gaugeGroupMeasure) fun a => measurePreserving_leftMulGaugeMeasurableEquiv H (hγ0 a)).prod
    (measurePreserving_pi (fun _ => bubbleParameterMeasure H) (fun i => (((w i).2.1 ^ 5)⁻¹).toNNReal • bubbleParameterMeasure H) fun i => measurePreserving_similarityGaugeMeasurableEquiv H (hw i) (κ i) (hγ i))
  rw [measure_pi_smul] at h1
  have h2 : MeasurePreserving Φ (σ.parameterMeasure H) ((∏ i, (((w i).2.1 ^ 5)⁻¹).toNNReal) • σ.parameterMeasure H) := by
    rw [prod_smul_right] at h1
    exact h1
  have h3 := h2.integral_comp Φ.measurableEmbedding F'
  have h4 : ∀ θ, F θ = (∏ i, (w i).2.1 ^ 5) • F' (Φ θ) := fun θ => by
    refine hF θ (Φ θ) (fun a => ⟨rfl, fun ha => ?_⟩) fun i => ⟨rfl, rfl, ?_, fun hi => ?_⟩
    · rw [← eγ0 a _ ha]; rfl
    · rw [← hκ i]; rfl
    · rw [← eγ i _ hi]; rfl
  simp only [h4]
  rw [integral_smul, h3, integral_smul_nnreal_measure, NNReal.smul_def, smul_smul, NNReal.coe_prod,
    ← Finset.prod_mul_distrib, Finset.prod_eq_one, one_smul]
  intro i _
  have h5 := pow_pos (hw i).1 5
  rw [Real.coe_toNNReal _ (inv_pos.2 h5).le, mul_inv_cancel₀ h5.ne']

end GaugeSimilarityInvariance
end MonopoleEquations
