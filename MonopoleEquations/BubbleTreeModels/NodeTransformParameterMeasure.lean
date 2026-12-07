import MonopoleEquations.BubbleTreeModels.UnitaryGaugeLinesThroughPairs
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion NNReal ENNReal
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations.MomentIntegralContinuity

variable {r s : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X}

structure NodeTransform (r s : ℕ) where
  translation : RealFourSpace
  linearPart : RealFourSpace →L[ℝ] RealFourSpace
  scale : ℝ
  gauge : RealFourSpace → GaugeAmbientAlgebra r s
def NodeTransform.map (d : NodeTransform r s) (ξ : BubbleParameters r s) : BubbleParameters r s :=
  (d.translation + d.scale • d.linearPart ξ.1, d.scale * ξ.2.1, ξ.2.2.1, (measurableUnitaryGauge d.gauge ξ.1)⁻¹ * ξ.2.2.2)
def NodeTransform.volumeScaleFactor (d : NodeTransform r s) : ℝ := d.scale ^ 5 * |d.linearPart.det|
def bubbleParameterMeasure (H : InvariantProbabilityMeasures r s) : Measure (BubbleParameters r s) := volume.prod ((volume.restrict (Ioi 0)).prod (H.unitQuaternionMeasure.prod H.gaugeGroupMeasure))
instance instIsProbabilityMeasureGaugeGroupMeasure (H : InvariantProbabilityMeasures r s) : IsProbabilityMeasure H.gaugeGroupMeasure := H.gaugeGroupMeasure_isInvariant_isProbability.2
instance instIsProbabilityMeasureUnitQuaternionMeasure (H : InvariantProbabilityMeasures r s) : IsProbabilityMeasure H.unitQuaternionMeasure := H.unitQuaternionMeasure_isInvariant_isProbability.2
instance instInvariantMeasureGaugeGroupMeasure (H : InvariantProbabilityMeasures r s) : H.gaugeGroupMeasure.IsHaarMeasure := H.gaugeGroupMeasure_isInvariant_isProbability.1
instance instSigmaFiniteGaugeGroupMeasure (H : InvariantProbabilityMeasures r s) : SigmaFinite H.gaugeGroupMeasure := IsFiniteMeasure.toSigmaFinite _
instance instSigmaFiniteUnitQuaternionMeasure (H : InvariantProbabilityMeasures r s) : SigmaFinite H.unitQuaternionMeasure := IsFiniteMeasure.toSigmaFinite _
instance instSigmaFiniteVolumeProdGaugeGroupMeasure (H : InvariantProbabilityMeasures r s) :
    SigmaFinite ((volume : Measure RealFourSpace).prod H.gaugeGroupMeasure) :=
  Measure.prod.instSigmaFinite
instance instSigmaFiniteBubbleParameterMeasure (H : InvariantProbabilityMeasures r s) : SigmaFinite (bubbleParameterMeasure H) :=
  haveI : SigmaFinite (H.unitQuaternionMeasure.prod H.gaugeGroupMeasure) := Measure.prod.instSigmaFinite
  haveI : SigmaFinite (((volume : Measure ℝ).restrict (Ioi 0)).prod (H.unitQuaternionMeasure.prod H.gaugeGroupMeasure)) :=
    Measure.prod.instSigmaFinite
  Measure.prod.instSigmaFinite
instance instIsFiniteMeasureOnCompactsParameterMeasure (H : InvariantProbabilityMeasures r s) (σ : BubbleTreeShape 𝒜) :
    IsFiniteMeasureOnCompacts (σ.parameterMeasure H) :=
  haveI : IsFiniteMeasureOnCompacts (bubbleParameterMeasure H) := by unfold bubbleParameterMeasure; infer_instance
  haveI : IsFiniteMeasureOnCompacts (Measure.pi fun _ : Fin σ.numNodes => bubbleParameterMeasure H) :=
    Measure.pi.isFiniteMeasureOnCompacts _
  haveI : IsFiniteMeasureOnCompacts (Measure.pi fun _ : Fin 𝒜.numCharts => (volume : Measure RealFourSpace).prod H.gaugeGroupMeasure) :=
    Measure.pi.isFiniteMeasureOnCompacts _
  Measure.prod.instIsFiniteMeasureOnCompacts _ (Measure.pi fun _ : Fin σ.numNodes => bubbleParameterMeasure H)

theorem measurePreserving_affine (b : RealFourSpace) (L : RealFourSpace →L[ℝ] RealFourSpace) (hL : L.det ≠ 0) :
    MeasurePreserving (fun y => b + L y) (|L.det|.toNNReal • volume) volume := by
  refine (measurePreserving_add_left volume b).comp ⟨L.continuous.measurable, ?_⟩
  have := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure RealFourSpace) (f := (L : RealFourSpace →ₗ[ℝ] RealFourSpace)) hL
  rw [Measure.map_smul, show (L : RealFourSpace → RealFourSpace) = (L : RealFourSpace →ₗ[ℝ] RealFourSpace) from rfl, this, ENNReal.smul_def, smul_smul]
  change (ENNReal.ofReal |L.det| * ENNReal.ofReal |L.det⁻¹|) • _ = _
  rw [← ENNReal.ofReal_mul (abs_nonneg _), ← abs_mul, mul_inv_cancel₀ hL]; simp

theorem measurePreserving_const_mul_Ioi {a : ℝ} (ha : 0 < a) :
    MeasurePreserving (fun x => a * x) (a.toNNReal • volume.restrict (Ioi 0)) (volume.restrict (Ioi 0)) := by
  have h1 : MeasurePreserving (fun x : ℝ => a * x) (a.toNNReal • volume) volume := by
    refine ⟨by fun_prop, ?_⟩
    rw [Measure.map_smul, Real.map_volume_mul_left ha.ne', ENNReal.smul_def, smul_smul]
    change (ENNReal.ofReal a * ENNReal.ofReal |a⁻¹|) • _ = _
    rw [← ENNReal.ofReal_mul ha.le, abs_of_pos (inv_pos.2 ha), mul_inv_cancel₀ ha.ne']; simp
  have := h1.restrict_preimage (s := Ioi 0) measurableSet_Ioi
  rw [show (fun x : ℝ => a * x) ⁻¹' Ioi 0 = Ioi 0 by ext x; simp [ha], Measure.restrict_smul] at this
  exact this

theorem NodeTransform.measurePreserving_map [SecondCountableTopology (GaugeGroup r s)] [SecondCountableTopology (GaugeGroup 1 0)] (H : InvariantProbabilityMeasures r s)
    (d : NodeTransform r s) (h1 : 0 < d.scale)
    (h2 : d.linearPart.det ≠ 0) : MeasurePreserving d.map (d.volumeScaleFactor.toNNReal • bubbleParameterMeasure H) (bubbleParameterMeasure H) := by
  have hd : (d.scale • d.linearPart).det = d.scale ^ 4 * d.linearPart.det := by
    simp [ContinuousLinearMap.det, LinearMap.det_smul]
  have hm := measurable_measurableUnitaryGauge d.gauge
  have := (measurePreserving_affine d.translation (d.scale • d.linearPart) (by rw [hd]; positivity)).skew_product
    (μc := (d.scale.toNNReal • volume.restrict (Ioi 0)).prod (H.unitQuaternionMeasure.prod H.gaugeGroupMeasure))
    (μd := (volume.restrict (Ioi 0)).prod (H.unitQuaternionMeasure.prod H.gaugeGroupMeasure))
    (g := fun y (q : ℝ × GaugeGroup 1 0 × GaugeGroup r s) => (d.scale * q.1, q.2.1, (measurableUnitaryGauge d.gauge y)⁻¹ * q.2.2))
    (by unfold Function.uncurry; fun_prop)
    (Eventually.of_forall fun y => ((measurePreserving_const_mul_Ioi h1).prod ((MeasurePreserving.id H.unitQuaternionMeasure).prod
      (measurePreserving_mul_left H.gaugeGroupMeasure (measurableUnitaryGauge d.gauge y)⁻¹))).map_eq)
  rw [Measure.prod_smul_left, Measure.prod_smul_left, Measure.prod_smul_right, smul_smul,
    ← Real.toNNReal_mul (abs_nonneg _), hd, abs_mul, abs_of_pos (pow_pos h1 4),
    show d.scale ^ 4 * |d.linearPart.det| * d.scale = d.volumeScaleFactor by unfold NodeTransform.volumeScaleFactor; ring] at this
  exact this

def transformParameters (σ : BubbleTreeShape 𝒜) (g : 𝒜.LocalFamily (GaugeAmbientAlgebra r s)) (d : Fin σ.numNodes → NodeTransform r s) (θ : σ.ParameterSpace r s) : σ.ParameterSpace r s :=
  (fun a => ((θ.1 a).1, (measurableUnitaryGauge (g a) (θ.1 a).1)⁻¹ * (θ.1 a).2), fun i => (d i).map (θ.2 i))

theorem measurePreserving_transformParameters [SecondCountableTopology (GaugeGroup r s)] [SecondCountableTopology (GaugeGroup 1 0)] (H : InvariantProbabilityMeasures r s)
    (σ : BubbleTreeShape 𝒜) (g : 𝒜.LocalFamily (GaugeAmbientAlgebra r s)) (d : Fin σ.numNodes → NodeTransform r s) (h1 : ∀ i, 0 < (d i).scale)
    (h2 : ∀ i, (d i).linearPart.det ≠ 0) :
    MeasurePreserving (transformParameters σ g d) ((∏ i, (d i).volumeScaleFactor).toNNReal • σ.parameterMeasure H) (σ.parameterMeasure H) := by
  have a1 : ∀ a, MeasurePreserving (fun q : RealFourSpace × GaugeGroup r s => (q.1, (measurableUnitaryGauge (g a) q.1)⁻¹ * q.2))
      (volume.prod H.gaugeGroupMeasure) (volume.prod H.gaugeGroupMeasure) := fun a => by
    have hm := measurable_measurableUnitaryGauge (g a)
    exact (MeasurePreserving.id volume).skew_product (g := fun y (q : GaugeGroup r s) => (measurableUnitaryGauge (g a) y)⁻¹ * q)
      (by unfold Function.uncurry; fun_prop)
      (Eventually.of_forall fun y => (measurePreserving_mul_left H.gaugeGroupMeasure _).map_eq)
  have := (measurePreserving_pi _ _ a1).prod (measurePreserving_pi _ _ fun i => (d i).measurePreserving_map H (h1 i) (h2 i))
  rw [pi_smul_eq_prod_smul, Measure.prod_smul_right, ← Real.toNNReal_prod_of_nonneg
    (fun i _ => by have := h1 i; unfold NodeTransform.volumeScaleFactor; positivity)] at this
  exact this

def bubbleParameterBox (r s : ℕ) (R : ℝ) : Set (BubbleParameters r s) := closedBall 0 R ×ˢ Icc R⁻¹ R ×ˢ univ
def parameterBox (σ : BubbleTreeShape 𝒜) (r s : ℕ) (R : ℝ) : Set (σ.ParameterSpace r s) :=
  (univ.pi fun _ => closedBall 0 R ×ˢ univ) ×ˢ univ.pi fun _ => bubbleParameterBox r s R
theorem mem_parameterBox {σ : BubbleTreeShape 𝒜} {R : ℝ} {θ : σ.ParameterSpace r s} : θ ∈ parameterBox σ r s R ↔
    (∀ a, ‖(θ.1 a).1‖ ≤ R) ∧ ∀ i, ‖(θ.2 i).1‖ ≤ R ∧ (θ.2 i).2.1 ∈ Icc R⁻¹ R := by
  simp [parameterBox, bubbleParameterBox]
theorem isCompact_parameterBox [CompactSpace (GaugeGroup r s)] [CompactSpace (GaugeGroup 1 0)] (σ : BubbleTreeShape 𝒜) (R : ℝ) :
    IsCompact (parameterBox σ r s R) :=
  (isCompact_univ_pi fun _ => (isCompact_closedBall _ _).prod isCompact_univ).prod
    (isCompact_univ_pi fun _ => (isCompact_closedBall _ _).prod (isCompact_Icc.prod isCompact_univ))
def NodeTransform.imageRegion (d : NodeTransform r s) (R : ℝ) : Set (BubbleParameters r s) :=
  {ξ | ξ.2.1 / d.scale ∈ Icc R⁻¹ R ∧ ∃ Y ∈ closedBall (0 : RealFourSpace) R, ξ.1 = d.translation + d.scale • d.linearPart Y}
def parameterImageRegion (σ : BubbleTreeShape 𝒜) (d : Fin σ.numNodes → NodeTransform r s) (R : ℝ) : Set (σ.ParameterSpace r s) :=
  {θ | (∀ a, ‖(θ.1 a).1‖ ≤ R) ∧ ∀ i, θ.2 i ∈ (d i).imageRegion R}
theorem isClosed_parameterImageRegion (σ : BubbleTreeShape 𝒜) (d : Fin σ.numNodes → NodeTransform r s) (R : ℝ) : IsClosed (parameterImageRegion σ d R) := by
  have h : ∀ e : NodeTransform r s, IsClosed (e.imageRegion R) := fun e => by
    have h1 : IsClosed ((fun Y => e.translation + e.scale • e.linearPart Y) '' closedBall (0 : RealFourSpace) R) :=
      ((isCompact_closedBall _ _).image (by fun_prop)).isClosed
    have : e.imageRegion R = (fun ξ : BubbleParameters r s => ξ.2.1 / e.scale) ⁻¹' Icc R⁻¹ R ∩ Prod.fst ⁻¹'
        ((fun Y => e.translation + e.scale • e.linearPart Y) '' closedBall (0 : RealFourSpace) R) := by
      ext ξ; simp only [NodeTransform.imageRegion, mem_setOf_eq, mem_inter_iff, mem_preimage, mem_image, eq_comm]
    rw [this]
    exact (isClosed_Icc.preimage (by fun_prop)).inter (h1.preimage continuous_fst)
  simp only [parameterImageRegion, setOf_and, setOf_forall]
  exact (isClosed_iInter fun a => isClosed_le (by fun_prop) continuous_const).inter
    (isClosed_iInter fun i => (h (d i)).preimage (f := fun θ : σ.ParameterSpace r s => θ.2 i) (by fun_prop))
theorem preimage_transformParameters_parameterImageRegion (σ : BubbleTreeShape 𝒜) (g : 𝒜.LocalFamily (GaugeAmbientAlgebra r s)) (d : Fin σ.numNodes → NodeTransform r s) (h1 : ∀ i, 0 < (d i).scale)
    (h2 : ∀ i, (d i).linearPart.det ≠ 0) (R : ℝ) : transformParameters σ g d ⁻¹' parameterImageRegion σ d R = parameterBox σ r s R := by
  ext θ
  rw [mem_parameterBox]
  simp only [parameterImageRegion, transformParameters, mem_preimage, mem_setOf_eq, NodeTransform.imageRegion, NodeTransform.map]
  refine and_congr Iff.rfl (forall_congr' fun i => ?_)
  rw [mul_div_cancel_left₀ _ (h1 i).ne', and_comm]
  refine and_congr ⟨?_, fun h => ⟨_, by simpa using h, rfl⟩⟩ Iff.rfl
  rintro ⟨Y, hY, h⟩
  have inj : Function.Injective (d i).linearPart :=
    (LinearMap.equivOfDetNeZero ((d i).linearPart : RealFourSpace →ₗ[ℝ] RealFourSpace) (h2 i)).injective
  rw [inj (smul_right_injective _ (h1 i).ne' (add_left_cancel h))]
  simpa using hY

theorem ae_scale_pos (H : InvariantProbabilityMeasures r s) (σ : BubbleTreeShape 𝒜) : ∀ᵐ θ ∂σ.parameterMeasure H, ∀ i, 0 < (θ.2 i).2.1 := by
  refine eventually_all.2 fun i => ?_
  have q : Measure.QuasiMeasurePreserving (fun θ : σ.ParameterSpace r s => (θ.2 i).2.1) (σ.parameterMeasure H) (volume.restrict (Ioi 0)) :=
    Measure.quasiMeasurePreserving_fst.comp (Measure.quasiMeasurePreserving_snd.comp
      ((Measure.quasiMeasurePreserving_eval (fun _ : Fin σ.numNodes => bubbleParameterMeasure H) i).comp
        Measure.quasiMeasurePreserving_snd))
  exact q.ae (ae_restrict_mem measurableSet_Ioi)
def avoidingParameters (σ : BubbleTreeShape 𝒜) (r s : ℕ) (N : Set RealFourSpace) : Set (σ.ParameterSpace r s) :=
  {θ | (∀ a, (θ.1 a).1 ∉ N) ∧ ∀ i, (θ.2 i).1 ∉ N}
theorem isOpen_avoidingParameters (σ : BubbleTreeShape 𝒜) {N : Set RealFourSpace} (hN : IsClosed N) : IsOpen (avoidingParameters σ r s N) := by
  simp only [avoidingParameters, setOf_and, setOf_forall]
  exact (isOpen_iInter_of_finite fun a => hN.isOpen_compl.preimage
    (f := fun θ : σ.ParameterSpace r s => (θ.1 a).1) (by fun_prop)).inter (isOpen_iInter_of_finite fun i =>
      hN.isOpen_compl.preimage (f := fun θ : σ.ParameterSpace r s => (θ.2 i).1) (by fun_prop))
theorem ae_mem_avoidingParameters (H : InvariantProbabilityMeasures r s) (σ : BubbleTreeShape 𝒜) {N : Set RealFourSpace} (hN : volume N = 0) : ∀ᵐ θ ∂σ.parameterMeasure H, θ ∈ avoidingParameters σ r s N := by
  have h : ∀ᵐ y : RealFourSpace, y ∉ N := compl_mem_ae_iff.2 hN
  refine Eventually.and (eventually_all.2 fun a => ?_) (eventually_all.2 fun i => ?_)
  · have q : Measure.QuasiMeasurePreserving (fun θ : σ.ParameterSpace r s => (θ.1 a).1) (σ.parameterMeasure H) volume :=
      Measure.quasiMeasurePreserving_fst.comp
        ((Measure.quasiMeasurePreserving_eval (fun _ : Fin 𝒜.numCharts => (volume : Measure RealFourSpace).prod H.gaugeGroupMeasure) a).comp
          Measure.quasiMeasurePreserving_fst)
    exact q.ae h
  · have q : Measure.QuasiMeasurePreserving (fun θ : σ.ParameterSpace r s => (θ.2 i).1) (σ.parameterMeasure H) volume :=
      Measure.quasiMeasurePreserving_fst.comp
        ((Measure.quasiMeasurePreserving_eval (fun _ : Fin σ.numNodes => bubbleParameterMeasure H) i).comp
          Measure.quasiMeasurePreserving_snd)
    exact q.ae h
theorem eventually_subset_parameterBox {σ : BubbleTreeShape 𝒜} {K : Set (σ.ParameterSpace r s)} (hK : IsCompact K) (hp : ∀ θ ∈ K, ∀ i, 0 < (θ.2 i).2.1) :
    ∀ᶠ R in atTop, K ⊆ parameterBox σ r s R := by
  have bd : ∀ f : σ.ParameterSpace r s → ℝ, ContinuousOn f K → ∀ᶠ R in atTop, ∀ θ ∈ K, f θ ≤ R := fun f hf => by
    obtain ⟨b, hb⟩ := hK.bddAbove_image hf
    filter_upwards [eventually_ge_atTop b] with R hR θ hθ using (hb ⟨θ, hθ, rfl⟩).trans hR
  have h1 := eventually_all.2 fun a => bd (fun θ => ‖(θ.1 a).1‖) (by fun_prop)
  have h2 := eventually_all.2 fun i => bd (fun θ => ‖(θ.2 i).1‖) (by fun_prop)
  have h3 := eventually_all.2 fun i => bd (fun θ => (θ.2 i).2.1) (by fun_prop)
  have h4 := eventually_all.2 fun i => bd (fun θ => ((θ.2 i).2.1)⁻¹)
    (ContinuousOn.inv₀ (by fun_prop) fun θ hθ => (hp θ hθ i).ne')
  filter_upwards [h1, h2, h3, h4] with R h1 h2 h3 h4 θ hθ
  exact mem_parameterBox.2 ⟨fun a => h1 a θ hθ, fun i => ⟨h2 i θ hθ, inv_le_of_inv_le₀ (hp θ hθ i) (h4 i θ hθ),
    h3 i θ hθ⟩⟩

end MonopoleEquations.MomentIntegralContinuity
