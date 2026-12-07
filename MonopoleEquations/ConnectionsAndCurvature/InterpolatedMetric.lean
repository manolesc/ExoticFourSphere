import MonopoleEquations.ConnectionsAndCurvature.PulledMetricPositivity
open scoped RealInnerProductSpace ContDiff Manifold Topology
open Set
noncomputable section
namespace MonopoleEquations
namespace MetricInterpolationPath
open MetricAtlasIndependence

def invSqrt [h : Fact ExistsSmoothInvSqrt] : (RealFourSpace →L[ℝ] RealFourSpace) → (RealFourSpace →L[ℝ] RealFourSpace) := h.out.choose

theorem invSqrt_spec [h : Fact ExistsSmoothInvSqrt] : ContDiffOn ℝ ∞ invSqrt posDefOperators ∧ invSqrt 1 = 1 ∧
    ∀ S ∈ posDefOperators, invSqrt S ∈ posDefOperators ∧ invSqrt S * S * invSqrt S = 1 ∧ (invSqrt S).IsInvertible ∧ 0 < (invSqrt S).det ∧
      ∀ S' ∈ posDefOperators, ∀ O : RealFourSpace →L[ℝ] RealFourSpace, O * S = S' * O → (∀ v, ‖O v‖ = ‖v‖) →
        O * invSqrt S = invSqrt S' * O :=
  h.out.choose_spec

variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [IsManifold (𝓡 4) ∞ X]
  {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {P : QuaternionicRepresentation r s V}
  {𝒜 𝒜' : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜}

def interpolatedOperator (M : CompatibleMetric B) (G' : OrthonormalFrameMetric 𝒜') (t : ℝ) (a : Fin 𝒜.numCharts) (x : RealFourSpace) : RealFourSpace →L[ℝ] RealFourSpace :=
  (1 - t) • (1 : RealFourSpace →L[ℝ] RealFourSpace) + t • pulledMetricOperator M.frame G' a x

def interpolatedFrame [Fact ExistsSmoothInvSqrt] (M : CompatibleMetric B) (G' : OrthonormalFrameMetric 𝒜') (t : ℝ) (a : Fin 𝒜.numCharts) : Frame :=
  fun x => M.frame a x ∘L invSqrt (interpolatedOperator M G' t a x)

theorem interpolatedOperator_mem_posDefOperators (M : CompatibleMetric B) (G' : OrthonormalFrameMetric 𝒜') {t : ℝ} (ht : 0 ≤ t ∧ t ≤ 1) {a : Fin 𝒜.numCharts} {x : RealFourSpace}
    (hx : x ∈ 𝒜.chartTarget a) : interpolatedOperator M G' t a x ∈ posDefOperators :=
  convexComb_one_mem_posDefOperators (pulledMetricOperator_mem_posDefOperators M.frame G' (M.frame_isSmoothOn a) hx) ht

theorem interpolatedFrame_isSmoothOn [Fact ExistsSmoothInvSqrt] (M : CompatibleMetric B) (G' : OrthonormalFrameMetric 𝒜') {t : ℝ} (ht : 0 ≤ t ∧ t ≤ 1)
    (a : Fin 𝒜.numCharts) : (interpolatedFrame M G' t a).IsSmoothOn (𝒜.chartTarget a) := by
  have hS := contDiffOn_pulledMetricOperator M.frame G' (M.frame_isSmoothOn a)
  have hSt' : ContDiffOn ℝ ∞ (fun x => (1 - t) • (1 : RealFourSpace →L[ℝ] RealFourSpace) + t • pulledMetricOperator M.frame G' a x) (𝒜.chartTarget a) :=
    contDiffOn_const.add (hS.const_smul t)
  have hSt : ContDiffOn ℝ ∞ (interpolatedOperator M G' t a) (𝒜.chartTarget a) := hSt'
  have hq : ContDiffOn ℝ ∞ (fun x => invSqrt (interpolatedOperator M G' t a x)) (𝒜.chartTarget a) :=
    invSqrt_spec.1.comp hSt fun x hx => interpolatedOperator_mem_posDefOperators M G' ht hx
  have h2 : ContDiffOn ℝ ∞ (fun x => M.frame a x ∘L invSqrt (interpolatedOperator M G' t a x)) (𝒜.chartTarget a) :=
    (M.frame_isSmoothOn a).contDiffOn.clm_comp hq
  refine ⟨(M.frame_isSmoothOn a).isOpen, h2, fun x hx => ?_⟩
  exact ((M.frame_isSmoothOn a).isInvertible x hx).comp (invSqrt_spec.2.2 _ (interpolatedOperator_mem_posDefOperators M G' ht hx)).2.2.1

theorem interpolatedFrame_isTransition [Fact ExistsSmoothInvSqrt] (M : CompatibleMetric B) (G' : OrthonormalFrameMetric 𝒜') {t : ℝ} (ht : 0 ≤ t ∧ t ≤ 1)
    (a b : Fin 𝒜.numCharts) :
    IsTransition (interpolatedFrame M G' t a) (𝒜.overlap a b) (interpolatedFrame M G' t b) (𝒜.chartTarget b) (𝒜.transition a b) (B.liftedTransition a b) := by
  have hT := M.isTransition a b
  have hovo : IsOpen (𝒜.overlap a b) := (𝒜.chart a).isOpen_inter_preimage_symm (𝒜.chart b).open_source
  refine ⟨⟨(interpolatedFrame_isSmoothOn M G' ht a).mono hovo (fun x hx => hx.1), interpolatedFrame_isSmoothOn M G' ht b,
    hT.isLocalIsometry.contDiffOn, hT.isLocalIsometry.mapsTo, hT.isLocalIsometry.norm_frameChange_apply, fun x hx => ?_⟩, hT.contDiffOn, hT.mem_unitary⟩
  have hy : 𝒜.transition a b x ∈ 𝒜.chartTarget b := hT.isLocalIsometry.mapsTo hx
  have hcomm := mul_convexComb_one_eq_of_mul_eq (mul_pulledMetricOperator_eq_of_isLocalIsometry M.frame G' hT.isLocalIsometry hx) t
  have hsq := (invSqrt_spec.2.2 _ (interpolatedOperator_mem_posDefOperators M G' ht hx.1)).2.2.2.2 _ (interpolatedOperator_mem_posDefOperators M G' ht hy) _ hcomm
    (hT.isLocalIsometry.norm_frameChange_apply x hx)
  show fderiv ℝ (𝒜.transition a b) x ∘L (M.frame a x ∘L invSqrt (interpolatedOperator M G' t a x)) =
    (M.frame b (𝒜.transition a b x) ∘L invSqrt (interpolatedOperator M G' t b (𝒜.transition a b x))) ∘L SpinGaugeMonoid.frameChange (B.liftedTransition a b) x
  calc fderiv ℝ (𝒜.transition a b) x ∘L (M.frame a x ∘L invSqrt (interpolatedOperator M G' t a x))
      = (fderiv ℝ (𝒜.transition a b) x ∘L M.frame a x) ∘L invSqrt (interpolatedOperator M G' t a x) := rfl
    _ = (M.frame b (𝒜.transition a b x) ∘L SpinGaugeMonoid.frameChange (B.liftedTransition a b) x) ∘L invSqrt (interpolatedOperator M G' t a x) := by
        rw [hT.isLocalIsometry.fderiv_comp_frame_eq x hx]
    _ = M.frame b (𝒜.transition a b x) ∘L (SpinGaugeMonoid.frameChange (B.liftedTransition a b) x * invSqrt (interpolatedOperator M G' t a x)) := rfl
    _ = M.frame b (𝒜.transition a b x) ∘L (invSqrt (interpolatedOperator M G' t b (𝒜.transition a b x)) * SpinGaugeMonoid.frameChange (B.liftedTransition a b) x) := by
        rw [hsq]
    _ = _ := rfl

def interpolatedMetric [Fact ExistsSmoothInvSqrt] (M : CompatibleMetric B) (G' : OrthonormalFrameMetric 𝒜') (t : Icc (0 : ℝ) 1) : CompatibleMetric B :=
  ⟨interpolatedFrame M G' t, fun a => interpolatedFrame_isSmoothOn M G' t.2 a, interpolatedFrame_isTransition M G' t.2⟩

theorem metricInner_interpolatedMetric_one [Fact ExistsSmoothInvSqrt] (M : CompatibleMetric B) (G' : OrthonormalFrameMetric 𝒜') :
    (interpolatedMetric M G' ⟨1, zero_le_one, le_rfl⟩).frameGeometry.metricInner = G'.metricInner := by
  funext p v w
  have hp : p ∈ (𝒜.chart (𝒜.chartIndex p)).source := (𝒜.exists_mem_chart_source p).choose_spec
  have hy : 𝒜.chart (𝒜.chartIndex p) p ∈ 𝒜.chartTarget (𝒜.chartIndex p) := (𝒜.chart _).map_source hp
  have hpy : (𝒜.chart (𝒜.chartIndex p)).symm (𝒜.chart (𝒜.chartIndex p) p) = p := (𝒜.chart _).left_inv hp
  have ht : (0 : ℝ) ≤ 1 ∧ (1 : ℝ) ≤ 1 := ⟨zero_le_one, le_rfl⟩
  have hsm := interpolatedFrame_isSmoothOn M G' ht (𝒜.chartIndex p)
  have hS1 : interpolatedOperator M G' 1 (𝒜.chartIndex p) (𝒜.chart (𝒜.chartIndex p) p) = pulledMetricOperator M.frame G' (𝒜.chartIndex p) (𝒜.chart (𝒜.chartIndex p) p) := by
    simp [interpolatedOperator]
  have spec := invSqrt_spec.2.2 _ (interpolatedOperator_mem_posDefOperators M G' ht hy)
  show ⟪(interpolatedFrame M G' 1 (𝒜.chartIndex p)).coframe (𝒜.chart (𝒜.chartIndex p) p) (mfderiv (𝓡 4) (𝓡 4) (𝒜.chart (𝒜.chartIndex p)) p v),
      (interpolatedFrame M G' 1 (𝒜.chartIndex p)).coframe (𝒜.chart (𝒜.chartIndex p) p) (mfderiv (𝓡 4) (𝓡 4) (𝒜.chart (𝒜.chartIndex p)) p w)⟫ =
    G'.metricInner p v w
  have e1 := hsm.frame_apply_coframe hy (mfderiv (𝓡 4) (𝓡 4) (𝒜.chart (𝒜.chartIndex p)) p v)
  have e2 := hsm.frame_apply_coframe hy (mfderiv (𝓡 4) (𝓡 4) (𝒜.chart (𝒜.chartIndex p)) p w)
  generalize (interpolatedFrame M G' 1 (𝒜.chartIndex p)).coframe (𝒜.chart (𝒜.chartIndex p) p)
    (mfderiv (𝓡 4) (𝓡 4) (𝒜.chart (𝒜.chartIndex p)) p v) = z at e1 ⊢
  generalize (interpolatedFrame M G' 1 (𝒜.chartIndex p)).coframe (𝒜.chart (𝒜.chartIndex p) p)
    (mfderiv (𝓡 4) (𝓡 4) (𝒜.chart (𝒜.chartIndex p)) p w) = z' at e2 ⊢
  have key := inner_pulledMetricOperator_eq_metricInner M.frame G' hy (u := invSqrt (interpolatedOperator M G' 1 (𝒜.chartIndex p) (𝒜.chart (𝒜.chartIndex p) p)) z)
    (u' := invSqrt (interpolatedOperator M G' 1 (𝒜.chartIndex p) (𝒜.chart (𝒜.chartIndex p) p)) z') (v := v) (v' := w)
    (by rw [hpy]; exact e1.symm) (by rw [hpy]; exact e2.symm)
  rw [hpy] at key
  rw [← key, ← hS1, ← spec.1.1]
  have hz1 := congrArg (fun L : RealFourSpace →L[ℝ] RealFourSpace => L z) spec.2.1
  simp only [ContinuousLinearMap.mul_apply, ContinuousLinearMap.one_apply] at hz1
  rw [hz1]

end MetricInterpolationPath
end MonopoleEquations
