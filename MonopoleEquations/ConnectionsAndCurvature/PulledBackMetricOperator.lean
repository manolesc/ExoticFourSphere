import MonopoleEquations.ConnectionsAndCurvature.InversionChartsAndClutching
import MonopoleEquations.ConnectionsAndCurvature.LocalIsometryInCoordinates
open scoped RealInnerProductSpace ContDiff Manifold Topology
open Set
noncomputable section
namespace MonopoleEquations
namespace MetricInterpolationPath
open MetricAtlasIndependence

def adjointCLM : (RealFourSpace →L[ℝ] RealFourSpace) →L[ℝ] (RealFourSpace →L[ℝ] RealFourSpace) :=
  LinearMap.mkContinuous
    { toFun := fun L => ContinuousLinearMap.adjoint L
      map_add' := fun L L' => by simp
      map_smul' := fun c L => by simp }
    1 (fun L => by simp)

theorem adjointCLM_apply (L : RealFourSpace →L[ℝ] RealFourSpace) : adjointCLM L = ContinuousLinearMap.adjoint L := rfl

def innerPullbackOperator (L : RealFourSpace →L[ℝ] RealFourSpace) : RealFourSpace →L[ℝ] RealFourSpace := adjointCLM L ∘L L

theorem inner_innerPullbackOperator_apply (L : RealFourSpace →L[ℝ] RealFourSpace) (u w : RealFourSpace) : ⟪innerPullbackOperator L u, w⟫ = ⟪L u, L w⟫ := by
  simp only [innerPullbackOperator, ContinuousLinearMap.comp_apply, adjointCLM_apply,
    ContinuousLinearMap.adjoint_inner_left]

theorem contDiffOn_innerPullbackOperator {s : Set RealFourSpace} {L : RealFourSpace → RealFourSpace →L[ℝ] RealFourSpace} (h : ContDiffOn ℝ ∞ L s) :
    ContDiffOn ℝ ∞ (fun x => innerPullbackOperator (L x)) s :=
  (adjointCLM.contDiff.comp_contDiffOn h).clm_comp h

theorem inj {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [IsManifold (𝓡 4) ∞ X]
    {φ : OpenPartialHomeomorph X RealFourSpace} (h : φ ∈ IsManifold.maximalAtlas (𝓡 4) ∞ X)
    {p : X} (hp : p ∈ φ.source) {v : RealFourSpace} (hv : mfderiv (𝓡 4) (𝓡 4) φ p v = 0) : v = 0 := by
  have hc := mfderiv_comp_of_eq (mdifferentiableAt_chart_symm h (φ.map_source hp)) (mdifferentiableAt_chart h hp) rfl
  have heq : (φ.symm ∘ φ : X → X) =ᶠ[𝓝 p] id :=
    Filter.eventually_of_mem (φ.open_source.mem_nhds hp) fun q hq => by
      simp only [Function.comp_apply, φ.left_inv hq, id]
  rw [heq.mfderiv_eq, mfderiv_id] at hc
  have := congrArg (fun L : RealFourSpace →L[ℝ] RealFourSpace => L v) hc
  change v = mfderiv (𝓡 4) (𝓡 4) φ.symm (φ p) (mfderiv (𝓡 4) (𝓡 4) φ p v) at this
  rw [this, hv, map_zero]; rfl

variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [IsManifold (𝓡 4) ∞ X]
  {𝒜 𝒜' : FiniteAtlas X}

def coframeCompFrame (e : Fin 𝒜.numCharts → Frame) (G' : OrthonormalFrameMetric 𝒜') (a : Fin 𝒜.numCharts) (b : Fin 𝒜'.numCharts) (x : RealFourSpace) :
    RealFourSpace →L[ℝ] RealFourSpace :=
  (G'.frame b).coframe (𝒜.mapInCoords 𝒜' id a b x) ∘L fderiv ℝ (𝒜.mapInCoords 𝒜' id a b) x ∘L e a x

def pulledMetricOperator (e : Fin 𝒜.numCharts → Frame) (G' : OrthonormalFrameMetric 𝒜') (a : Fin 𝒜.numCharts) (x : RealFourSpace) : RealFourSpace →L[ℝ] RealFourSpace :=
  innerPullbackOperator (coframeCompFrame e G' a (𝒜'.chartIndex ((𝒜.chart a).symm x)) x)

theorem coframeCompFrame_apply_of_mfderiv_eq (e : Fin 𝒜.numCharts → Frame) (G' : OrthonormalFrameMetric 𝒜') {a : Fin 𝒜.numCharts} {b : Fin 𝒜'.numCharts} {x : RealFourSpace}
    (hx : x ∈ 𝒜.mapOverlap 𝒜' id univ a b) {u v : RealFourSpace}
    (hv : mfderiv (𝓡 4) (𝓡 4) (𝒜.chart a) ((𝒜.chart a).symm x) v = e a x u) :
    coframeCompFrame e G' a b x u = (G'.frame b).coframe (𝒜'.chart b ((𝒜.chart a).symm x))
      (mfderiv (𝓡 4) (𝓡 4) (𝒜'.chart b) ((𝒜.chart a).symm x) v) := by
  have hpa : (𝒜.chart a).symm x ∈ (𝒜.chart a).source := (𝒜.chart a).map_target hx.1
  have hpb : (𝒜.chart a).symm x ∈ (𝒜'.chart b).source := hx.2.2
  rw [mfderiv_chart_eq_fderiv_comp_symm (𝒜.chart_mem_maximalAtlas a) (𝒜'.chart_mem_maximalAtlas b) hpa hpb, hv, (𝒜.chart a).right_inv hx.1]; rfl

theorem inner_coframeCompFrame_eq_metricInner (e : Fin 𝒜.numCharts → Frame) (G' : OrthonormalFrameMetric 𝒜') {a : Fin 𝒜.numCharts} {b : Fin 𝒜'.numCharts} {x : RealFourSpace}
    (hx : x ∈ 𝒜.mapOverlap 𝒜' id univ a b) {u u' v v' : RealFourSpace}
    (hv : mfderiv (𝓡 4) (𝓡 4) (𝒜.chart a) ((𝒜.chart a).symm x) v = e a x u)
    (hv' : mfderiv (𝓡 4) (𝓡 4) (𝒜.chart a) ((𝒜.chart a).symm x) v' = e a x u') :
    ⟪coframeCompFrame e G' a b x u, coframeCompFrame e G' a b x u'⟫ = G'.metricInner ((𝒜.chart a).symm x) v v' := by
  rw [coframeCompFrame_apply_of_mfderiv_eq e G' hx hv, coframeCompFrame_apply_of_mfderiv_eq e G' hx hv', metricInner_eq_inner_coframe G' b hx.2.2]

theorem mem_mapOverlap_chartIndex {a : Fin 𝒜.numCharts} {x : RealFourSpace} (hx : x ∈ 𝒜.chartTarget a) :
    x ∈ 𝒜.mapOverlap 𝒜' id univ a (𝒜'.chartIndex ((𝒜.chart a).symm x)) :=
  ⟨hx, trivial, (𝒜'.exists_mem_chart_source _).choose_spec⟩

theorem inner_pulledMetricOperator_eq_metricInner (e : Fin 𝒜.numCharts → Frame) (G' : OrthonormalFrameMetric 𝒜') {a : Fin 𝒜.numCharts} {x : RealFourSpace} (hx : x ∈ 𝒜.chartTarget a)
    {u u' v v' : RealFourSpace}
    (hv : mfderiv (𝓡 4) (𝓡 4) (𝒜.chart a) ((𝒜.chart a).symm x) v = e a x u)
    (hv' : mfderiv (𝓡 4) (𝓡 4) (𝒜.chart a) ((𝒜.chart a).symm x) v' = e a x u') :
    ⟪pulledMetricOperator e G' a x u, u'⟫ = G'.metricInner ((𝒜.chart a).symm x) v v' := by
  rw [pulledMetricOperator, inner_innerPullbackOperator_apply]; exact inner_coframeCompFrame_eq_metricInner e G' (mem_mapOverlap_chartIndex hx) hv hv'

theorem pulledMetricOperator_eq_innerPullbackOperator (e : Fin 𝒜.numCharts → Frame) (G' : OrthonormalFrameMetric 𝒜') {a : Fin 𝒜.numCharts} {b : Fin 𝒜'.numCharts} {x : RealFourSpace}
    (hx : x ∈ 𝒜.mapOverlap 𝒜' id univ a b) : pulledMetricOperator e G' a x = innerPullbackOperator (coframeCompFrame e G' a b x) := by
  ext1 u; apply ext_inner_right ℝ; intro u'
  obtain ⟨v, hv⟩ := exists_mfderiv_chart_eq (𝒜.chart_mem_maximalAtlas a) ((𝒜.chart a).map_target hx.1) (e a x u)
  obtain ⟨v', hv'⟩ := exists_mfderiv_chart_eq (𝒜.chart_mem_maximalAtlas a) ((𝒜.chart a).map_target hx.1) (e a x u')
  rw [inner_pulledMetricOperator_eq_metricInner e G' hx.1 hv hv', inner_innerPullbackOperator_apply, inner_coframeCompFrame_eq_metricInner e G' hx hv hv']

theorem contDiffOn_coframeCompFrame (e : Fin 𝒜.numCharts → Frame) (G' : OrthonormalFrameMetric 𝒜') {a : Fin 𝒜.numCharts} (b : Fin 𝒜'.numCharts)
    (he : (e a).IsSmoothOn (𝒜.chartTarget a)) : ContDiffOn ℝ ∞ (coframeCompFrame e G' a b) (𝒜.mapOverlap 𝒜' id univ a b) := by
  have hψ : ContDiffOn ℝ ∞ (𝒜.mapInCoords 𝒜' id a b) (𝒜.mapOverlap 𝒜' id univ a b) :=
    (contDiffOn_chart_comp_symm (𝒜.chart_mem_maximalAtlas a) (𝒜'.chart_mem_maximalAtlas b)).mono (fun x hx => ⟨hx.1, hx.2.2⟩)
  have hmaps : MapsTo (𝒜.mapInCoords 𝒜' id a b) (𝒜.mapOverlap 𝒜' id univ a b) (𝒜'.chartTarget b) :=
    fun x hx => (𝒜'.chart b).map_source hx.2.2
  exact ((G'.frame_isSmoothOn b).contDiffOn_coframe.comp hψ hmaps).clm_comp
    ((hψ.fderiv_of_isOpen (isOpen_mapOverlap a b) (m := ∞) (by simp)).clm_comp
      (he.contDiffOn.mono fun x hx => hx.1))

theorem contDiffOn_pulledMetricOperator (e : Fin 𝒜.numCharts → Frame) (G' : OrthonormalFrameMetric 𝒜') {a : Fin 𝒜.numCharts}
    (he : (e a).IsSmoothOn (𝒜.chartTarget a)) : ContDiffOn ℝ ∞ (pulledMetricOperator e G' a) (𝒜.chartTarget a) := by
  apply contDiffOn_of_locally_contDiffOn
  intro x hx
  refine ⟨_, isOpen_mapOverlap a (𝒜'.chartIndex ((𝒜.chart a).symm x)), mem_mapOverlap_chartIndex hx, ?_⟩
  refine ((contDiffOn_innerPullbackOperator (contDiffOn_coframeCompFrame e G' _ he)).mono inter_subset_right).congr ?_
  intro y hy; exact pulledMetricOperator_eq_innerPullbackOperator e G' hy.2

end MetricInterpolationPath
end MonopoleEquations
