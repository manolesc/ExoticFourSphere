import MonopoleEquations.ConnectionsAndCurvature.ChartDifferentiability
open scoped RealInnerProductSpace ContDiff Manifold Topology
open Set
noncomputable section
namespace MonopoleEquations
namespace MetricAtlasIndependence

variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [IsManifold (𝓡 4) ∞ X]

theorem metricInner_eq_inner_coframe {𝒜 : FiniteAtlas X} (G : OrthonormalFrameMetric 𝒜) (a : Fin 𝒜.numCharts) {p : X} (hp : p ∈ (𝒜.chart a).source)
    (v w : RealFourSpace) : G.metricInner p v w =
      ⟪(G.frame a).coframe (𝒜.chart a p) (mfderiv (𝓡 4) (𝓡 4) (𝒜.chart a) p v),
        (G.frame a).coframe (𝒜.chart a p) (mfderiv (𝓡 4) (𝓡 4) (𝒜.chart a) p w)⟫ := by
  have hc : p ∈ (𝒜.chart (𝒜.chartIndex p)).source := (𝒜.exists_mem_chart_source p).choose_spec
  set c := 𝒜.chartIndex p with hcdef
  have hy : 𝒜.chart c p ∈ 𝒜.overlap c a :=
    ⟨(𝒜.chart c).map_source hc, by simp only [Set.mem_preimage, (𝒜.chart c).left_inv hc]; exact hp⟩
  have I := G.frame_isLocalIsometry c a
  have key' : ∀ s : RealFourSpace, (G.frame a).coframe (𝒜.chart a p) (fderiv ℝ (𝒜.transition c a) (𝒜.chart c p) s) =
      G.transitionRotation c a (𝒜.chart c p) ((G.frame c).coframe (𝒜.chart c p) s) := by
    intro s
    have h1 := congrArg (fun L : RealFourSpace →L[ℝ] RealFourSpace => L ((G.frame c).coframe (𝒜.chart c p) s)) (I.fderiv_comp_frame_eq _ hy)
    simp only [ContinuousLinearMap.comp_apply] at h1
    rw [(G.frame_isSmoothOn c).frame_apply_coframe ((𝒜.chart c).map_source hc)] at h1
    have hψ : 𝒜.transition c a (𝒜.chart c p) = 𝒜.chart a p := by
      simp only [FiniteAtlas.transition, Function.comp_apply, (𝒜.chart c).left_inv hc]
    rw [h1, hψ, (G.frame_isSmoothOn a).coframe_apply_frame ((𝒜.chart a).map_source hp)]
  have key : ∀ t : RealFourSpace, (G.frame a).coframe (𝒜.chart a p) (mfderiv (𝓡 4) (𝓡 4) (𝒜.chart a) p t) =
      G.transitionRotation c a (𝒜.chart c p) ((G.frame c).coframe (𝒜.chart c p) (mfderiv (𝓡 4) (𝓡 4) (𝒜.chart c) p t)) := by
    intro t
    rw [mfderiv_chart_eq_fderiv_comp_symm (𝒜.chart_mem_maximalAtlas c) (𝒜.chart_mem_maximalAtlas a) hc hp]
    exact key' _
  unfold OrthonormalFrameMetric.metricInner
  rw [key, key, inner_apply_apply_of_norm_apply (I.norm_frameChange_apply _ hy)]

theorem isOpen_mapOverlap {𝒜 𝒜' : FiniteAtlas X} (a : Fin 𝒜.numCharts) (b : Fin 𝒜'.numCharts) :
    IsOpen (𝒜.mapOverlap 𝒜' id Set.univ a b) :=
  (𝒜.chart a).isOpen_inter_preimage_symm (isOpen_univ.inter ((𝒜'.chart b).open_source.preimage continuous_id))

theorem isLocalIsometry_mapInCoords_of_metricInner_eq {𝒜 𝒜' : FiniteAtlas X} (G : OrthonormalFrameMetric 𝒜) (G' : OrthonormalFrameMetric 𝒜') (hip : G.metricInner = G'.metricInner)
    (a : Fin 𝒜.numCharts) (b : Fin 𝒜'.numCharts) :
    (G.frame a).IsLocalIsometry (𝒜.mapOverlap 𝒜' id Set.univ a b) (G'.frame b) (𝒜'.chartTarget b) (𝒜.mapInCoords 𝒜' id a b)
      fun x => (G'.frame b).coframe (𝒜.mapInCoords 𝒜' id a b x) ∘L fderiv ℝ (𝒜.mapInCoords 𝒜' id a b) x ∘L G.frame a x := by
  have hmaps : Set.MapsTo (𝒜.mapInCoords 𝒜' id a b) (𝒜.mapOverlap 𝒜' id Set.univ a b) (𝒜'.chartTarget b) :=
    fun x hx => (𝒜'.chart b).map_source hx.2.2
  refine ⟨(G.frame_isSmoothOn a).mono (isOpen_mapOverlap a b) (fun x hx => hx.1), G'.frame_isSmoothOn b, ?_, hmaps, ?_, ?_⟩
  · exact (contDiffOn_chart_comp_symm (𝒜.chart_mem_maximalAtlas a) (𝒜'.chart_mem_maximalAtlas b)).mono (fun x hx => ⟨hx.1, hx.2.2⟩)
  · intro x hx u
    set p := (𝒜.chart a).symm x with hpdef
    have hpa : p ∈ (𝒜.chart a).source := (𝒜.chart a).map_target hx.1
    have hpb : p ∈ (𝒜'.chart b).source := hx.2.2
    have hxp : 𝒜.chart a p = x := (𝒜.chart a).right_inv hx.1
    obtain ⟨v, hv⟩ := exists_mfderiv_chart_eq (𝒜.chart_mem_maximalAtlas a) hpa ((G.frame a) x u)
    have h1 : ((G'.frame b).coframe (𝒜.mapInCoords 𝒜' id a b x) ∘L fderiv ℝ (𝒜.mapInCoords 𝒜' id a b) x ∘L G.frame a x) u =
        (G'.frame b).coframe (𝒜'.chart b p) (mfderiv (𝓡 4) (𝓡 4) (𝒜'.chart b) p v) := by
      rw [mfderiv_chart_eq_fderiv_comp_symm (𝒜.chart_mem_maximalAtlas a) (𝒜'.chart_mem_maximalAtlas b) hpa hpb, hv, hxp]; rfl
    have h2 : ⟪((G'.frame b).coframe (𝒜.mapInCoords 𝒜' id a b x) ∘L fderiv ℝ (𝒜.mapInCoords 𝒜' id a b) x ∘L G.frame a x) u,
        ((G'.frame b).coframe (𝒜.mapInCoords 𝒜' id a b x) ∘L fderiv ℝ (𝒜.mapInCoords 𝒜' id a b) x ∘L G.frame a x) u⟫ = ⟪u, u⟫ := by
      rw [h1, ← metricInner_eq_inner_coframe G' b hpb, ← hip, metricInner_eq_inner_coframe G a hpa, hv, hxp,
        (G.frame_isSmoothOn a).coframe_apply_frame hx.1]
    rw [norm_eq_sqrt_real_inner, h2, ← norm_eq_sqrt_real_inner]
  · intro x hx
    ext1 u
    simp only [ContinuousLinearMap.comp_apply]
    rw [(G'.frame_isSmoothOn b).frame_apply_coframe (hmaps hx)]

end MetricAtlasIndependence
end MonopoleEquations
