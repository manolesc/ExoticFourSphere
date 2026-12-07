import MonopoleEquations.NeckMetricEstimates.ChartAndCurvatureHypotheses
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open Set Filter
noncomputable section
namespace MonopoleEquations
namespace AdaptedLocalIsometryRegularity

theorem comp_inverse_of_isInvertible {f : RealFourSpace →L[ℝ] RealFourSpace} (hf : f.IsInvertible) :
    f ∘L f.inverse = ContinuousLinearMap.id ℝ RealFourSpace := by
  rcases hf with ⟨A, rfl⟩; ext v; simp

theorem inverse_apply_self_of_isInvertible {f : RealFourSpace →L[ℝ] RealFourSpace} (hf : f.IsInvertible) (v : RealFourSpace) : f.inverse (f v) = v := by
  rcases hf with ⟨A, rfl⟩; simp

variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {ι : Type}

theorem continuousOn_parametrization (F : LocalFrameSystem X ι) (i : ι) : ContinuousOn (F.parametrization i) (F.domain i) :=
  fun y hy => (F.isLocalDiffeomorphAt i y hy).contMDiffAt.continuousAt.continuousWithinAt

theorem continuousOn_of_isAdaptedLocalIsometry (F : LocalFrameSystem X ι) (Ω : Set X) (s : ℝ) {W : Set RealFourSpace} {ψ : RealFourSpace → X} {e : Frame}
    (h : F.IsAdaptedLocalIsometry Ω s W ψ e) : ContinuousOn ψ W := by
  intro u hu
  obtain ⟨i, v, hv, φ, hφu, hsm, hπ, -⟩ := h.2 u hu
  have h1 : ContinuousAt φ u := hsm.self_of_nhds.continuousAt
  have h2 : ContinuousAt (F.parametrization i) (φ u) := by
    rw [hφu]; exact (F.isLocalDiffeomorphAt i v hv).contMDiffAt.continuousAt
  exact ((h2.comp h1).congr hπ).continuousWithinAt

theorem contDiffAt_chart_comp_of_isAdaptedLocalIsometry [Fact OrthogonalComplexStructureFacts] (F : LocalFrameSystem X ι) (Ω : Set X) {𝒜 : FiniteAtlas X} (G : OrthonormalFrameMetric 𝒜) (s : ℝ)
    (hF : ∀ i, ∃ O, G.IsLocalIsometry Ω (F.domain i) (F.parametrization i) (F.frame i s) O) {W : Set RealFourSpace} {ψ : RealFourSpace → X} {e : Frame}
    (h : F.IsAdaptedLocalIsometry Ω s W ψ e) (b : Fin 𝒜.numCharts) {u : RealFourSpace} (hu : u ∈ W) (hb : ψ u ∈ (𝒜.chart b).source) :
    ContDiffAt ℝ ∞ (𝒜.chart b ∘ ψ) u ∧ IsOrientedOrthogonalNormalizingIf (frameChangeDerivative e (G.frame b) (𝒜.chart b ∘ ψ) u) (ψ u ∈ Ω) := by
  obtain ⟨i, v, hv, φ, rfl, hsm, hπ, hlin⟩ := h.2 u hu
  obtain ⟨Oi, hL⟩ := hF i
  have hψu : F.parametrization i (φ u) = ψ u := hπ.eq_of_nhds
  have hSi : IsOpen (F.domain i ∩ F.parametrization i ⁻¹' (𝒜.chart b).source) :=
    (continuousOn_parametrization F i).isOpen_inter_preimage (F.isOpen_domain i) (𝒜.chart b).open_source
  have hvS : φ u ∈ F.domain i ∩ F.parametrization i ⁻¹' (𝒜.chart b).source := ⟨hv, by simp only [mem_preimage, hψu, hb]⟩
  have hI := hL.isLocalIsometry_chart b
  have hA : ContDiffAt ℝ ∞ (𝒜.chart b ∘ F.parametrization i) (φ u) := (hI.contDiffOn _ hvS).contDiffAt (hSi.mem_nhds hvS)
  have hD : ContDiffAt ℝ ∞ φ u := hsm.self_of_nhds
  have heq : 𝒜.chart b ∘ ψ =ᶠ[𝓝 u] (𝒜.chart b ∘ F.parametrization i) ∘ φ := by
    filter_upwards [hπ] with y hy
    simp only [Function.comp_apply] at hy ⊢; rw [hy]
  have hsmooth : ContDiffAt ℝ ∞ (𝒜.chart b ∘ ψ) u := (hA.comp u hD).congr_of_eventuallyEq heq
  refine ⟨hsmooth, ?_⟩
  have hfd : fderiv ℝ (𝒜.chart b ∘ ψ) u = fderiv ℝ (𝒜.chart b ∘ F.parametrization i) (φ u) ∘L fderiv ℝ φ u := by
    rw [heq.fderiv_eq, fderiv_comp u (hA.differentiableAt (by simp)) (hD.differentiableAt (by simp))]
  have heqI := hI.fderiv_comp_frame_eq (φ u) hvS
  have hinvI : (F.frame i s (φ u)).IsInvertible := F.frame_isInvertible i s _ hv
  have hbt : (𝒜.chart b ∘ F.parametrization i) (φ u) = (𝒜.chart b ∘ ψ) u := by simp only [Function.comp_apply, hψu]
  have hinvG : (G.frame b ((𝒜.chart b ∘ ψ) u)).IsInvertible := (G.frame_isSmoothOn b).isInvertible _ ((𝒜.chart b).map_source hb)
  have hA2 : fderiv ℝ (𝒜.chart b ∘ F.parametrization i) (φ u) =
      G.frame b ((𝒜.chart b ∘ ψ) u) ∘L Oi b (φ u) ∘L (F.frame i s).coframe (φ u) := by
    rw [← hbt, ← ContinuousLinearMap.comp_assoc, ← heqI, ContinuousLinearMap.comp_assoc, Frame.coframe,
      comp_inverse_of_isInvertible hinvI, ContinuousLinearMap.comp_id]
  have hkey : frameChangeDerivative e (G.frame b) (𝒜.chart b ∘ ψ) u = Oi b (φ u) ∘L frameChangeDerivative e (F.frame i s) φ u := by
    ext1 w
    simp only [frameChangeDerivative, hfd, hA2, ContinuousLinearMap.comp_apply]
    rw [Frame.coframe, inverse_apply_self_of_isInvertible hinvG]
  have hLi : IsOrientedOrthogonalNormalizingIf (Oi b (φ u)) (ψ u ∈ Ω) :=
    ⟨hI.norm_frameChange_apply _ hvS, hL.det_pos b _ hvS, fun hΩ => hL.normalizesComplexStructure b _ ⟨hv, by simp only [mem_preimage, mem_inter_iff, hψu]; exact ⟨hb, hΩ⟩⟩⟩
  rw [hkey]; exact (Fact.out : OrthogonalComplexStructureFacts).isOrientedOrthogonalNormalizingIf_comp hLi (hlin s)

end AdaptedLocalIsometryRegularity
open AdaptedLocalIsometryRegularity

theorem adaptedIsLocalIsometry [Fact OrthogonalComplexStructureFacts] : AdaptedIsLocalIsometry := by
  intro X _ _ _ _ _ ι F Ω 𝒜 G s hF W ψ e h
  have hk : ∀ b u, u ∈ W ∩ ψ ⁻¹' (𝒜.chart b).source →
      ContDiffAt ℝ ∞ (𝒜.chart b ∘ ψ) u ∧ IsOrientedOrthogonalNormalizingIf (frameChangeDerivative e (G.frame b) (𝒜.chart b ∘ ψ) u) (ψ u ∈ Ω) :=
    fun b u hu => contDiffAt_chart_comp_of_isAdaptedLocalIsometry F Ω G s hF h b hu.1 hu.2
  have hcont := continuousOn_of_isAdaptedLocalIsometry F Ω s h
  refine ⟨fun b x => frameChangeDerivative e (G.frame b) (𝒜.chart b ∘ ψ) x,
    ⟨hcont, h.1, fun b => ?_, fun b x hx => (hk b x hx).2.2.1,
      fun b x hx => (hk b x ⟨hx.1, hx.2.1⟩).2.2.2 hx.2.2⟩⟩
  have hS : IsOpen (W ∩ ψ ⁻¹' (𝒜.chart b).source) :=
    hcont.isOpen_inter_preimage h.1.isOpen (𝒜.chart b).open_source
  exact
    { source_smoothOn := ⟨hS, h.1.contDiffOn.mono inter_subset_left, fun x hx => h.1.isInvertible x hx.1⟩
      target_smoothOn := G.frame_isSmoothOn b
      contDiffOn := fun x hx => (hk b x hx).1.contDiffWithinAt
      mapsTo := fun x hx => (𝒜.chart b).map_source hx.2
      norm_frameChange_apply := fun x hx => (hk b x hx).2.1
      fderiv_comp_frame_eq := fun x hx => by
        have hinv : (G.frame b ((𝒜.chart b ∘ ψ) x)).IsInvertible := (G.frame_isSmoothOn b).isInvertible _ ((𝒜.chart b).map_source hx.2)
        show _ = G.frame b ((𝒜.chart b ∘ ψ) x) ∘L ((G.frame b).coframe ((𝒜.chart b ∘ ψ) x) ∘L fderiv ℝ (𝒜.chart b ∘ ψ) x ∘L e x)
        rw [← ContinuousLinearMap.comp_assoc, Frame.coframe, comp_inverse_of_isInvertible hinv, ContinuousLinearMap.id_comp] }

instance instFactAdjointLocality [Fact OrthogonalComplexStructureFacts] : Fact AdaptedIsLocalIsometry := ⟨adaptedIsLocalIsometry⟩

end MonopoleEquations
