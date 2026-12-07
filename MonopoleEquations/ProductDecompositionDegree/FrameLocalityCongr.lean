import MonopoleEquations.ProductDecompositionDegree.InterpolationPathProperties
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
open Filter Set MeasureTheory
noncomputable section
namespace MonopoleEquations
namespace FrameLocalityCongr

theorem directionalDeriv_congr_of_eq {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {e e' : Frame} {x : RealFourSpace}
    (h : e x = e' x) (i : Fin 4) (f : RealFourSpace → A) : e.directionalDeriv i f x = e'.directionalDeriv i f x := by
  simp only [Frame.directionalDeriv, Frame.basisVector, h]

theorem commutatorCoeff_congr_of_eventuallyEq {e e' : Frame} {x : RealFourSpace} (h : e =ᶠ[𝓝 x] e') (i j k : Fin 4) :
    e.structureCoeff i j k x = e'.structureCoeff i j k x := by
  have hv : ∀ i, e.basisVector i =ᶠ[𝓝 x] e'.basisVector i := fun i => h.mono fun y hy => by
    simp only [Frame.basisVector, hy]
  unfold Frame.structureCoeff Frame.coframe
  rw [(hv i).lieBracket_vectorField_eq (hv j), h.eq_of_nhds]

theorem connectionCoeff_congr_of_eventuallyEq {e e' : Frame} {x : RealFourSpace} (h : e =ᶠ[𝓝 x] e') (i j k : Fin 4) :
    e.connectionCoeff i j k x = e'.connectionCoeff i j k x := by
  simp only [Frame.connectionCoeff, commutatorCoeff_congr_of_eventuallyEq h]

theorem selfDualConnectionForm_congr_of_eventuallyEq {e e' : Frame} {x : RealFourSpace} (h : e =ᶠ[𝓝 x] e') (i : Fin 4) :
    e.selfDualConnectionForm x i = e'.selfDualConnectionForm x i := by
  simp only [Frame.selfDualConnectionForm, connectionCoeff_congr_of_eventuallyEq h]

theorem fieldStrength_congr_of_eventuallyEq {r s : ℕ} {e e' : Frame} {x : RealFourSpace} (h : e =ᶠ[𝓝 x] e') (A : GaugePotential r s) :
    fieldStrength e A x = fieldStrength e' A x := by
  simp only [fieldStrength, directionalDeriv_congr_of_eq h.eq_of_nhds, commutatorCoeff_congr_of_eventuallyEq h]

section
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (P : QuaternionicRepresentation r s V)

theorem chiralOperator_congr_of_eventuallyEq {e e' : Frame} {x : RealFourSpace} (h : e =ᶠ[𝓝 x] e') (A : GaugePotential r s) (Φ : RealFourSpace → V) :
    P.chiralOperator e A Φ x = P.chiralOperator e' A Φ x := by
  simp only [QuaternionicRepresentation.chiralOperator, covariantFirstOrderOperator, covariantDerivAlong, QuaternionicRepresentation.positiveSpinorConnection, directionalDeriv_congr_of_eq h.eq_of_nhds, selfDualConnectionForm_congr_of_eventuallyEq h]

theorem curvatureResidual_congr_of_eventuallyEq {e e' : Frame} {x : RealFourSpace} (h : e =ᶠ[𝓝 x] e') (t : GaugeFactor r s → ℝ) (A : GaugePotential r s)
    (Φ : RealFourSpace → V) : P.curvatureResidual t e A Φ x = P.curvatureResidual t e' A Φ x := by
  simp only [QuaternionicRepresentation.curvatureResidual, selfDualFieldStrength, fieldStrength_congr_of_eventuallyEq h]

theorem infinitesimalGaugeAction_congr_of_eq {e e' : Frame} {x : RealFourSpace} (h : e x = e' x) (A : GaugePotential r s) (Φ : RealFourSpace → V)
    (ξ : RealFourSpace → InfinitesimalGaugeAlgebra r s) : P.infinitesimalGaugeAction e A Φ ξ x = P.infinitesimalGaugeAction e' A Φ ξ x := by
  simp only [QuaternionicRepresentation.infinitesimalGaugeAction, covariantDeriv, covariantDerivAlong, directionalDeriv_congr_of_eq h]

theorem gaugeTransform_congr_frame {e e' : Frame} {x : RealFourSpace} (h : e x = e' x) (g : RealFourSpace → GaugeAmbientAlgebra r s) (A : GaugePotential r s) :
    gaugeTransform e g A x = gaugeTransform e' g A x := by
  simp only [gaugeTransform, directionalDeriv_congr_of_eq h]
end

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X}

theorem globalize_congr {α : Type} {f g : 𝒜.LocalFamily α} (h : 𝒜.EqOnTargets f g) : 𝒜.globalize f = 𝒜.globalize g := by
  funext p
  exact h (𝒜.chartIndex p) ((𝒜.chart (𝒜.chartIndex p)).map_source (𝒜.exists_mem_chart_source p).choose_spec)

theorem measure_eq_of_frame_eqOn [MeasurableSpace X] {G G' : OrthonormalFrameMetric 𝒜}
    (h : ∀ a, Set.EqOn (G.frame a) (G'.frame a) (𝒜.chartTarget a)) : G.frameVolumeMeasure = G'.frameVolumeMeasure := by
  unfold OrthonormalFrameMetric.frameVolumeMeasure
  refine Finset.sum_congr rfl fun a _ => congrArg (Measure.map _) (withDensity_congr_ae ?_)
  refine ae_restrict_of_ae_restrict_of_subset inter_subset_left ?_
  refine ae_restrict_of_forall_mem (𝒜.chart a).open_target.measurableSet fun x hx => ?_
  simp only [Frame.volumeDensity, h a hx]

theorem integral_eq_of_frame_eqOn [MeasurableSpace X] {G G' : OrthonormalFrameMetric 𝒜}
    (h : ∀ a, Set.EqOn (G.frame a) (G'.frame a) (𝒜.chartTarget a)) (f : 𝒜.LocalFamily ℝ) : G.integral f = G'.integral f := by
  unfold OrthonormalFrameMetric.integral; rw [measure_eq_of_frame_eqOn h]

theorem integral_congr [MeasurableSpace X] (G : OrthonormalFrameMetric 𝒜) {f g : 𝒜.LocalFamily ℝ} (h : 𝒜.EqOnTargets f g) :
    G.integral f = G.integral g := by
  unfold OrthonormalFrameMetric.integral; rw [globalize_congr h]

variable {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W']

theorem isFirstOrderWithSymbol_eq_of_frame_eqOn {G G' : OrthonormalFrameMetric 𝒜} (h : ∀ a, Set.EqOn (G.frame a) (G'.frame a) (𝒜.chartTarget a))
    {κ : TransitionCocycle 𝒜 W} {κ' : TransitionCocycle 𝒜 W'} (γ : Fin 4 → W →L[ℝ] W') :
    IsFirstOrderWithSymbol G (κ := κ) (κ' := κ') γ = IsFirstOrderWithSymbol G' γ := by
  funext Q
  unfold IsFirstOrderWithSymbol
  apply propext
  refine exists_congr fun Bm => and_congr Iff.rfl (forall₂_congr fun u a => forall₂_congr fun x hx => ?_)
  simp only [directionalDeriv_congr_of_eq (h a hx)]

theorem index_eq_of_frame_eqOn {G G' : OrthonormalFrameMetric 𝒜} (h : ∀ a, Set.EqOn (G.frame a) (G'.frame a) (𝒜.chartTarget a)) (C : BundlePairWithSymbol 𝒜 W W') :
    C.index G = C.index G' := by
  unfold BundlePairWithSymbol.index
  rw [isFirstOrderWithSymbol_eq_of_frame_eqOn h]
end

end FrameLocalityCongr

open FrameLocalityCongr in
theorem metricNotionsCongrOfFrameEqOn_holds : MetricNotionsCongrOfFrameEqOn := by
  intro X _ _ _ _ _ _ _ 𝒜 r s V _ _ _ P B M M' _ h
  have hev : ∀ a, ∀ x ∈ 𝒜.chartTarget a, M.frame a =ᶠ[𝓝 x] M'.frame a := fun a x hx =>
    (h a).eventuallyEq_of_mem ((𝒜.chart a).open_target.mem_nhds hx)
  have hov : ∀ a b, 𝒜.overlap a b ⊆ 𝒜.chartTarget a := fun a b x hx => hx.1
  have hpot : ∀ A, M.IsConnection A → M'.IsConnection A := fun A hA => ⟨hA.smooth, fun a b x hx => by
    rw [hA.eq_transitionPotential a b x hx]
    simp only [transitionPotential, gaugeTransform_congr_frame (h a (hov a b hx))]⟩
  have hint : ∀ f, M'.frameGeometry.integral f = M.frameGeometry.integral f := integral_eq_of_frame_eqOn fun a x hx => (h a hx).symm
  refine ⟨fun A hA => ⟨hpot A hA, fun f => ?_⟩, fun τ η c hc => ?_, fun c _ hI => ?_, hint,
    fun τ η η' c hη hc => ?_, index_eq_of_frame_eqOn (fun a x hx => (h a hx).symm) _, ?_⟩
  · unfold CompatibleMetric.topologicalCharge
    rw [hint]
    congr 1
    exact integral_congr _ fun a x hx => by simp only [fieldStrength_congr_of_eventuallyEq (hev a x hx)]
  · exact ⟨⟨hpot _ hc.isSmoothConfiguration.isConnection, hc.isSmoothConfiguration.isSmoothSection⟩, fun a => ⟨(hc.isSolutionOn a).contDiffOn_potential, (hc.isSolutionOn a).contDiffOn_section,
      fun x hx => by rw [← curvatureResidual_congr_of_eventuallyEq P (hev a x hx)]; exact (hc.isSolutionOn a).curvatureResidual_eq x hx,
      fun x hx => by rw [← chiralOperator_congr_of_eventuallyEq P (hev a x hx)]; exact (hc.isSolutionOn a).chiralOperator_eq_zero x hx⟩⟩
  · refine ⟨fun ξ hξ h0 => hI.1 ξ hξ fun a x hx => ?_, fun g hg hA hΦ => hI.2 g hg (fun a x hx => ?_) hΦ⟩
    · rw [infinitesimalGaugeAction_congr_of_eq P (h a hx)]; exact h0 a x hx
    · rw [hA a hx]; simp only [CompatibleMetric.applyGauge, gaugeTransform_congr_frame (h a hx)]
  · exact ⟨hc.isSmoothConfiguration, fun a => ⟨(hc.isSolutionOn a).contDiffOn_potential, (hc.isSolutionOn a).contDiffOn_section,
      fun x hx => ((hc.isSolutionOn a).curvatureResidual_eq x hx).trans (hη a hx), (hc.isSolutionOn a).chiralOperator_eq_zero⟩⟩
  · exact ⟨fun a b x _ => ⟨rfl, rfl⟩, ∅, fun _ _ => 1,
      fun a => ⟨contDiffOn_const, fun x _ => Submonoid.one_mem _⟩,
      fun a b x _ => by rw [one_mul, mul_one]⟩

instance instFactMetricNotionsCongrOfFrameEqOn : Fact MetricNotionsCongrOfFrameEqOn := ⟨metricNotionsCongrOfFrameEqOn_holds⟩

end MonopoleEquations
