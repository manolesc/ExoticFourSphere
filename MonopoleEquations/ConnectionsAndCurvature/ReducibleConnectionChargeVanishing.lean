import MonopoleEquations.ConnectionsAndCurvature.ReducibleConnectionChargeDensity
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory
noncomputable section
namespace MonopoleEquations
namespace ReducibleConnectionCharge
variable {r s : ℕ}

theorem contDiffOn_innerTwoForm {U : Set RealFourSpace} {F : RealFourSpace → CotangentTensor (CotangentTensor (InfinitesimalGaugeAlgebra r s))} {η : RealFourSpace → InfinitesimalGaugeAlgebra r s} (c : ℝ)
    (hF : ContDiffOn ℝ ∞ F U) (hη : ContDiffOn ℝ ∞ η U) :
    ContDiffOn ℝ ∞ (fun y => innerTwoForm c (F y) (η y)) U := by
  refine contDiffOn_toLp fun i => contDiffOn_toLp fun j => contDiffOn_const.mul ?_
  exact ((contDiffOn_piLp_iff.1 ((contDiffOn_piLp_iff.1 hF) i)) j).inner ℝ hη

theorem covariantDeriv_innerTwoForm {e : Frame} {U : Set RealFourSpace} {Γ : Connection (InfinitesimalGaugeAlgebra r s)} (he : e.IsSmoothOn U)
    (hΓ : Γ.IsMetricOn U) {x : RealFourSpace} (hx : x ∈ U) {F : RealFourSpace → CotangentTensor (CotangentTensor (InfinitesimalGaugeAlgebra r s))} {η : RealFourSpace → InfinitesimalGaugeAlgebra r s}
    (c : ℝ) (hF : ContDiffOn ℝ ∞ F U) (hη : ContDiffOn ℝ ∞ η U) (i j k : Fin 4) :
    covariantDeriv e ((Connection.cotangentTensor 0 e).cotangentTensor e) (fun y => innerTwoForm c (F y) (η y)) x i j k =
      c * ⟪covariantDeriv e ((Γ.cotangentTensor e).cotangentTensor e) F x i j k, η x⟫ + c * ⟪F x j k, covariantDerivAlong e Γ i η x⟫ := by
  have hFj : ∀ j, ContDiffOn ℝ ∞ (fun y => F y j) U := fun j => (contDiffOn_piLp_iff.1 hF) j
  have hFjk : ∀ j k, ContDiffOn ℝ ∞ (fun y => F y j k) U := fun j k => (contDiffOn_piLp_iff.1 (hFj j)) k
  have hω := contDiffOn_innerTwoForm c hF hη
  have hωj : ∀ j, ContDiffOn ℝ ∞ (fun y => innerTwoForm c (F y) (η y) j) U :=
    fun j => (contDiffOn_piLp_iff.1 hω) j
  rw [covariantDeriv_apply, covariantDerivAlong_cotangentTensor_apply (he.differentiableAt hω hx), covariantDeriv_apply, covariantDerivAlong_cotangentTensor_apply (he.differentiableAt hF hx)]
  simp only [PiLp.sub_apply]
  rw [covariantDerivAlong_cotangentTensor_apply (he.differentiableAt (hωj j) hx), covariantDerivAlong_cotangentTensor_apply (he.differentiableAt (hFj j) hx)]
  have h0 : covariantDerivAlong e (0 : Connection ℝ) i (fun y => innerTwoForm c (F y) (η y) j k) x =
      c * (⟪covariantDerivAlong e Γ i (fun y => F y j k) x, η x⟫ + ⟪F x j k, covariantDerivAlong e Γ i η x⟫) := by
    simp only [covariantDerivAlong, Pi.zero_apply, ContinuousLinearMap.zero_apply, add_zero, innerTwoForm_apply]
    rw [show (fun y => c * ⟪F y j k, η y⟫) = fun y => c • ⟪F y j k, η y⟫ from rfl,
      Frame.directionalDeriv_const_smul, directionalDeriv_inner_of_isMetricOn hΓ hx (he.differentiableAt (hFjk j k) hx) (he.differentiableAt hη hx)]
    rfl
  have hs : (fun y => innerTwoForm c (F y) (η y) j k) = fun y => (fun y => innerTwoForm c (F y) (η y) j) y k := rfl
  simp only [PiLp.sub_apply, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul,
    innerTwoForm_apply, inner_sub_left, sum_inner, inner_smul_left, RCLike.conj_to_real] at h0 ⊢
  rw [h0]
  simp only [Finset.mul_sum, mul_sub, mul_add]
  ring_nf


section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [T2Space X] [CompactSpace X]
  [IsManifold (𝓡 4) ∞ X] {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜}

theorem isClosedTwoForm_innerTwoForm_of_parallel [Fact GaugeConnectionIdentities] [Fact HasSmoothOperations] [Fact FieldStrengthIdentities] (M : CompatibleMetric B)
    {A : Fin 𝒜.numCharts → GaugePotential r s} (hP : P.IsQuaternionicUnitary) (hA : M.IsConnection A) {η : 𝒜.LocalFamily (InfinitesimalGaugeAlgebra r s)}
    (hη : B.adjointCocycle.IsSmoothSection η) (hpar : ∀ a, ∀ x ∈ 𝒜.chartTarget a, covariantDeriv (M.frame a) (adjointConnection (A a)) (η a) x = 0) (c : ℝ) :
    M.frameGeometry.IsClosedTwoForm (fun a x => innerTwoForm c (fieldStrength (M.frame a) (A a) x) (η a x)) := by
  have hGC := fun a => (Fact.out (p := GaugeConnectionIdentities)).adjointConnection_isMetricOn_and_curvature (M.frame_isSmoothOn a) (hA.smooth a)
  refine ⟨⟨fun a => contDiffOn_innerTwoForm c (hGC a).2.1 (hη.1 a), fun a b x hx => ?_⟩, fun a x _ i j => ?_,
    fun a x hx i j k => ?_⟩
  · have hF := (((Fact.out (p := HasSmoothOperations)) M (fun _ => 0) hP).isSmoothSection_fieldStrength hA).2 a b x hx
    have hηs := hη.2 a b x hx
    have hk : SpinGaugeMonoid.gaugePart (B.liftedTransition a b) x ∈ unitary (GaugeAmbientAlgebra r s) := snd_snd_mem_unitary (B.liftedTransition_mem_unitary a b x hx)
    simp only at hF hηs ⊢
    rw [hF, hηs]
    simp only [TransitionCocycle.cotangentTensor, TransitionCocycle.trivial, LiftedPrincipalBundle.adjointCocycle]
    refine PiLp.ext fun i => PiLp.ext fun j => ?_
    simp only [innerTwoForm_apply, cotangentTensorMap_apply, sum_inner, inner_smul_left, RCLike.conj_to_real,
      InfinitesimalGaugeAlgebra.inner_adjointAction_adjointAction_of_mem_unitary hk, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul,
      Finset.mul_sum, ContinuousLinearMap.one_apply]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    ring
  · simp [innerTwoForm_apply, (hGC a).2.2.2.1 x i j, inner_neg_left]
  · have h0 : ∀ i, covariantDerivAlong (M.frame a) (adjointConnection (A a)) i (η a) x = 0 := fun i => by
      have := congrArg (fun w : CotangentTensor (InfinitesimalGaugeAlgebra r s) => w i) (hpar a x hx)
      simpa using this
    have hb := (Fact.out (p := FieldStrengthIdentities)).covariantDeriv_fieldStrength_cyclic (M.frame_isSmoothOn a) (hA.smooth a) x hx i j k
    show covariantDeriv (M.frame a) ((Connection.cotangentTensor 0 (M.frame a)).cotangentTensor (M.frame a))
        (fun y => innerTwoForm c (fieldStrength (M.frame a) (A a) y) (η a y)) x i j k +
      covariantDeriv (M.frame a) ((Connection.cotangentTensor 0 (M.frame a)).cotangentTensor (M.frame a))
        (fun y => innerTwoForm c (fieldStrength (M.frame a) (A a) y) (η a y)) x j k i +
      covariantDeriv (M.frame a) ((Connection.cotangentTensor 0 (M.frame a)).cotangentTensor (M.frame a))
        (fun y => innerTwoForm c (fieldStrength (M.frame a) (A a) y) (η a y)) x k i j = 0
    rw [covariantDeriv_innerTwoForm (M.frame_isSmoothOn a) (hGC a).1 hx c (hGC a).2.1 (hη.1 a),
      covariantDeriv_innerTwoForm (M.frame_isSmoothOn a) (hGC a).1 hx c (hGC a).2.1 (hη.1 a),
      covariantDeriv_innerTwoForm (M.frame_isSmoothOn a) (hGC a).1 hx c (hGC a).2.1 (hη.1 a), h0, h0, h0]
    simp only [inner_zero_right, mul_zero, add_zero]
    rw [← mul_add, ← mul_add, ← inner_add_left, ← inner_add_left, hb, inner_zero_left, mul_zero]

theorem topologicalCharge_eq_zero_of_isClosedTwoForm [MeasurableSpace X] [BorelSpace X] [Fact SphereClosedFormsExact] [Fact ExactFormSelfDualIntegralEq]
    [Fact IntegralPropertiesHold] [Fact HasSmoothSectionCalculus] [Fact HasMetricConnectionCalculus] [Fact HasEquivariantBundleMaps] [Fact HasAssociatedBundleCocycles] (M : CompatibleMetric B)
    {A : Fin 𝒜.numCharts → GaugePotential r s} (hP : P.IsQuaternionicUnitary) (hT : Nonempty (InversionChartPair X)) (f : GaugeFactor r s)
    {om : 𝒜.LocalFamily (CotangentTensor (CotangentTensor ℝ))} (hom : M.frameGeometry.IsClosedTwoForm om)
    (hcw : ∀ a, ∀ x ∈ 𝒜.chartTarget a, topologicalChargeDensity f (fieldStrength (M.frame a) (A a) x) =
      ‖selfDualComponents ℝ (om a x)‖ ^ 2 - ‖antiSelfDualComponents ℝ (om a x)‖ ^ 2) : M.topologicalCharge f A = 0 := by
  obtain ⟨α, hα, hdα⟩ := ((Fact.out (p := SphereClosedFormsExact)) M.frameGeometry hT).1 om hom
  have hE := (Fact.out (p := ExactFormSelfDualIntegralEq)) M α hP hα
  have hMA := (Fact.out (p := IntegralPropertiesHold)) M.frameGeometry
  have hv0 : (TransitionCocycle.trivial 𝒜 ℝ).IsOrthogonalCocycle := ((Fact.out (p := HasSmoothSectionCalculus)) M.frameGeometry (TransitionCocycle.trivial 𝒜 ℝ) (TransitionCocycle.trivial 𝒜 ℝ)).trivial_isOrthogonalCocycle
  have hc0 : (TransitionCocycle.trivial 𝒜 ℝ).IsMetricConnection M.frameGeometry 0 := ((Fact.out (p := HasMetricConnectionCalculus)) M.frameGeometry).2.1
  have hcT := (((Fact.out (p := HasMetricConnectionCalculus)) M.frameGeometry).2.2 (TransitionCocycle.trivial 𝒜 ℝ) 0 (TransitionCocycle.trivial 𝒜 ℝ) 0 hv0 hc0).cotangentTensor_isMetricConnection
  have hvT : ((TransitionCocycle.trivial 𝒜 ℝ).cotangentTensor M.frameGeometry).IsOrthogonalCocycle :=
    ((Fact.out (p := HasSmoothSectionCalculus)) M.frameGeometry (TransitionCocycle.trivial 𝒜 ℝ) (TransitionCocycle.trivial 𝒜 ℝ)).cotangentTensor_isOrthogonalCocycle hv0
  have hcov := (((Fact.out (p := HasMetricConnectionCalculus)) M.frameGeometry).2.2 ((TransitionCocycle.trivial 𝒜 ℝ).cotangentTensor M.frameGeometry)
    (fun a => (0 : Connection ℝ).cotangentTensor (M.frame a)) (TransitionCocycle.trivial 𝒜 ℝ) 0 hvT hcT).isSmoothSection_covariantDeriv hα
  have hH := (Fact.out (p := HasEquivariantBundleMaps)) M (TransitionCocycle.trivial 𝒜 ℝ) hP hv0
  have hvP : (B.selfDualCocycle (TransitionCocycle.trivial 𝒜 ℝ)).IsOrthogonalCocycle := ((Fact.out (p := HasAssociatedBundleCocycles)) (TransitionCocycle.trivial 𝒜 ℝ) hP : B.HasOrthogonalAssociatedCocycles (TransitionCocycle.trivial 𝒜 ℝ)).selfDualCocycle_isOrthogonalCocycle hv0
  have hvM : (B.antiSelfDualCocycle (TransitionCocycle.trivial 𝒜 ℝ)).IsOrthogonalCocycle := ((Fact.out (p := HasAssociatedBundleCocycles)) (TransitionCocycle.trivial 𝒜 ℝ) hP : B.HasOrthogonalAssociatedCocycles (TransitionCocycle.trivial 𝒜 ℝ)).antiSelfDualCocycle_isOrthogonalCocycle hv0
  have huP := ((Fact.out (p := HasSmoothSectionCalculus)) M.frameGeometry (((TransitionCocycle.trivial 𝒜 ℝ).cotangentTensor M.frameGeometry).cotangentTensor M.frameGeometry)
    (B.selfDualCocycle (TransitionCocycle.trivial 𝒜 ℝ))).isSmoothSection_map hH.selfDualPart_isConstantBundleMap hcov
  have huM := ((Fact.out (p := HasSmoothSectionCalculus)) M.frameGeometry (((TransitionCocycle.trivial 𝒜 ℝ).cotangentTensor M.frameGeometry).cotangentTensor M.frameGeometry)
    (B.antiSelfDualCocycle (TransitionCocycle.trivial 𝒜 ℝ))).isSmoothSection_map hH.antiSelfDualPart_isConstantBundleMap hcov
  have hfP := (((Fact.out (p := HasSmoothSectionCalculus)) M.frameGeometry (B.selfDualCocycle (TransitionCocycle.trivial 𝒜 ℝ)) (B.selfDualCocycle (TransitionCocycle.trivial 𝒜 ℝ))).isSmooth_norm_sq
    hvP huP).2.1
  have hfM := (((Fact.out (p := HasSmoothSectionCalculus)) M.frameGeometry (B.antiSelfDualCocycle (TransitionCocycle.trivial 𝒜 ℝ)) (B.antiSelfDualCocycle (TransitionCocycle.trivial 𝒜 ℝ))).isSmooth_norm_sq
    hvM huM).2.1
  have key : M.frameGeometry.integral (fun a x => topologicalChargeDensity f (fieldStrength (M.frame a) (A a) x)) = 0 := by
    rw [hMA.integral_congr (g := fun a x =>
      ‖(selfDualComponents ℝ ∘L antisymmetrize ℝ) (covariantDeriv (M.frame a) ((0 : Connection ℝ).cotangentTensor (M.frame a)) (α a) x)‖ ^ 2 -
      ‖(antiSelfDualComponents ℝ ∘L antisymmetrize ℝ) (covariantDeriv (M.frame a) ((0 : Connection ℝ).cotangentTensor (M.frame a)) (α a) x)‖ ^ 2)]
    · exact (hMA.integral_sub hfP hfM).trans (sub_eq_zero.2 hE)
    · intro a x hx
      simp only [ContinuousLinearMap.comp_apply]
      rw [hcw a x hx, ← hdα a x hx]
      rfl
  rw [CompatibleMetric.topologicalCharge, key, zero_div]

end
end ReducibleConnectionCharge
end MonopoleEquations
