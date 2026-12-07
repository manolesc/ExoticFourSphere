import MonopoleEquations.ConnectionsAndCurvature.CircleFactorEmbeddingProjection
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory
noncomputable section
namespace MonopoleEquations
namespace CircleFactorFlatness
variable {r s : ℕ}

theorem factorNormSq_inr (b : Fin s) (w : SelfDualTensor (InfinitesimalGaugeAlgebra r s)) : factorNormSq (.inr b) w = ∑ m, w m (.inr b) ^ 2 := by
  simp only [factorNormSq, factorInner]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [ReducibleConnectionCharge.sum_ite_factor_inr b (fun α => w m α * w m α), sq]

theorem selfDualInclusion_inr_eq_zero {w : SelfDualTensor (InfinitesimalGaugeAlgebra r s)} {b : Fin s} (h : ∀ m, w m (.inr b) = 0) (i j : Fin 4) :
    selfDualToTwoTensor (InfinitesimalGaugeAlgebra r s) w i j (.inr b) = 0 := by
  simp [selfDualToTwoTensor, piLpCLM_apply, h]

theorem antiSelfDualInclusion_inr_eq_zero {w : SelfDualTensor (InfinitesimalGaugeAlgebra r s)} {b : Fin s} (h : ∀ m, w m (.inr b) = 0) (i j : Fin 4) :
    antiSelfDualInclusion (InfinitesimalGaugeAlgebra r s) w i j (.inr b) = 0 := by
  simp [antiSelfDualInclusion, piLpCLM_apply, h]

theorem selfDualPart_apply_of_component_eq {F : CotangentTensor (CotangentTensor ℝ)} {G : CotangentTensor (CotangentTensor (InfinitesimalGaugeAlgebra r s))} {β : GaugeAlgebraBasisIndex r s}
    (h : ∀ i j, F i j = G i j β) (m : Fin 3) : selfDualComponents ℝ F m = selfDualComponents (InfinitesimalGaugeAlgebra r s) G m β := by
  fin_cases m <;> simp [selfDualComponents, piLpCLM_apply, h]

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [T2Space X] [CompactSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {V : Type} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜}

theorem integral_eq_zero_of_forall_eq_zero [Fact IntegralPropertiesHold] (G : OrthonormalFrameMetric 𝒜) {f : 𝒜.LocalFamily ℝ} (hf : ∀ a, ∀ x ∈ 𝒜.chartTarget a, f a x = 0) :
    G.integral f = 0 := by
  have hMA := (Fact.out (p := IntegralPropertiesHold)) G
  rw [hMA.integral_congr (g := fun a x => (0 : ℝ) * f a x) (fun a x hx => by simp [hf a x hx]),
    hMA.integral_const_mul, zero_mul]

theorem fieldStrength_inr_eq_zero_of_selfDual_eq_zero [Fact SphereClosedFormsExact] [Fact ExactFormSelfDualIntegralEq] [Fact IntegralPropertiesHold] [Fact HasSmoothSectionCalculus] [Fact HasMetricConnectionCalculus]
    [Fact HasEquivariantBundleMaps] [Fact HasAssociatedBundleCocycles] [Fact GaugeConnectionIdentities] [Fact HasSmoothOperations] [Fact FieldStrengthIdentities] [Fact IntegratedEnergyIdentities]
    [Fact TwoFormDecomposition] (M : CompatibleMetric B) {A : Fin 𝒜.numCharts → GaugePotential r s} (hP : P.IsQuaternionicUnitary) (hT : Nonempty (InversionChartPair X))
    (hA : M.IsConnection A) (b : Fin s)
    (h : ∀ a, ∀ x ∈ 𝒜.chartTarget a, ∀ m, selfDualFieldStrength (M.frame a) (A a) x m (.inr b) = 0) :
    ∀ a, ∀ x ∈ 𝒜.chartTarget a, ∀ i j, fieldStrength (M.frame a) (A a) x i j (.inr b) = 0 := by
  have hlev := ReducibleConnectionCharge.topologicalCharge_inr_eq_zero M hP hT hA b
  have hE := ((Fact.out (p := IntegratedEnergyIdentities)) M (fun _ => 0) hP).2.1 A hA (.inr b)
  have hMA := (Fact.out (p := IntegralPropertiesHold)) M.frameGeometry
  have hops := (Fact.out (p := HasSmoothOperations)) M (fun _ => 0) hP
  have hP0 : M.frameGeometry.integral (fun a x => factorNormSq (.inr b) (selfDualFieldStrength (M.frame a) (A a) x)) = 0 :=
    integral_eq_zero_of_forall_eq_zero M.frameGeometry fun a x hx => by rw [factorNormSq_inr]; simp [h a x hx]
  rw [hlev, hP0, mul_zero, zero_sub] at hE
  have hM0 := hMA.eq_zero_of_integral_nonpos (hops.isContinuous_factorNormSq_of_antiSelfDual (hops.isSmoothSection_antiSelfDualFieldStrength hA) (.inr b))
    (fun a x _ => by rw [factorNormSq_inr]; positivity) (by linarith)
  intro a x hx i j
  have hfM : ∀ m, antiSelfDualFieldStrength (M.frame a) (A a) x m (.inr b) = 0 := by
    intro m
    have h1 := hM0 a x hx
    rw [factorNormSq_inr] at h1
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg _)).1 h1 m (Finset.mem_univ _)
    exact pow_eq_zero_iff two_ne_zero |>.1 h2
  have hskew := ((Fact.out (p := GaugeConnectionIdentities)).adjointConnection_isMetricOn_and_curvature (M.frame_isSmoothOn a) (hA.smooth a)).2.2.2.1 x
  have hsplit := ((Fact.out (p := TwoFormDecomposition)).eq_selfDual_add_antiSelfDual_of_skew (fieldStrength (M.frame a) (A a) x) hskew).1
  rw [hsplit, PiLp.add_apply, PiLp.add_apply, PiLp.add_apply]
  change selfDualToTwoTensor (InfinitesimalGaugeAlgebra r s) (selfDualFieldStrength (M.frame a) (A a) x) i j (.inr b) + antiSelfDualInclusion (InfinitesimalGaugeAlgebra r s) (antiSelfDualFieldStrength (M.frame a) (A a) x) i j (.inr b) = 0
  rw [selfDualInclusion_inr_eq_zero (h a x hx), antiSelfDualInclusion_inr_eq_zero hfM, add_zero]

theorem exists_smooth_deriv_eq_circleFactorProjection_sub [Fact SphereClosedFormsExact] [Fact ExactFormSelfDualIntegralEq] [Fact IntegralPropertiesHold] [Fact HasSmoothSectionCalculus] [Fact HasMetricConnectionCalculus]
    [Fact HasEquivariantBundleMaps] [Fact HasAssociatedBundleCocycles] [Fact HasSmoothOperations] [Fact TwoFormDecomposition] (M : CompatibleMetric B)
    {A A₁ : Fin 𝒜.numCharts → GaugePotential r s} (hP : P.IsQuaternionicUnitary) (hT : Nonempty (InversionChartPair X)) (hA : M.IsConnection A)
    (hA₁ : M.IsConnection A₁) (b : Fin s)
    (hfP : ∀ a, ∀ x ∈ 𝒜.chartTarget a, ∀ m, selfDualFieldStrength (M.frame a) (A₁ a) x m (.inr b) = selfDualFieldStrength (M.frame a) (A a) x m (.inr b)) :
    ∃ u : X → ℝ, ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ u ∧
      ∀ a, ∀ x ∈ 𝒜.chartTarget a, covariantDeriv (M.frame a) 0 (𝒜.localize u a) x = circleFactorProjection b (A₁ a x - A a x) := by
  have hops := (Fact.out (p := HasSmoothOperations)) M (fun _ => 0) hP
  have hMA := (Fact.out (p := IntegralPropertiesHold)) M.frameGeometry
  let w : 𝒜.LocalFamily (CotangentTensor ℝ) := fun a x => circleFactorProjection b (A₁ a x - A a x)
  have hw : ((TransitionCocycle.trivial 𝒜 ℝ).cotangentTensor M.frameGeometry).IsSmoothSection w :=
    ((Fact.out (p := HasSmoothSectionCalculus)) M.frameGeometry (B.adjointCocycle.cotangentTensor M.frameGeometry) ((TransitionCocycle.trivial 𝒜 ℝ).cotangentTensor M.frameGeometry)).isSmoothSection_map
      (isConstantBundleMap_circleFactorProjection M b) (hops.isSmoothSection_sub_of_isConnection hA hA₁)
  have hwc : ∀ a, w a = fun y => componentOneForm b (A₁ a) y - componentOneForm b (A a) y := fun a => by
    funext y; ext k; simp [w, circleFactorProjection_apply, componentOneForm]
  have hF : ∀ a, ∀ x ∈ 𝒜.chartTarget a, ∀ i j, antisymmetrize ℝ (covariantDeriv (M.frame a) (Connection.cotangentTensor 0 (M.frame a)) (w a) x) i j =
      (fieldStrength (M.frame a) (A₁ a) x - fieldStrength (M.frame a) (A a) x) i j (.inr b) := by
    intro a x hx i j
    have hdA : DifferentiableAt ℝ (A a) x := (M.frame_isSmoothOn a).differentiableAt (hA.smooth a) hx
    have hdA₁ : DifferentiableAt ℝ (A₁ a) x := (M.frame_isSmoothOn a).differentiableAt (hA₁.smooth a) hx
    have hdw : DifferentiableAt ℝ (w a) x := (M.frame_isSmoothOn a).differentiableAt (hw.1 a) hx
    rw [antisymmetrize_covariantDeriv_eq_frameExteriorDeriv hdw, hwc, frameExteriorDeriv_sub (differentiableAt_componentOneForm hdA₁ b) (differentiableAt_componentOneForm hdA b), ← fieldStrength_inr_eq_frameExteriorDeriv hdA₁,
      ← fieldStrength_inr_eq_frameExteriorDeriv hdA]
    simp
  have hdP : ∀ a, ∀ x ∈ 𝒜.chartTarget a,
      ‖selfDualComponents ℝ (antisymmetrize ℝ (covariantDeriv (M.frame a) (Connection.cotangentTensor 0 (M.frame a)) (w a) x))‖ ^ 2 = 0 := by
    intro a x hx
    have : selfDualComponents ℝ (antisymmetrize ℝ (covariantDeriv (M.frame a) (Connection.cotangentTensor 0 (M.frame a)) (w a) x)) = 0 := by
      ext m
      rw [selfDualPart_apply_of_component_eq (hF a x hx) m, map_sub]
      simp only [PiLp.sub_apply]
      have := hfP a x hx m
      simp only [selfDualFieldStrength] at this
      rw [this, sub_self]; rfl
    rw [this, norm_zero]; ring
  have hEx := (Fact.out (p := ExactFormSelfDualIntegralEq)) M w hP hw
  rw [integral_eq_zero_of_forall_eq_zero M.frameGeometry hdP] at hEx
  have hv0 : (TransitionCocycle.trivial 𝒜 ℝ).IsOrthogonalCocycle := ((Fact.out (p := HasSmoothSectionCalculus)) M.frameGeometry (TransitionCocycle.trivial 𝒜 ℝ) (TransitionCocycle.trivial 𝒜 ℝ)).trivial_isOrthogonalCocycle
  have hc0 : (TransitionCocycle.trivial 𝒜 ℝ).IsMetricConnection M.frameGeometry 0 := ((Fact.out (p := HasMetricConnectionCalculus)) M.frameGeometry).2.1
  have hcT := (((Fact.out (p := HasMetricConnectionCalculus)) M.frameGeometry).2.2 (TransitionCocycle.trivial 𝒜 ℝ) 0 (TransitionCocycle.trivial 𝒜 ℝ) 0 hv0 hc0).cotangentTensor_isMetricConnection
  have hvT : ((TransitionCocycle.trivial 𝒜 ℝ).cotangentTensor M.frameGeometry).IsOrthogonalCocycle :=
    ((Fact.out (p := HasSmoothSectionCalculus)) M.frameGeometry (TransitionCocycle.trivial 𝒜 ℝ) (TransitionCocycle.trivial 𝒜 ℝ)).cotangentTensor_isOrthogonalCocycle hv0
  have hcov := (((Fact.out (p := HasMetricConnectionCalculus)) M.frameGeometry).2.2 ((TransitionCocycle.trivial 𝒜 ℝ).cotangentTensor M.frameGeometry)
    (fun a => (0 : Connection ℝ).cotangentTensor (M.frame a)) (TransitionCocycle.trivial 𝒜 ℝ) 0 hvT hcT).isSmoothSection_covariantDeriv hw
  have hH := (Fact.out (p := HasEquivariantBundleMaps)) M (TransitionCocycle.trivial 𝒜 ℝ) hP hv0
  have hvM : (B.antiSelfDualCocycle (TransitionCocycle.trivial 𝒜 ℝ)).IsOrthogonalCocycle :=
    ((Fact.out (p := HasAssociatedBundleCocycles)) (TransitionCocycle.trivial 𝒜 ℝ) hP : B.HasOrthogonalAssociatedCocycles (TransitionCocycle.trivial 𝒜 ℝ)).antiSelfDualCocycle_isOrthogonalCocycle hv0
  have huM := ((Fact.out (p := HasSmoothSectionCalculus)) M.frameGeometry (((TransitionCocycle.trivial 𝒜 ℝ).cotangentTensor M.frameGeometry).cotangentTensor M.frameGeometry)
    (B.antiSelfDualCocycle (TransitionCocycle.trivial 𝒜 ℝ))).isSmoothSection_map hH.antiSelfDualPart_isConstantBundleMap hcov
  have hfM := (((Fact.out (p := HasSmoothSectionCalculus)) M.frameGeometry (B.antiSelfDualCocycle (TransitionCocycle.trivial 𝒜 ℝ))
    (B.antiSelfDualCocycle (TransitionCocycle.trivial 𝒜 ℝ))).isSmooth_norm_sq hvM huM).2.1
  have hM0 := hMA.eq_zero_of_integral_nonpos hfM (fun a x _ => by positivity) (le_of_eq hEx.symm)
  have hclosed : ∀ a, ∀ x ∈ 𝒜.chartTarget a, antisymmetrize ℝ (covariantDeriv (M.frame a) (Connection.cotangentTensor 0 (M.frame a)) (w a) x) = 0 := by
    intro a x hx
    have h1 : antiSelfDualComponents ℝ (antisymmetrize ℝ (covariantDeriv (M.frame a) (Connection.cotangentTensor 0 (M.frame a)) (w a) x)) = 0 := by
      have := hM0 a x hx
      simp only [ContinuousLinearMap.comp_apply] at this
      exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)
    have h2 : selfDualComponents ℝ (antisymmetrize ℝ (covariantDeriv (M.frame a) (Connection.cotangentTensor 0 (M.frame a)) (w a) x)) = 0 :=
      norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (hdP a x hx))
    have hsk : ∀ i j, antisymmetrize ℝ (covariantDeriv (M.frame a) (Connection.cotangentTensor 0 (M.frame a)) (w a) x) j i =
        -antisymmetrize ℝ (covariantDeriv (M.frame a) (Connection.cotangentTensor 0 (M.frame a)) (w a) x) i j := fun i j => by
      simp only [antisymmetrize_apply]; ring
    rw [((Fact.out (p := TwoFormDecomposition)).eq_selfDual_add_antiSelfDual_of_skew _ hsk).1, h1, h2, map_zero, map_zero, add_zero]
  obtain ⟨u, hu, hdu⟩ := ((Fact.out (p := SphereClosedFormsExact)) M.frameGeometry hT).2 w hw hclosed
  exact ⟨u, hu, hdu⟩

end
end CircleFactorFlatness
end MonopoleEquations
