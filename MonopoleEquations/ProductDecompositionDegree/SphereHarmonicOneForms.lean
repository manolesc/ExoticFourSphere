import MonopoleEquations.ProductDecompositionDegree.InterpolationPathProperties
import MonopoleEquations.BundlePairOrientation.OrientationSignProperties
open scoped Topology RealInnerProductSpace ContDiff Manifold
noncomputable section
namespace MonopoleEquations
namespace SphereHarmonicOneForms

theorem directionalDeriv_congr_of_eventuallyEq (e : Frame) (i : Fin 4) {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {f g : RealFourSpace → W} {x : RealFourSpace} (h : f =ᶠ[𝓝 x] g) : e.directionalDeriv i f x = e.directionalDeriv i g x := by
  unfold Frame.directionalDeriv; rw [h.fderiv_eq]

theorem covariantDeriv_congr_of_eventuallyEq (e : Frame) {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (Γ : Connection W) {f g : RealFourSpace → W} {x : RealFourSpace} (h : f =ᶠ[𝓝 x] g) : covariantDeriv e Γ f x = covariantDeriv e Γ g x := by
  unfold covariantDeriv covariantDerivAlong
  simp only [directionalDeriv_congr_of_eventuallyEq e _ h, h.eq_of_nhds]

theorem divergence_congr_of_eventuallyEq (e : Frame) {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (Γ : Connection W) {f g : RealFourSpace → CotangentTensor W} {x : RealFourSpace} (h : f =ᶠ[𝓝 x] g) : divergence e Γ f x = divergence e Γ g x := by
  unfold divergence; rw [covariantDeriv_congr_of_eventuallyEq e _ h]

theorem integral_zero {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [MeasurableSpace X] {𝒜 : FiniteAtlas X}
    {G : OrthonormalFrameMetric 𝒜} (hM : G.IntegralProperties) : G.integral (fun _ _ => 0) = 0 := by
  have := hM.integral_const_mul 0 (fun _ _ => (0 : ℝ))
  simpa using this

theorem antisymmetrize_swap (F : CotangentTensor (CotangentTensor ℝ)) (i j : Fin 4) : antisymmetrize ℝ F j i = -antisymmetrize ℝ F i j := by
  simp [antisymmetrize, cotangentTensorEntry]

theorem eq_zero_of_selfDualPart_antiSelfDualPart (hFA : TwoFormDecomposition) (F : CotangentTensor (CotangentTensor ℝ)) (hF : ∀ i j, F j i = -F i j)
    (hP : selfDualComponents ℝ F = 0) (hM : antiSelfDualComponents ℝ F = 0) : F = 0 := by
  have := (hFA.eq_selfDual_add_antiSelfDual_of_skew F hF).1
  rw [this, hP, hM]; simp

section
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X} {r s : ℕ} {V : Type}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {P : QuaternionicRepresentation r s V}
  {B : LiftedPrincipalBundle P 𝒜}

theorem compatibleMetric_noHarmonicOneForms [Fact HasSmoothSectionCalculus] [Fact HasMetricConnectionCalculus] [Fact IntegralPropertiesHold] [Fact IntegrationByPartsIdentities] [Fact AtlasPropertiesHold] [Fact HasAssociatedBundleCocycles]
    [Fact HasEquivariantBundleMaps] [Fact TwoFormDecomposition] [Fact CodiffSelfDualIdentities] [Fact SphereClosedFormsExact] [Fact ExactFormSelfDualIntegralEq]
    (M : CompatibleMetric B) (hP : P.IsQuaternionicUnitary) (hTC : Nonempty (InversionChartPair X)) : M.NoHarmonicOneForms := by
  intro u hus0 hu
  have hU : ∀ a, IsOpen (𝒜.chartTarget a) := fun a => (M.frame_isSmoothOn a).isOpen
  have hA := (Fact.out (p := HasSmoothSectionCalculus)) M.frameGeometry (TransitionCocycle.trivial 𝒜 ℝ) (TransitionCocycle.trivial 𝒜 ℝ)
  have htv : (TransitionCocycle.trivial 𝒜 ℝ).IsOrthogonalCocycle := hA.trivial_isOrthogonalCocycle
  have hT1v : ((TransitionCocycle.trivial 𝒜 ℝ).cotangentTensor M.frameGeometry).IsOrthogonalCocycle := hA.cotangentTensor_isOrthogonalCocycle htv
  have hA1 := (Fact.out (p := HasSmoothSectionCalculus)) M.frameGeometry ((TransitionCocycle.trivial 𝒜 ℝ).cotangentTensor M.frameGeometry) ((TransitionCocycle.trivial 𝒜 ℝ).cotangentTensor M.frameGeometry)
  have hMA : M.frameGeometry.IntegralProperties := (Fact.out (p := IntegralPropertiesHold)) M.frameGeometry
  have hFA : TwoFormDecomposition := Fact.out
  have hconn0 : (TransitionCocycle.trivial 𝒜 ℝ).IsMetricConnection M.frameGeometry 0 := ((Fact.out (p := HasMetricConnectionCalculus)) M.frameGeometry).2.1
  have hus : ((TransitionCocycle.trivial 𝒜 ℝ).cotangentTensor M.frameGeometry).IsSmoothSection u := hus0
  have hk : ∀ a, ∀ x ∈ 𝒜.chartTarget a, divergence (M.frame a) 0 (u a) x = 0 ∧
      selfDualComponents ℝ (antisymmetrize ℝ (covariantDeriv (M.frame a) (Connection.cotangentTensor 0 (M.frame a)) (u a) x)) = 0 := by
    intro a x hx
    have h0 := hu a x hx
    obtain ⟨e1, e2, -, -⟩ := (Fact.out (p := CodiffSelfDualIdentities)).firstOrderOperator_eq_divergence_antisymmetrize (M.frame a) (0 : Connection ℝ) (u a) x
    rw [h0] at e1 e2
    exact ⟨by simpa using e1.symm, by simpa using e2.symm⟩
  have hEI := (Fact.out (p := ExactFormSelfDualIntegralEq)) M u hP hus
  have hL : M.frameGeometry.integral (fun a x => ‖selfDualComponents ℝ (antisymmetrize ℝ (covariantDeriv (M.frame a) (Connection.cotangentTensor 0 (M.frame a)) (u a) x))‖ ^ 2)
      = 0 := by
    rw [hMA.integral_congr (g := fun _ _ => 0) (fun a x hx => by simp [(hk a x hx).2])]
    exact integral_zero hMA
  have hcov : (((TransitionCocycle.trivial 𝒜 ℝ).cotangentTensor M.frameGeometry).cotangentTensor M.frameGeometry).IsSmoothSection
      (fun a => covariantDeriv (M.frame a) (Connection.cotangentTensor 0 (M.frame a)) (u a)) :=
    ((Fact.out (p := HasMetricConnectionCalculus)) M.frameGeometry).2.2 ((TransitionCocycle.trivial 𝒜 ℝ).cotangentTensor M.frameGeometry) (fun a => Connection.cotangentTensor 0 (M.frame a))
      (TransitionCocycle.trivial 𝒜 ℝ) 0 hT1v (((Fact.out (p := HasMetricConnectionCalculus)) M.frameGeometry).2.2 (TransitionCocycle.trivial 𝒜 ℝ) 0 (TransitionCocycle.trivial 𝒜 ℝ) 0
        htv hconn0).cotangentTensor_isMetricConnection |>.isSmoothSection_covariantDeriv hus
  have hH : M.HasConstantBundleMaps (TransitionCocycle.trivial 𝒜 ℝ) := (Fact.out (p := HasEquivariantBundleMaps)) M (TransitionCocycle.trivial 𝒜 ℝ) hP htv
  have hBA : B.HasOrthogonalAssociatedCocycles (TransitionCocycle.trivial 𝒜 ℝ) := (Fact.out (p := HasAssociatedBundleCocycles)) _ hP
  have hsdMs : (B.antiSelfDualCocycle (TransitionCocycle.trivial 𝒜 ℝ)).IsSmoothSection
      (fun a x => (antiSelfDualComponents ℝ ∘L antisymmetrize ℝ) (covariantDeriv (M.frame a) (Connection.cotangentTensor 0 (M.frame a)) (u a) x)) :=
    ((Fact.out (p := HasSmoothSectionCalculus)) M.frameGeometry (((TransitionCocycle.trivial 𝒜 ℝ).cotangentTensor M.frameGeometry).cotangentTensor M.frameGeometry) (B.antiSelfDualCocycle (TransitionCocycle.trivial 𝒜 ℝ))).isSmoothSection_map
      hH.antiSelfDualPart_isConstantBundleMap hcov
  have hcf : 𝒜.IsContinuous (fun a x => ‖antiSelfDualComponents ℝ (antisymmetrize ℝ (covariantDeriv (M.frame a) (Connection.cotangentTensor 0 (M.frame a)) (u a) x))‖ ^ 2) :=
    (((Fact.out (p := HasSmoothSectionCalculus)) M.frameGeometry (B.antiSelfDualCocycle (TransitionCocycle.trivial 𝒜 ℝ)) (B.antiSelfDualCocycle (TransitionCocycle.trivial 𝒜 ℝ))).isSmooth_norm_sq
      (hBA.antiSelfDualCocycle_isOrthogonalCocycle htv) hsdMs).2.1
  have hz0 := hMA.eq_zero_of_integral_nonpos hcf (fun a x _ => by positivity) (by rw [← hEI, hL])
  have halt : ∀ a, ∀ x ∈ 𝒜.chartTarget a, antisymmetrize ℝ (covariantDeriv (M.frame a) (Connection.cotangentTensor 0 (M.frame a)) (u a) x) = 0 := by
    intro a x hx
    refine eq_zero_of_selfDualPart_antiSelfDualPart hFA _ (antisymmetrize_swap _) (hk a x hx).2 ?_
    simpa using hz0 a x hx
  obtain ⟨f, hf, hfu⟩ := ((Fact.out (p := SphereClosedFormsExact)) M.frameGeometry hTC).2 u hus halt
  have hAt : 𝒜.IsAdmissible := (Fact.out (p := AtlasPropertiesHold)) 𝒜
  have hfs : (TransitionCocycle.trivial 𝒜 ℝ).IsSmoothSection (𝒜.localize f) := hA.trivial_isSmoothSection_iff.2 ⟨hAt.isSmooth_localize hf, hAt.isCompatible_localize f⟩
  have hibp₀ := ((Fact.out (p := IntegrationByPartsIdentities)) M.frameGeometry (TransitionCocycle.trivial 𝒜 ℝ) 0 htv hconn0).2.1 (𝒜.localize f) (𝒜.localize f) hfs hfs
  have hlap : ∀ a, ∀ x ∈ 𝒜.chartTarget a, divCovariantDeriv (M.frame a) 0 (𝒜.localize f a) x = 0 := by
    intro a x hx
    unfold divCovariantDeriv
    have hE : Set.EqOn (covariantDeriv (M.frame a) 0 (𝒜.localize f a)) (u a) (𝒜.chartTarget a) := hfu a
    rw [divergence_congr_of_eventuallyEq _ _ (hE.eventuallyEq_of_mem ((hU a).mem_nhds hx))]
    exact (hk a x hx).1
  have h1 : M.frameGeometry.integral (fun a x =>
      ⟪divCovariantDeriv (M.frameGeometry.frame a) ((0 : Fin 𝒜.numCharts → Connection ℝ) a) (𝒜.localize f a) x, 𝒜.localize f a x⟫) = 0 := by
    rw [hMA.integral_congr (g := fun _ _ => 0) (fun a x hx => by
      simp only [Pi.zero_apply]; rw [show M.frameGeometry.frame a = M.frame a from rfl, hlap a x hx]; simp)]
    exact integral_zero hMA
  have h2 : M.frameGeometry.integral (fun a x => ⟪u a x, u a x⟫) = 0 := by
    rw [hMA.integral_congr (g := fun a x => ⟪covariantDeriv (M.frameGeometry.frame a) ((0 : Fin 𝒜.numCharts → Connection ℝ) a) (𝒜.localize f a) x,
      covariantDeriv (M.frameGeometry.frame a) ((0 : Fin 𝒜.numCharts → Connection ℝ) a) (𝒜.localize f a) x⟫) (fun a x hx => by
        have := hfu a x hx
        simp only [Pi.zero_apply, show M.frameGeometry.frame a = M.frame a from rfl] at this ⊢
        rw [this])]
    linarith
  have hcfu : 𝒜.IsContinuous fun a x => ⟪u a x, u a x⟫ := (hA1.isSmooth_inner hT1v hus hus).1
  have hz := hMA.eq_zero_of_integral_nonpos hcfu (fun a x _ => real_inner_self_nonneg) h2.le
  intro a x hx
  simpa using hz a x hx
end

end SphereHarmonicOneForms

open SphereHarmonicOneForms in
theorem quaternionicLineFirstCohomologyVanishes_holds [Fact HasSmoothSectionCalculus] [Fact HasMetricConnectionCalculus] [Fact IntegralPropertiesHold] [Fact IntegrationByPartsIdentities] [Fact AtlasPropertiesHold]
    [Fact HasAssociatedBundleCocycles] [Fact HasEquivariantBundleMaps] [Fact TwoFormDecomposition] [Fact CodiffSelfDualIdentities] [Fact SphereClosedFormsExact]
    [Fact ExactFormSelfDualIntegralEq] : QuaternionicLineFirstCohomologyVanishes := by
  intro X _ _ _ _ _ _ _ 𝒜 r s V _ _ _ P B M hP hTC
  exact compatibleMetric_noHarmonicOneForms M hP hTC

instance instFactQuaternionicLineFirstCohomologyVanishes
    [Fact HasSmoothSectionCalculus] [Fact HasMetricConnectionCalculus] [Fact IntegralPropertiesHold] [Fact IntegrationByPartsIdentities] [Fact AtlasPropertiesHold]
    [Fact HasAssociatedBundleCocycles] [Fact HasEquivariantBundleMaps] [Fact TwoFormDecomposition] [Fact CodiffSelfDualIdentities] [Fact SphereClosedFormsExact]
    [Fact ExactFormSelfDualIntegralEq] : Fact QuaternionicLineFirstCohomologyVanishes := ⟨quaternionicLineFirstCohomologyVanishes_holds⟩

end MonopoleEquations
