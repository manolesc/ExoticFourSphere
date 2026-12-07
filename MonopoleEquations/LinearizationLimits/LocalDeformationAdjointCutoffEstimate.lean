import MonopoleEquations.LinearizationLimits.CutoffAdjointIntegralBounds
open scoped ContDiff Topology RealInnerProductSpace Manifold
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace CutoffAdjointEstimates
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}

omit [T2Space X] [CompactSpace X] [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ V] in
theorem covariantDerivComponent_fun_smul {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {e : Frame} {Γ : Connection W}
    {φ : RealFourSpace → ℝ} {u : RealFourSpace → W} {x : RealFourSpace} (hφ : DifferentiableAt ℝ φ x) (hu : DifferentiableAt ℝ u x)
    (i : Fin 4) : covariantDerivAlong e Γ i (fun y => φ y • u y) x = e.directionalDeriv i φ x • u x + φ x • covariantDerivAlong e Γ i u x := by
  simp only [covariantDerivAlong, Frame.directionalDeriv, fderiv_fun_smul hφ hu, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.smulRight_apply, map_smul, smul_add]
  abel

omit [MeasurableSpace X] [BorelSpace X] in
theorem localDeformationAdjoint_vanishOn_of_vanishOn [Fact AtlasPropertiesHold] [Fact DeformationOperatorLocalCalculus] (hP : P.IsQuaternionicUnitary) {B : LiftedPrincipalBundle P 𝒜} (M : CompatibleMetric B)
    (A : Fin 𝒜.numCharts → GaugePotential r s) {χ : 𝒜.LocalFamily (DeformationTargetFiber r s V)} {O : Set X} (hO : IsOpen O) (hv : 𝒜.VanishesOn O χ) :
    𝒜.VanishesOn O (M.localDeformationAdjoint A χ) := by
  intro a x hx
  have hUO : IsOpen (𝒜.chartTargetOver O a) := (finiteAtlas_isAdmissible 𝒜).isOpen_chartImage O hO a
  have hev : χ a =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [hUO.mem_nhds hx] with y hy using hv a y hy
  have hd : DifferentiableAt ℝ (χ a) x :=
    (differentiableAt_const (0 : DeformationTargetFiber r s V)).congr_of_eventuallyEq hev
  have hDA : DeformationOperatorLocalCalculus := Fact.out
  have h1 := (hDA r s V P 0 hP).2.1 (M.frame a) (A a) (χ a) x hd
  show P.adjointChiralCodiffOperator (M.frame a) (A a) (χ a) x = 0
  rw [h1]
  simp [covariantFirstOrderOperator, covariantDerivAlong, Frame.directionalDeriv, hev.fderiv_eq, hev.eq_of_nhds]

theorem norm_adjointChiralCodiffOperator_sub_smul_le [Fact DeformationOperatorLocalCalculus] (hP : P.IsQuaternionicUnitary) (e : Frame) (A : GaugePotential r s) {φ : RealFourSpace → ℝ}
    {χ : RealFourSpace → DeformationTargetFiber r s V} {x : RealFourSpace} (hφ : DifferentiableAt ℝ φ x) (hχ : DifferentiableAt ℝ χ x) :
    ‖P.adjointChiralCodiffOperator e A χ x - P.adjointChiralCodiffOperator e A (fun y => φ y • χ y) x‖ ≤
      |1 - φ x| * ‖P.adjointChiralCodiffOperator e A χ x‖ + (∑ i, ‖P.adjointDeformationSymbol i‖) * ‖covariantDeriv e (0 : Connection ℝ) φ x‖ * ‖χ x‖ := by
  have hDA : DeformationOperatorLocalCalculus := Fact.out
  have hD := (hDA r s V P 0 hP).2.1
  have e1 := hD e A χ x hχ
  have e2 := hD e A (fun y => φ y • χ y) x (hφ.smul hχ)
  have e3 : covariantFirstOrderOperator e (P.targetFiberConnection e A) P.adjointDeformationSymbol (fun y => φ y • χ y) x =
      (∑ i, P.adjointDeformationSymbol i (e.directionalDeriv i φ x • χ x)) + φ x • covariantFirstOrderOperator e (P.targetFiberConnection e A) P.adjointDeformationSymbol χ x := by
    simp only [covariantFirstOrderOperator, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [covariantDerivComponent_fun_smul hφ hχ, map_add, map_smul]
  have key : P.adjointChiralCodiffOperator e A χ x - P.adjointChiralCodiffOperator e A (fun y => φ y • χ y) x =
      (1 - φ x) • P.adjointChiralCodiffOperator e A χ x + ∑ i, P.adjointDeformationSymbol i (e.directionalDeriv i φ x • χ x) := by
    rw [e2, e3, e1]; simp only [sub_smul, one_smul, smul_neg]; abel
  rw [key]
  refine (norm_add_le _ _).trans (add_le_add (by rw [norm_smul, Real.norm_eq_abs]) ?_)
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  rw [norm_smul, mul_assoc]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)) (norm_nonneg _)
  have hc : (covariantDeriv e (0 : Connection ℝ) φ x) i = e.directionalDeriv i φ x := by simp [covariantDeriv, covariantDerivAlong]
  rw [← hc]
  exact PiLp.norm_apply_le _ i

omit [FiniteDimensional ℝ V] in
theorem sq_le_of_le_mul_add_of_le_of_le {d p dm c ch Kg K1 K2 : ℝ} (hd : 0 ≤ d) (hp : 0 ≤ p) (hdm : 0 ≤ dm) (hc : 0 ≤ c)
    (hch : 0 ≤ ch) (hKg : 0 ≤ Kg) (hK1 : 0 ≤ K1) (hK2 : 0 ≤ K2) (h : d ≤ p * dm + Kg * c * ch)
    (h1 : dm ≤ K1) (h2 : ch ≤ K2) :
    d ^ 2 ≤ (2 * K1 ^ 2 + 2 * (Kg * K2) ^ 2) * p ^ 2 + (2 * K1 ^ 2 + 2 * (Kg * K2) ^ 2) * c ^ 2 := by
  have h8 := mul_le_mul_of_nonneg_left h1 hp
  have h9 := mul_le_mul_of_nonneg_left h2 (mul_nonneg hKg hc)
  have hle : d ≤ p * K1 + Kg * K2 * c := by nlinarith
  have hsq := pow_le_pow_left₀ hd hle 2
  have h3 : (p * K1 + Kg * K2 * c) ^ 2 ≤ 2 * (p * K1) ^ 2 + 2 * (Kg * K2 * c) ^ 2 := by
    nlinarith [sq_nonneg (p * K1 - Kg * K2 * c)]
  have h6 : 0 ≤ 2 * (Kg * K2) ^ 2 * p ^ 2 := by positivity
  have h7 : 0 ≤ 2 * K1 ^ 2 * c ^ 2 := by positivity
  nlinarith

theorem exists_l2NormSq_localDeformationAdjoint_cutoff_le [Fact AtlasPropertiesHold] [Fact IntegralPropertiesHold] [Fact HasSmoothSectionCalculus] [Fact HasMetricConnectionCalculus] [Fact DeformationOperatorGlobalProperties] [Fact DeformationOperatorLocalCalculus]
    (hP : P.IsQuaternionicUnitary) {B : LiftedPrincipalBundle P 𝒜} (M : CompatibleMetric B) {A : Fin 𝒜.numCharts → GaugePotential r s} (hA : M.IsConnection A)
    {χ : 𝒜.LocalFamily (DeformationTargetFiber r s V)} (hχ : B.negativeFieldCocycle.IsSmoothSection χ) :
    ∃ K, 0 ≤ K ∧ ∀ β : X → ℝ, ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ β →
      M.l2NormSq (fun a x => M.localDeformationAdjoint A χ a x - M.localDeformationAdjoint A (fun a x => 𝒜.localize β a x • χ a x) a x) ≤
        K * (M.l2NormSq (𝒜.localize fun q => 1 - β q) + M.l2NormSq (fun a => covariantDeriv (M.frame a) (0 : Connection ℝ) (𝒜.localize β a))) := by
  have hDG : DeformationOperatorGlobalProperties := Fact.out
  have hD := hDG r s V X P 𝒜 B M hP
  have hWp : B.positiveFieldCocycle.IsOrthogonalCocycle := hD.1
  have hneg : B.negativeFieldCocycle.IsOrthogonalCocycle := hD.2.1
  have hDA := hD.2.2.2.2.2.2.2.2 A hA
  have hDm : B.positiveFieldCocycle.IsSmoothSection (M.localDeformationAdjoint A χ) := hDA.2.2.2.1 χ hχ
  obtain ⟨K1, hK1, hb1⟩ := exists_isNormBoundedBy_of_isSmoothSection M.frameGeometry hWp hDm
  obtain ⟨K2, hK2, hb2⟩ := exists_isNormBoundedBy_of_isSmoothSection M.frameGeometry hneg hχ
  have hKg0 : 0 ≤ ∑ i, ‖P.adjointDeformationSymbol i‖ := Finset.sum_nonneg fun i _ => norm_nonneg _
  refine ⟨2 * K1 ^ 2 + 2 * ((∑ i, ‖P.adjointDeformationSymbol i‖) * K2) ^ 2, by positivity, fun β hβ => ?_⟩
  have hCA := (@Fact.out HasSmoothSectionCalculus _)
  have hCm := hCA M.frameGeometry B.negativeFieldCocycle B.positiveFieldCocycle
  have hCp := hCA M.frameGeometry B.positiveFieldCocycle B.positiveFieldCocycle
  have hCt := hCA M.frameGeometry (TransitionCocycle.trivial 𝒜 ℝ) (TransitionCocycle.trivial 𝒜 ℝ)
  have hφs : 𝒜.IsSmooth (𝒜.localize β) := (finiteAtlas_isAdmissible 𝒜).isSmooth_localize hβ
  have hβχ : B.negativeFieldCocycle.IsSmoothSection (fun a x => 𝒜.localize β a x • χ a x) :=
    hCm.isSmoothSection_smul ((finiteAtlas_isAdmissible 𝒜).isCompatible_localize β) hφs hχ
  have hDmβ := hDA.2.2.2.1 _ hβχ
  have hf := (hCp.isSmooth_norm_sq hWp (hCp.isSmoothSection_sub hDm hDmβ)).2.1
  have h1 : 𝒜.IsContinuous (fun a x => ‖𝒜.localize (fun q => 1 - β q) a x‖ ^ 2) :=
    (finiteAtlas_isAdmissible 𝒜).continuous_localize (f := fun q => ‖1 - β q‖ ^ 2) (by have := hβ.continuous; fun_prop)
  have hCn := (@Fact.out HasMetricConnectionCalculus _)
  have hcn := (hCn M.frameGeometry).2.2 (TransitionCocycle.trivial 𝒜 ℝ) 0 (TransitionCocycle.trivial 𝒜 ℝ) 0 hCt.trivial_isOrthogonalCocycle ((hCn M.frameGeometry).2.1 (W := ℝ))
  have hsm : (TransitionCocycle.trivial 𝒜 ℝ).IsSmoothSection (𝒜.localize β) := hCt.trivial_isSmoothSection_iff.2 ⟨hφs, (finiteAtlas_isAdmissible 𝒜).isCompatible_localize β⟩
  have hcov := hcn.isSmoothSection_covariantDeriv hsm
  have hT : ((TransitionCocycle.trivial 𝒜 ℝ).cotangentTensor M.frameGeometry).IsOrthogonalCocycle := hCt.cotangentTensor_isOrthogonalCocycle hCt.trivial_isOrthogonalCocycle
  have h2 : 𝒜.IsContinuous (fun a x => ‖covariantDeriv (M.frame a) (0 : Connection ℝ) (𝒜.localize β a) x‖ ^ 2) :=
    ((hCA M.frameGeometry ((TransitionCocycle.trivial 𝒜 ℝ).cotangentTensor M.frameGeometry) ((TransitionCocycle.trivial 𝒜 ℝ).cotangentTensor M.frameGeometry)).isSmooth_norm_sq hT hcov).2.1
  have hg := isContinuous_add (isContinuous_mul (isContinuous_const (2 * K1 ^ 2 + 2 * ((∑ i, ‖P.adjointDeformationSymbol i‖) * K2) ^ 2)) h1) (isContinuous_mul (isContinuous_const (2 * K1 ^ 2 + 2 * ((∑ i, ‖P.adjointDeformationSymbol i‖) * K2) ^ 2)) h2)
  have hmono := (orthonormalFrameMetric_hasIntegralProperties M.frameGeometry).integral_mono hf hg fun a x hx => by
    have hU : IsOpen (𝒜.chartTarget a) := (M.frame_isSmoothOn a).isOpen
    have hpt := norm_adjointChiralCodiffOperator_sub_smul_le hP (M.frame a) (A a) (differentiableAt_of_contDiffOn_of_isOpen hU (hφs a) hx) (differentiableAt_of_contDiffOn_of_isOpen hU (hχ.1 a) hx)
    have e1 : ‖𝒜.localize (fun q => 1 - β q) a x‖ = |1 - 𝒜.localize β a x| := Real.norm_eq_abs _
    rw [← e1] at hpt
    have := sq_le_of_le_mul_add_of_le_of_le (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
      hKg0 hK1 hK2 hpt (hb1 a x hx) (hb2 a x hx)
    simp only [CompatibleMetric.localDeformationAdjoint]
    exact this
  refine hmono.trans (le_of_eq ?_)
  rw [(orthonormalFrameMetric_hasIntegralProperties M.frameGeometry).integral_add (isContinuous_mul (isContinuous_const (2 * K1 ^ 2 + 2 * ((∑ i, ‖P.adjointDeformationSymbol i‖) * K2) ^ 2)) h1) (isContinuous_mul (isContinuous_const (2 * K1 ^ 2 + 2 * ((∑ i, ‖P.adjointDeformationSymbol i‖) * K2) ^ 2)) h2),
    (orthonormalFrameMetric_hasIntegralProperties M.frameGeometry).integral_const_mul, (orthonormalFrameMetric_hasIntegralProperties M.frameGeometry).integral_const_mul, mul_add]
  rfl

end CutoffAdjointEstimates
end MonopoleEquations
