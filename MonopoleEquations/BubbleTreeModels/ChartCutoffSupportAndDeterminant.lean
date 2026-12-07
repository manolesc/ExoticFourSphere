import MonopoleEquations.BubbleTreeModels.ChartCutoffExtensionByZero
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace SampleFunctionalConvergence.ChartCutoffEstimates
section

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}

theorem norm_eq_one_of_mem_unitary_spinGaugeMonoid {k : SpinGaugeMonoid r s} (h : k ∈ unitary (SpinGaugeMonoid r s)) :
    ‖k.1‖ = 1 ∧ ‖k.2.1‖ = 1 ∧ k.2.2 ∈ unitary (GaugeAmbientAlgebra r s) := by
  have h1 := Unitary.star_mul_self_of_mem h
  have h2 := Unitary.mul_star_self_of_mem h
  refine ⟨norm_eq_one_of_star_mul_self_eq_one (by simpa using congrArg Prod.fst h1),
    norm_eq_one_of_star_mul_self_eq_one (by simpa using congrArg (fun k : SpinGaugeMonoid r s => k.2.1) h1),
    Unitary.mem_iff.mpr ⟨by simpa using congrArg (fun k : SpinGaugeMonoid r s => k.2.2) h1,
      by simpa using congrArg (fun k : SpinGaugeMonoid r s => k.2.2) h2⟩⟩

theorem norm_gaugeGroup_one_zero_eq_one (u : GaugeGroup 1 0) : ‖u.1.1 0‖ = 1 := by
  have h1 := Unitary.star_mul_self_of_mem u.2
  have h2 := congrArg (fun x : GaugeAmbientAlgebra 1 0 => x.1 0) h1
  simp only [Prod.fst_mul, Pi.mul_apply, Prod.fst_star, Pi.star_apply, Prod.fst_one, Pi.one_apply] at h2
  exact norm_eq_one_of_star_mul_self_eq_one h2

theorem det_smul_comp (lam : ℝ) (E O : RealFourSpace →L[ℝ] RealFourSpace) : (lam • (E ∘L O)).det = lam ^ 4 * E.det * O.det := by
  show LinearMap.det ((lam • (E ∘L O) : RealFourSpace →L[ℝ] RealFourSpace) : RealFourSpace →ₗ[ℝ] RealFourSpace) = _
  rw [ContinuousLinearMap.coe_smul, LinearMap.det_smul,
    show ((E ∘L O : RealFourSpace →L[ℝ] RealFourSpace) : RealFourSpace →ₗ[ℝ] RealFourSpace) = (E : RealFourSpace →ₗ[ℝ] RealFourSpace) ∘ₗ (O : RealFourSpace →ₗ[ℝ] RealFourSpace) from rfl,
    LinearMap.det_comp, finrank_euclideanSpace_fin]
  simp only [ContinuousLinearMap.det]; ring

theorem outerCutoff_eq_one_of_innerCutoff_ne_zero (C : ChartCutoffs 𝒜) {a : Fin 𝒜.numCharts} {y : RealFourSpace} (h : C.innerCutoff a y ≠ 0) :
    C.outerCutoff a y = 1 ∧ y ∈ tsupport (C.outerCutoff a) ∧ y ∈ 𝒜.chartTarget a := by
  have h1 : C.outerCutoff a y = 1 := (C.outerCutoff_eventually_eq_one a).self_of_nhdsSet y (subset_tsupport _ h)
  have h2 : y ∈ tsupport (C.outerCutoff a) := subset_tsupport _ (Function.mem_support.mpr (by rw [h1]; exact one_ne_zero))
  exact ⟨h1, h2, (C.hasCompactSupport_outerCutoff a).2 h2⟩

open Classical in
theorem cutoffs_ne_zero_of_weightDensity_ne_zero {B : LiftedPrincipalBundle P 𝒜} {N k : ℕ} (T : BubbleTree B N k) (M : ℝ → CompatibleMetric B) (C : ChartCutoffs 𝒜) (σ : BubbleTreeShape 𝒜)
    (as : Fin σ.numNodes → Option (Fin T.numVertices)) (θ : σ.ParameterSpace r s) (ε₀ : ℝ) (h : T.weightDensity M C σ as θ ε₀ ≠ 0) :
    (∀ a, (if (∃ x, x ∈ 𝒜.chartTarget a) then C.innerCutoff a (θ.1 a).1 else unitBallBump (θ.1 a).1) ≠ 0) ∧
    ∀ i, (T.localModel M C (σ.chartIndex i) (as i)).innerCutoff (θ.2 i).1 ≠ 0 := by
  classical
  unfold BubbleTree.weightDensity at h
  split_ifs at h with hA
  · have h1 := left_ne_zero_of_mul h
    have h2 := right_ne_zero_of_mul h
    refine ⟨fun a => (Finset.prod_ne_zero_iff.mp h1) a (Finset.mem_univ _), fun i => ?_⟩
    have h3 := (Finset.prod_ne_zero_iff.mp h2) i (Finset.mem_univ _)
    exact left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul
      (left_ne_zero_of_mul h3))))
  · exact absurd rfl h

end
section

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X}
  {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {P : QuaternionicRepresentation r s V}

theorem isContinuous_inner_self_of_mem_smoothSections (hP : P.IsQuaternionicUnitary) {B : LiftedPrincipalBundle P 𝒜} {χ : 𝒜.LocalFamily V} (hχ : χ ∈ B.negativeActionCocycle.smoothSections) :
    𝒜.IsContinuous (fun a x => ⟪χ a x, χ a x⟫) := by
  refine ⟨fun a b x hx => ?_, fun a => ((hχ.1.1 a).continuousOn).inner ((hχ.1.1 a).continuousOn)⟩
  simp only
  rw [hχ.1.2 a b x hx]
  obtain ⟨h1, h2, h3⟩ := norm_eq_one_of_mem_unitary_spinGaugeMonoid (B.liftedTransition_mem_unitary a b x hx)
  simp only [real_inner_self_eq_norm_sq, LiftedPrincipalBundle.negativeActionCocycle, QuaternionicRepresentation.negativeAction, ContinuousLinearMap.mul_apply,
    norm_quaternionAction_apply_of_norm_eq_one hP h2, norm_groupAction_apply_of_mem_unitary hP h3]

theorem baseComponent_norm_sq_le_one [Fact IntegralPropertiesHold] {B : LiftedPrincipalBundle P 𝒜} (𝒟 : DeformationPath B) {p : ThickeningChoice 𝒜 r s V} {k : ℕ}
    (T : BubbleTree B p.numWords k) {ε₀ : ℝ} (hT : T.IsAdmissible 𝒟 ε₀) (j : Fin k) :
    (T.bundle.metric 𝒟.metric T.configuration.time).frameGeometry.integral (fun a x => ⟪(T.baseComponent j).1 a x, (T.baseComponent j).1 a x⟫) ≤ 1 ∧
    ‖(T.baseComponent j).2.1‖ ^ 2 ≤ 1 ∧ ‖(T.baseComponent j).2.2‖ ^ 2 ≤ 1 ∧ ∀ w, ∫ y, ‖T.bubbleComponent j w y‖ ^ 2 ≤ 1 := by
  have h := hT.componentInner_eq_ite j j
  rw [if_pos rfl] at h
  simp only [BubbleTree.componentInner, ThickeningChoice.spinorParameterInner] at h
  have h0 : 0 ≤ (T.bundle.metric 𝒟.metric T.configuration.time).frameGeometry.integral (fun a x => ⟪(T.baseComponent j).1 a x, (T.baseComponent j).1 a x⟫) :=
    ((Fact.out (p := IntegralPropertiesHold)) _).integral_nonneg fun _ _ _ => real_inner_self_nonneg
  have hv : ∀ w, 0 ≤ ∫ y, ⟪T.bubbleComponent j w y, T.bubbleComponent j w y⟫ :=
    fun w => integral_nonneg fun y => real_inner_self_nonneg
  have hs : ∀ w, ∫ y, ⟪T.bubbleComponent j w y, T.bubbleComponent j w y⟫ ≤ ∑ w, ∫ y, ⟪T.bubbleComponent j w y, T.bubbleComponent j w y⟫ :=
    fun w => Finset.single_le_sum (fun w _ => hv w) (Finset.mem_univ w)
  have hsum : 0 ≤ ∑ w, ∫ y, ⟪T.bubbleComponent j w y, T.bubbleComponent j w y⟫ := Finset.sum_nonneg fun w _ => hv w
  have g1 := real_inner_self_nonneg (x := (T.baseComponent j).2.1)
  have g2 := real_inner_self_nonneg (x := (T.baseComponent j).2.2)
  rw [real_inner_self_eq_norm_sq] at g1 g2
  simp only [real_inner_self_eq_norm_sq] at h hv h0 hs hsum ⊢
  refine ⟨by linarith, by linarith, by linarith, fun w => ?_⟩
  have := hs w
  linarith

end
section

theorem det_leftRightMulCLM_eq_one [Fact LeftRightMulIsDoubleCover] {p q : ℍ} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) : (leftRightMulCLM p q).det = 1 :=
  (((Fact.out : LeftRightMulIsDoubleCover).2.2.1 p q hp hq).2.1)

theorem integrable_integral_comp_rescaled_affine {H : RealFourSpace → ℝ} (hH : Integrable H) (y : RealFourSpace) {lam : ℝ} (hlam : 0 < lam) (E O : RealFourSpace →L[ℝ] RealFourSpace)
    (hE : E.det ≠ 0) (hO : O.det = 1) (c : ℝ) :
    Integrable (fun z => lam ^ 4 * c * H (y + (lam • (E ∘L O)) z)) ∧
    ∫ z, lam ^ 4 * c * H (y + (lam • (E ∘L O)) z) = c * |E.det|⁻¹ * ∫ u, H u := by
  have hdet : (lam • (E ∘L O)).det = lam ^ 4 * E.det := by rw [det_smul_comp, hO, mul_one]
  have hL : (lam • (E ∘L O)).det ≠ 0 := by rw [hdet]; exact mul_ne_zero (by positivity) hE
  obtain ⟨hi, he⟩ := integrable_integral_comp_affine_of_integrable hH y _ hL
  refine ⟨hi.const_mul _, ?_⟩
  rw [integral_const_mul, he, hdet, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < lam ^ 4)]
  have : lam ^ 4 ≠ 0 := by positivity
  have : |E.det| ≠ 0 := abs_ne_zero.mpr hE
  field_simp

end

end SampleFunctionalConvergence.ChartCutoffEstimates
end MonopoleEquations
