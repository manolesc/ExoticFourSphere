import MonopoleEquations.BubbleTreeModels.SectionPairingBound
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace SampleFunctionalBounds

theorem contDiffOn_coordinatePotential [Fact FieldStrengthPullbackNaturality] {r s : ℕ} {e : Frame} {U : Set RealFourSpace} {A : GaugePotential r s} (he : e.IsSmoothOn U)
    (hA : ContDiffOn ℝ ∞ A U) : ContDiffOn ℝ ∞ (coordinatePotential e A) U := by
  refine ((Fact.out : FieldStrengthPullbackNaturality) r s Frame.flat e U U id e.coframe A
    ⟨he.isOpen, contDiffOn_const, fun _ _ => ⟨ContinuousLinearEquiv.refl ℝ RealFourSpace, rfl⟩⟩ he contDiffOn_id
    (mapsTo_id U) (fun x hx => ?_) hA).1
  ext1 v
  simp [Frame.flat, Frame.coframe, (he.isInvertible x hx).self_apply_inverse]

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
    norm_quaternionMul_of_norm_eq_one hP h2, norm_groupAction_of_mem_unitary hP h3]

theorem norm_sq_components_le_one_of_isAdmissible [Fact IntegralPropertiesHold] {B : LiftedPrincipalBundle P 𝒜} (𝒟 : DeformationPath B) {p : ThickeningChoice 𝒜 r s V} {k : ℕ}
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

end SampleFunctionalBounds
end MonopoleEquations
