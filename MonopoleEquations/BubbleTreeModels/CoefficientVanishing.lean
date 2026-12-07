import MonopoleEquations.BubbleTreeModels.BaseComponentVanishing
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace ChartTreeParameters
variable {r s k : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [MeasurableSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}
  {B : LiftedPrincipalBundle P 𝒜} {p : ThickeningChoice 𝒜 r s V} {T : BubbleTree B p.numWords k} {𝒟 : DeformationPath B} {ε₀ : ℝ}

theorem integrable_inner_of_sq_integrable {ψ ψ' : RealFourSpace → V} (h : ψ ∈ {ψ : RealFourSpace → V | ContDiff ℝ ∞ ψ ∧ Integrable fun y => ‖ψ y‖ ^ 2})
    (h' : ψ' ∈ {ψ : RealFourSpace → V | ContDiff ℝ ∞ ψ ∧ Integrable fun y => ‖ψ y‖ ^ 2}) :
    Integrable fun y => ⟪ψ y, ψ' y⟫ := by
  refine (h.2.add h'.2).mono' (h.1.continuous.inner h'.1.continuous).aestronglyMeasurable
    (Eventually.of_forall fun y => ?_)
  rw [Real.norm_eq_abs, Pi.add_apply]
  refine (abs_real_inner_le_norm _ _).trans ?_
  nlinarith [sq_nonneg (‖ψ y‖ - ‖ψ' y‖), norm_nonneg (ψ y), norm_nonneg (ψ' y)]

theorem coeff_eq_zero_of_sum_smul_eq_zero [Fact IntegralPropertiesHold] [Fact HasSmoothSectionCalculus] [Fact HasAssociatedBundleCocycles] [T2Space X] [CompactSpace X]
    [IsManifold (𝓡 4) ∞ X] [BorelSpace X] [FiniteDimensional ℝ V] (hP : P.IsQuaternionicUnitary) (hT : T.IsAdmissible 𝒟 ε₀)
    (c : Fin k → ℝ) (h0 : ∀ a, ∀ x ∈ 𝒜.chartTarget a, ∑ j, c j • (T.baseComponent j).1 a x = 0)
    (h1 : ∑ j, c j • (T.baseComponent j).2.1 = 0) (h2 : ∑ j, c j • (T.baseComponent j).2.2 = 0)
    (hv : ∀ i u, ∑ j, c j • T.bubbleComponent j i u = 0) : c = 0 := by
  funext j0
  have e1 : ∑ i, c i * T.componentInner 𝒟.metric i j0 = c j0 := by simp [hT.componentInner_eq_ite]
  rw [Pi.zero_apply, ← e1]
  set G := (T.bundle.metric 𝒟.metric T.configuration.time).frameGeometry
  have MA : G.IntegralProperties := (‹Fact IntegralPropertiesHold›).out G
  have hba : T.bundle.1.HasOrthogonalAssociatedCocycles T.bundle.1.negativeActionCocycle := (‹Fact HasAssociatedBundleCocycles›).out T.bundle.1.negativeActionCocycle hP
  have hval : T.bundle.1.negativeActionCocycle.IsOrthogonalCocycle := hba.negativeActionCocycle_isOrthogonalCocycle
  have CA : TransitionCocycle.SmoothSectionCalculus G T.bundle.1.negativeActionCocycle T.bundle.1.negativeActionCocycle := (‹Fact HasSmoothSectionCalculus›).out G T.bundle.1.negativeActionCocycle T.bundle.1.negativeActionCocycle
  have hcf : ∀ i, 𝒜.IsContinuous fun a x => c i * ⟪(T.baseComponent i).1 a x, (T.baseComponent j0).1 a x⟫ := fun i => by
    obtain ⟨⟨hf1, hf2⟩, -⟩ := CA.isSmooth_inner hval (hT.component_mem i).1.1.1 (hT.component_mem j0).1.1.1
    exact ⟨fun a b x hx => congrArg (fun t => c i * t) (hf1 a b x hx), fun a => continuousOn_const.mul (hf2 a)⟩
  have A : ∑ i, c i * G.integral (fun a x => ⟪(T.baseComponent i).1 a x, (T.baseComponent j0).1 a x⟫) = 0 := by
    simp_rw [← MA.integral_const_mul]
    rw [← MA.integral_finset_sum Finset.univ fun i _ => hcf i]
    have hz : G.integral (fun _ _ => (0 : ℝ)) = 0 := by
      have := MA.integral_const_mul 0 (fun _ _ => (0 : ℝ))
      simpa using this
    refine (MA.integral_congr fun a x hx => ?_).trans hz
    rw [show (∑ i, c i * ⟪(T.baseComponent i).1 a x, (T.baseComponent j0).1 a x⟫) =
      ⟪∑ i, c i • (T.baseComponent i).1 a x, (T.baseComponent j0).1 a x⟫ by simp [sum_inner, real_inner_smul_left]]
    rw [h0 a x hx, inner_zero_left]
  have Bq : ∀ (u : Fin k → StandardInnerSpace p.numWords) (w : StandardInnerSpace p.numWords), ∑ i, c i • u i = 0 → ∑ i, c i * ⟪u i, w⟫ = 0 :=
    fun u w hu => by
      rw [show (∑ i, c i * ⟪u i, w⟫) = ⟪∑ i, c i • u i, w⟫ by simp [sum_inner, real_inner_smul_left],
        hu, inner_zero_left]
  have D : ∑ i, c i * ∑ v, ∫ y, ⟪T.bubbleComponent i v y, T.bubbleComponent j0 v y⟫ = 0 := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun v _ => ?_
    have hi : ∀ i, Integrable fun y => ⟪T.bubbleComponent i v y, T.bubbleComponent j0 v y⟫ := fun i =>
      integrable_inner_of_sq_integrable ⟨((hT.component_mem i).2 v).1, ((hT.component_mem i).2 v).2.2⟩ ⟨((hT.component_mem j0).2 v).1, ((hT.component_mem j0).2 v).2.2⟩
    simp_rw [← integral_const_mul]
    rw [← integral_finsetSum _ fun i _ => (hi i).const_mul (c i)]
    refine (integral_congr_ae (Eventually.of_forall fun y => ?_)).trans (integral_zero _ _)
    rw [show (∑ i, c i * ⟪T.bubbleComponent i v y, T.bubbleComponent j0 v y⟫) = ⟪∑ i, c i • T.bubbleComponent i v y, T.bubbleComponent j0 v y⟫ by
      simp [sum_inner, real_inner_smul_left], hv v y, inner_zero_left]
  have E : ∀ i, T.componentInner 𝒟.metric i j0 = G.integral (fun a x => ⟪(T.baseComponent i).1 a x, (T.baseComponent j0).1 a x⟫) +
      ⟪(T.baseComponent i).2.1, (T.baseComponent j0).2.1⟫ + ⟪(T.baseComponent i).2.2, (T.baseComponent j0).2.2⟫ +
      ∑ v, ∫ y, ⟪T.bubbleComponent i v y, T.bubbleComponent j0 v y⟫ := fun i => rfl
  simp only [E, mul_add, Finset.sum_add_distrib, A, D, Bq _ _ h1, Bq _ _ h2, add_zero]

end ChartTreeParameters
end MonopoleEquations
