import MonopoleEquations.ConnectionsAndCurvature.FactorInclusionMomentMap
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
noncomputable section
namespace MonopoleEquations
namespace FactorRestriction

variable {r s s' : ℕ}

theorem gaugePotential_restrict_apply (σ : Fin s' → Fin s) (A : GaugePotential r s) (x : RealFourSpace) (i : Fin 4) :
    GaugePotential.restrict σ A x i = InfinitesimalGaugeAlgebra.restrict σ (A x i) := cotangentTensorMap_one_apply _ _ _

theorem fieldStrength_restrict (σ : Fin s' → Fin s) (e : Frame) {A : GaugePotential r s} {x : RealFourSpace}
    (hA : DifferentiableAt ℝ A x) (i j : Fin 4) :
    fieldStrength e (GaugePotential.restrict σ A) x i j = InfinitesimalGaugeAlgebra.restrict σ (fieldStrength e A x i j) := by
  have hj : ∀ j, DifferentiableAt ℝ (fun y => A y j) x := fun j =>
    ((piLpProj (InfinitesimalGaugeAlgebra r s) j).hasFDerivAt.comp x hA.hasFDerivAt).differentiableAt
  have hr : ∀ j, (fun y => GaugePotential.restrict σ A y j) = fun y => InfinitesimalGaugeAlgebra.restrict σ (A y j) :=
    fun j => funext fun y => gaugePotential_restrict_apply σ A y j
  simp only [fieldStrength, PiLp.toLp_apply, hr, Frame.directionalDeriv_continuousLinearMap _ (hj _), gaugePotential_restrict_apply, restrict_bracket, map_sub,
    map_add, map_sum, map_smul]

theorem selfDualFieldStrength_restrict (σ : Fin s' → Fin s) (e : Frame) {A : GaugePotential r s} {x : RealFourSpace}
    (hA : DifferentiableAt ℝ A x) :
    selfDualFieldStrength e (GaugePotential.restrict σ A) x = selfDualTensorMap 1 (InfinitesimalGaugeAlgebra.restrict σ) (selfDualFieldStrength e A x) := by
  refine PiLp.ext fun a => ?_
  rw [selfDualTensorMap_one_apply]
  fin_cases a <;> simp [selfDualFieldStrength, selfDualComponents, piLpCLM_apply, cotangentTensorEntry_apply, fieldStrength_restrict σ e hA, map_add]

theorem restrict_gaugeTransform (σ : Fin s' → Fin s) (e : Frame) {g : RealFourSpace → GaugeAmbientAlgebra r s} (A : GaugePotential r s) {x : RealFourSpace}
    (hg : DifferentiableAt ℝ g x) :
    GaugePotential.restrict σ (gaugeTransform e g A) x = gaugeTransform e (fun y => GaugeAmbientAlgebra.restrict σ (g y)) (GaugePotential.restrict σ A) x := by
  refine PiLp.ext fun i => ?_
  have hd : e.directionalDeriv i (fun y => GaugeAmbientAlgebra.restrict σ (g y)) x = GaugeAmbientAlgebra.restrict σ (e.directionalDeriv i g x) := Frame.directionalDeriv_continuousLinearMap (restrictCLM σ) hg i
  simp only [gaugePotential_restrict_apply, gaugeTransform, PiLp.toLp_apply]
  rw [map_sub, restrict_adjointAction, restrict_ofGaugeAlgebra, restrict_mul, restrict_star, hd]

theorem restrict_pullbackPotential (σ : Fin s' → Fin s) (A : GaugePotential r s) (ψ : RealFourSpace → RealFourSpace) (O : RealFourSpace → (RealFourSpace →L[ℝ] RealFourSpace)) (x : RealFourSpace) :
    GaugePotential.restrict σ (pullbackPotential A ψ O) x = pullbackPotential (GaugePotential.restrict σ A) ψ O x := by
  refine PiLp.ext fun i => ?_
  simp [pullbackPotential, gaugePotential_restrict_apply, cotangentTensorMap_apply, map_sum, map_smul]

theorem restrict_transitionPotential (σ : Fin s' → Fin s) (e : Frame) (ψ : RealFourSpace → RealFourSpace) (k : RealFourSpace → SpinGaugeMonoid r s) (A : GaugePotential r s)
    {x : RealFourSpace} (hk : DifferentiableAt ℝ (SpinGaugeMonoid.gaugePart k) x) :
    GaugePotential.restrict σ (transitionPotential e ψ k A) x = transitionPotential e ψ (fun y => SpinGaugeMonoid.restrict σ (k y)) (GaugePotential.restrict σ A) x := by
  unfold transitionPotential
  rw [restrict_gaugeTransform σ e _ hk]
  have hp : GaugePotential.restrict σ (pullbackPotential A ψ (SpinGaugeMonoid.frameChange k)) = pullbackPotential (GaugePotential.restrict σ A) ψ (SpinGaugeMonoid.frameChange k) :=
    funext fun y => restrict_pullbackPotential σ A ψ _ y
  rw [hp]; rfl

theorem transitionPotential_inr_congr (e : Frame) (ψ : RealFourSpace → RealFourSpace) (k : RealFourSpace → SpinGaugeMonoid r s) {A₁ A₂ : GaugePotential r s} {x : RealFourSpace}
    {b : Fin s} (h : ∀ j, A₁ (ψ x) j (.inr b) = A₂ (ψ x) j (.inr b)) (i : Fin 4) :
    transitionPotential e ψ k A₁ x i (.inr b) = transitionPotential e ψ k A₂ x i (.inr b) := by
  simp [transitionPotential, gaugeTransform, pullbackPotential, InfinitesimalGaugeAlgebra.adjointAction_inr, cotangentTensorMap_apply, h]

theorem topologicalChargeDensity_restrict (σ : Fin s' → Fin s) (hσ : Function.Injective σ) (f : GaugeFactor r s')
    {F : CotangentTensor (CotangentTensor (InfinitesimalGaugeAlgebra r s))} {F' : CotangentTensor (CotangentTensor (InfinitesimalGaugeAlgebra r s'))} (hF : ∀ i j, F' i j = InfinitesimalGaugeAlgebra.restrict σ (F i j)) :
    topologicalChargeDensity f F' = topologicalChargeDensity (GaugeFactor.inclusion σ f) F := by
  unfold topologicalChargeDensity
  refine Finset.sum_congr rfl fun a _ => ?_
  have hP : ∀ α, selfDualComponents _ F' a α = selfDualComponents _ F a (Sum.map id σ α) := by
    intro α; fin_cases a <;> simp [selfDualComponents, piLpCLM_apply, cotangentTensorEntry_apply, hF, infinitesimalGaugeAlgebra_restrict_apply]
  have hM : ∀ α, antiSelfDualComponents _ F' a α = antiSelfDualComponents _ F a (Sum.map id σ α) := by
    intro α; fin_cases a <;> simp [antiSelfDualComponents, piLpCLM_apply, cotangentTensorEntry_apply, hF, infinitesimalGaugeAlgebra_restrict_apply]
  have hinc : Function.Injective (GaugeFactor.inclusion σ : GaugeFactor r s' → GaugeFactor r s) :=
    Sum.map_injective.2 ⟨Function.injective_id, hσ⟩
  refine Fintype.sum_of_injective (Sum.map id σ) (sumMap_id_injective σ hσ) _ _ (fun α hα => ?_) (fun α => ?_)
  · rw [if_neg]
    intro h
    rcases α with ⟨a', k⟩ | b
    · exact hα ⟨.inl (a', k), rfl⟩
    · rcases f with f | b'
      · exact absurd h (by simp [GaugeAlgebraBasisIndex.factor, GaugeFactor.inclusion])
      · have : b = σ b' := by simpa [GaugeAlgebraBasisIndex.factor, GaugeFactor.inclusion] using h
        exact hα ⟨.inr b', by simp [this]⟩
  · simp only [hP, hM, factor_sumMap_eq_inclusion, hinc.eq_iff]

end FactorRestriction
end MonopoleEquations
