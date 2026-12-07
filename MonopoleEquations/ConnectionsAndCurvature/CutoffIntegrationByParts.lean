import MonopoleEquations.ConnectionsAndCurvature.SelfDualCurrentSmoothness
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory
noncomputable section
namespace MonopoleEquations
namespace SelfDualCurrentSmoothness

section
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [T2Space X]
  [CompactSpace X] [IsManifold (𝓡 4) ∞ X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜}

theorem atlasPropertiesHold_apply [Fact AtlasPropertiesHold] (𝒜 : FiniteAtlas X) : 𝒜.IsAdmissible := (@Fact.out AtlasPropertiesHold _) 𝒜

theorem contDiffOn_twistedCovariantDeriv [Fact AtlasPropertiesHold] (M : CompatibleMetric B) {f : X → ℝ} {u : Configuration 𝒜 r s V} (c : ℝ)
    (hf : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ f) (hu : M.IsSmoothConfiguration u) (a : Fin 𝒜.numCharts) :
    ContDiffOn ℝ ∞ (M.twistedCovariantDeriv c f u a) (𝒜.chartTarget a) :=
  contDiffOn_covariantDeriv (M.frame_isSmoothOn a) (contDiffOn_twistedConnection P (M.frame_isSmoothOn a) (hu.isConnection.smooth a)
    (contDiffOn_scaledComplexGradient (M.frame_isSmoothOn a) ((atlasPropertiesHold_apply 𝒜).isSmooth_localize hf a) c)) (hu.isSmoothSection.1 a)

theorem twistedCovariantDeriv_invariants_of_mem_overlap [Fact AtlasPropertiesHold] [Fact TransitionGroupoidLaws] [Fact TwistedConnectionCovariance] (M : CompatibleMetric B) {Ω : Set X}
    {f : X → ℝ} {u : Configuration 𝒜 r s V} (c : ℝ) (hP : P.IsQuaternionicUnitary) (hΩ : IsOpen Ω) (hN : B.NormalizesImagIOn Ω)
    (hf : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ f) (hu : M.IsSmoothConfiguration u) (a b : Fin 𝒜.numCharts) :
    ∀ x ∈ 𝒜.overlap a b ∩ 𝒜.chartTargetOver Ω a,
    ‖M.twistedCovariantDeriv c f u a x‖ = ‖M.twistedCovariantDeriv c f u b (𝒜.transition a b x)‖ ∧
    ‖(M.frame a).connectionFormJKPart x‖ = ‖(M.frame b).connectionFormJKPart (𝒜.transition a b x)‖ ∧
    P.selfDualCurrent 0 (M.twistedCovariantDeriv c f u a x) (u.matterField a x) =
      pullbackTensorMap (SpinGaugeMonoid.frameChange (B.liftedTransition a b) x) 1 (P.selfDualCurrent 0 (M.twistedCovariantDeriv c f u b (𝒜.transition a b x)) (u.matterField b (𝒜.transition a b x))) ∧
    P.selfDualCurrent 1 (M.twistedCovariantDeriv c f u a x) (u.matterField a x) + P.selfDualCurrent 2 (M.twistedCovariantDeriv c f u a x) (u.matterField a x) =
      pullbackTensorMap (SpinGaugeMonoid.frameChange (B.liftedTransition a b) x) 1 (P.selfDualCurrent 1 (M.twistedCovariantDeriv c f u b (𝒜.transition a b x)) (u.matterField b (𝒜.transition a b x)) +
        P.selfDualCurrent 2 (M.twistedCovariantDeriv c f u b (𝒜.transition a b x)) (u.matterField b (𝒜.transition a b x))) ∧
    P.antiholomorphicPartNormSq (M.twistedCovariantDeriv c f u a x) = P.antiholomorphicPartNormSq (M.twistedCovariantDeriv c f u b (𝒜.transition a b x)) ∧
    M.twistCurvatureComponentZero c f a x = M.twistCurvatureComponentZero c f b (𝒜.transition a b x) ∧
    ⟪selfDualFieldStrength (M.frame a) (u.potential a) x 1, P.momentMap (u.matterField a x) 1⟫ + ⟪selfDualFieldStrength (M.frame a) (u.potential a) x 2, P.momentMap (u.matterField a x) 2⟫ =
      ⟪selfDualFieldStrength (M.frame b) (u.potential b) (𝒜.transition a b x) 1, P.momentMap (u.matterField b (𝒜.transition a b x)) 1⟫ +
        ⟪selfDualFieldStrength (M.frame b) (u.potential b) (𝒜.transition a b x) 2, P.momentMap (u.matterField b (𝒜.transition a b x)) 2⟫ := by
  have A := atlasPropertiesHold_apply 𝒜
  have htr : IsTransition (M.frame a) (𝒜.overlap a b ∩ 𝒜.chartTargetOver Ω a) (M.frame b) (𝒜.chartTarget b) (𝒜.transition a b) (B.liftedTransition a b) :=
    (@Fact.out TransitionGroupoidLaws _).isTransition_of_subset (M.isTransition a b) ((A.isOpen_overlap a b).inter (A.isOpen_chartImage Ω hΩ a))
      Set.inter_subset_left
  obtain ⟨-, h⟩ := (@Fact.out TwistedConnectionCovariance _) (P := P) (A := u.potential a) (f := 𝒜.localize f a) (Ψ := u.matterField a) c hP
    htr (fun x hx => hN a b x hx) (hu.isConnection.smooth b) (A.isSmooth_localize hf b) (hu.isSmoothSection.1 b)
    (fun x hx => hu.isConnection.eq_transitionPotential a b x hx.1) (fun x hx => A.isCompatible_localize f a b x hx.1)
    (fun x hx => hu.isSmoothSection.2 a b x hx.1)
  intro x hx
  have hx' := h x hx
  dsimp only at hx'
  obtain ⟨-, h1, h2, h3, h4, -, -, h7, h8, -, h10, -, -⟩ := hx'
  exact ⟨h1, h2, h3, h4, h7, h8, h10⟩

theorem isContinuous_localize_mul [Fact AtlasPropertiesHold] {Ω : Set X} {η : X → ℝ} (hη : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ η)
    (hηΩ : tsupport η ⊆ Ω) {F : 𝒜.LocalFamily ℝ}
    (hF : ∀ a b, ∀ x ∈ 𝒜.overlap a b ∩ 𝒜.chartTargetOver Ω a, F a x = F b (𝒜.transition a b x))
    (hc : ∀ a, ContinuousOn (F a) (𝒜.chartTarget a)) : 𝒜.IsContinuous (fun a x => 𝒜.localize η a x * F a x) := by
  have A := atlasPropertiesHold_apply 𝒜
  refine ⟨fun a b x hx => ?_, fun a => ((A.isSmooth_localize hη a).continuousOn).mul (hc a)⟩
  have e1 := A.isCompatible_localize η a b x hx
  show 𝒜.localize η a x * F a x = 𝒜.localize η b (𝒜.transition a b x) * F b (𝒜.transition a b x)
  by_cases h0 : 𝒜.localize η a x = 0
  · rw [← e1, h0, zero_mul, zero_mul]
  · have hxΩ : x ∈ 𝒜.chartTargetOver Ω a := ⟨A.overlap_subset a b hx, hηΩ (subset_tsupport η (Function.mem_support.2 h0))⟩
    rw [← e1, hF a b x ⟨hx, hxΩ⟩]
end

end SelfDualCurrentSmoothness
open SelfDualCurrentSmoothness

theorem cutoffIntegrationByPartsIdentities_holds [Fact SelfDualCurrentIdentities] [Fact TwistedConnectionCovariance] [Fact IntegralCutoffMulDivergenceEq] [Fact AtlasPropertiesHold] [Fact IntegralPropertiesHold]
    [Fact TransitionGroupoidLaws] : CutoffIntegrationByPartsIdentities := by
  intro X _ _ _ _ _ _ _ r s V _ _ _ P 𝒜 B M Ω η f u c hP hΩ hN hη hηΩ hf hu
  have hW := (@Fact.out SelfDualCurrentIdentities _)
  have A := atlasPropertiesHold_apply 𝒜
  have hMA : M.frameGeometry.IntegralProperties := (@Fact.out IntegralPropertiesHold _) M.frameGeometry
  have hC := twistedCovariantDeriv_invariants_of_mem_overlap M c hP hΩ hN hf hu
  have hB := contDiffOn_twistedCovariantDeriv M c hf hu
  have hmu : ∀ a (m : Fin 3), ContinuousOn (fun x => P.momentMap (u.matterField a x) m) (𝒜.chartTarget a) := fun a m =>
    (QuaternionicRepresentation.contDiff_momentMap P m).continuous.comp_continuousOn (hu.isSmoothSection.1 a).continuousOn
  have hF : ∀ a (m : Fin 3), ContinuousOn (fun x => selfDualFieldStrength (M.frame a) (u.potential a) x m) (𝒜.chartTarget a) := fun a m =>
    (contDiffOn_selfDualFieldStrength_apply (M.frame_isSmoothOn a) (hu.isConnection.smooth a) m).continuousOn
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · exact isContinuous_localize_mul hη hηΩ (F := fun a x => ‖M.twistedCovariantDeriv c f u a x‖ ^ 2)
      (fun a b x hx => by simp only [(hC a b x hx).1]) fun a => ((hB a).continuousOn.norm).pow 2
  · exact isContinuous_localize_mul hη hηΩ (F := fun a x => ‖M.twistedCovariantDeriv c f u a x‖)
      (fun a b x hx => (hC a b x hx).1) fun a => (hB a).continuousOn.norm
  · refine isContinuous_localize_mul hη hηΩ (F := fun a x => M.antiholomorphicMomentDensity c f u a x) (fun a b x hx => ?_) fun a => ?_
    · obtain ⟨-, -, -, -, h7, -, h10⟩ := hC a b x hx
      unfold CompatibleMetric.antiholomorphicMomentDensity
      rw [h7, add_assoc, h10, ← add_assoc]
    · unfold CompatibleMetric.antiholomorphicMomentDensity
      exact (((continuous_antiholomorphicPartNormSq P).comp_continuousOn (hB a).continuousOn).add ((hF a 1).inner (hmu a 1))).add
        ((hF a 2).inner (hmu a 2))
  · exact isContinuous_localize_mul hη hηΩ (F := fun a x => P.antiholomorphicPartNormSq (M.twistedCovariantDeriv c f u a x))
      (fun a b x hx => (hC a b x hx).2.2.2.2.1) fun a => (continuous_antiholomorphicPartNormSq P).comp_continuousOn (hB a).continuousOn
  · exact isContinuous_localize_mul hη hηΩ (F := fun a x => M.twistCurvatureComponentZero c f a x)
      (fun a b x hx => (hC a b x hx).2.2.2.2.2.1) fun a =>
        (contDiffOn_twistSelfDualCurvature_zero (M.frame_isSmoothOn a) (contDiffOn_scaledComplexGradient (M.frame_isSmoothOn a) (A.isSmooth_localize hf a) c)).continuousOn
  · exact isContinuous_localize_mul hη hηΩ (F := fun a x => ‖(M.frame a).connectionFormJKPart x‖)
      (fun a b x hx => (hC a b x hx).2.1) fun a => (contDiffOn_connectionFormJKPart (M.frame_isSmoothOn a)).continuousOn.norm
  · have hw : ∀ a, ContDiffOn ℝ ∞ (fun y => P.selfDualCurrent 0 (M.twistedCovariantDeriv c f u a y) (u.matterField a y)) (𝒜.chartTarget a) :=
      fun a => contDiffOn_selfDualCurrent P 0 (hB a) (hu.isSmoothSection.1 a)
    have hD := (@Fact.out IntegralCutoffMulDivergenceEq _) M.frameGeometry (w := fun a y => P.selfDualCurrent 0 (M.twistedCovariantDeriv c f u a y) (u.matterField a y))
      hΩ hη hηΩ (fun a => (hw a).mono Set.inter_subset_left) (fun a b x hx => (hC a b x hx).2.2.1)
    refine Eq.trans ?_ hD
    apply hMA.integral_congr
    intro a x hx
    have hk : divergence (M.frame a) (0 : Connection ℝ) (fun y => P.selfDualCurrent 0 (M.twistedCovariantDeriv c f u a y) (u.matterField a y)) x =
        P.selfDualQuadraticForm 0 (M.twistedCovariantDeriv c f u a x) + ⟪selfDualFieldStrength (M.frame a) (u.potential a) x 0, P.momentMap (u.matterField a x) 0⟫ -
          M.twistCurvatureComponentZero c f a x * ‖u.matterField a x‖ ^ 2 +
          P.currentDivergenceError 0 ((M.frame a).connectionFormJKPart x) (M.twistedCovariantDeriv c f u a x) (u.matterField a x) :=
      (hW.divergence_selfDualCurrent_eq hP (M.frame_isSmoothOn a) (hu.isConnection.smooth a) (contDiffOn_scaledComplexGradient (M.frame_isSmoothOn a) (A.isSmooth_localize hf a) c)
        (hu.isSmoothSection.1 a) x hx).1
    have hal := (hW.algebraic_identities (M.twistedCovariantDeriv c f u a x) (u.matterField a x) hP).2.1
    show _ = 𝒜.localize η a x * divergence (M.frame a) (0 : Connection ℝ)
      (fun y => P.selfDualCurrent 0 (M.twistedCovariantDeriv c f u a y) (u.matterField a y)) x
    beta_reduce
    rw [hk]
    unfold CompatibleMetric.antiholomorphicMomentDensity
    rw [Fin.sum_univ_three, ← hal]
    ring
  · have hw : ∀ a, ContDiffOn ℝ ∞ (fun y => Real.exp (-2 * c * 𝒜.localize f a y) •
        (P.selfDualCurrent 1 (M.twistedCovariantDeriv c f u a y) (u.matterField a y) + P.selfDualCurrent 2 (M.twistedCovariantDeriv c f u a y) (u.matterField a y))) (𝒜.chartTarget a) :=
      fun a => (Real.contDiff_exp.comp_contDiffOn (contDiffOn_const.mul (A.isSmooth_localize hf a))).smul
        ((contDiffOn_selfDualCurrent P 1 (hB a) (hu.isSmoothSection.1 a)).add (contDiffOn_selfDualCurrent P 2 (hB a) (hu.isSmoothSection.1 a)))
    have hD := (@Fact.out IntegralCutoffMulDivergenceEq _) M.frameGeometry (w := fun a y => Real.exp (-2 * c * 𝒜.localize f a y) •
        (P.selfDualCurrent 1 (M.twistedCovariantDeriv c f u a y) (u.matterField a y) + P.selfDualCurrent 2 (M.twistedCovariantDeriv c f u a y) (u.matterField a y)))
      hΩ hη hηΩ (fun a => (hw a).mono Set.inter_subset_left) (fun a b x hx => by
        show Real.exp (-2 * c * 𝒜.localize f a x) • _ =
          pullbackTensorMap (SpinGaugeMonoid.frameChange (B.liftedTransition a b) x) 1 (Real.exp (-2 * c * 𝒜.localize f b (𝒜.transition a b x)) • _)
        rw [map_smul, ← (hC a b x hx).2.2.2.1, ← A.isCompatible_localize f a b x hx.1])
    have hR : (M.frameGeometry.integral fun a x => Real.exp (-2 * c * 𝒜.localize f a x) *
        ⟪covariantDeriv (M.frame a) (0 : Connection ℝ) (𝒜.localize η a) x,
          P.selfDualCurrent 1 (M.twistedCovariantDeriv c f u a x) (u.matterField a x) + P.selfDualCurrent 2 (M.twistedCovariantDeriv c f u a x) (u.matterField a x)⟫) =
        M.frameGeometry.integral fun a x => ⟪covariantDeriv (M.frameGeometry.frame a) (0 : Connection ℝ) (𝒜.localize η a) x,
          Real.exp (-2 * c * 𝒜.localize f a x) •
            (P.selfDualCurrent 1 (M.twistedCovariantDeriv c f u a x) (u.matterField a x) + P.selfDualCurrent 2 (M.twistedCovariantDeriv c f u a x) (u.matterField a x))⟫ := by
      congr 1; funext a x; exact (real_inner_smul_right _ _ _).symm
    rw [hR]
    refine Eq.trans ?_ hD
    apply hMA.integral_congr
    intro a x hx
    have hk : divergence (M.frame a) (0 : Connection ℝ) (fun y => Real.exp (-2 * c * 𝒜.localize f a y) •
        (P.selfDualCurrent 1 (M.twistedCovariantDeriv c f u a y) (u.matterField a y) + P.selfDualCurrent 2 (M.twistedCovariantDeriv c f u a y) (u.matterField a y))) x =
        Real.exp (-2 * c * 𝒜.localize f a x) * (P.selfDualQuadraticForm 1 (M.twistedCovariantDeriv c f u a x) + P.selfDualQuadraticForm 2 (M.twistedCovariantDeriv c f u a x) +
          ⟪selfDualFieldStrength (M.frame a) (u.potential a) x 1, P.momentMap (u.matterField a x) 1⟫ + ⟪selfDualFieldStrength (M.frame a) (u.potential a) x 2, P.momentMap (u.matterField a x) 2⟫ +
          P.currentDivergenceError 1 ((M.frame a).connectionFormJKPart x) (M.twistedCovariantDeriv c f u a x) (u.matterField a x) +
          P.currentDivergenceError 2 ((M.frame a).connectionFormJKPart x) (M.twistedCovariantDeriv c f u a x) (u.matterField a x)) :=
      hW.divergence_exp_mul_selfDualCurrent_eq c hP (M.frame_isSmoothOn a) (hu.isConnection.smooth a) (A.isSmooth_localize hf a) (hu.isSmoothSection.1 a) x hx
    have hal := hW.algebraic_identities (M.twistedCovariantDeriv c f u a x) (u.matterField a x) hP
    show _ = 𝒜.localize η a x * divergence (M.frame a) (0 : Connection ℝ) (fun y => Real.exp (-2 * c * 𝒜.localize f a y) •
        (P.selfDualCurrent 1 (M.twistedCovariantDeriv c f u a y) (u.matterField a y) + P.selfDualCurrent 2 (M.twistedCovariantDeriv c f u a y) (u.matterField a y))) x
    beta_reduce
    rw [hk, hal.1]
    unfold CompatibleMetric.antiholomorphicMomentDensity
    rw [Fin.sum_univ_three, ← hal.2.1]
    ring

instance instFactCutoffIntegrationByPartsIdentities
    [Fact SelfDualCurrentIdentities] [Fact TwistedConnectionCovariance] [Fact IntegralCutoffMulDivergenceEq] [Fact AtlasPropertiesHold] [Fact IntegralPropertiesHold]
    [Fact TransitionGroupoidLaws] : Fact CutoffIntegrationByPartsIdentities := ⟨cutoffIntegrationByPartsIdentities_holds⟩

end MonopoleEquations
