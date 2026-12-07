import MonopoleEquations.PhaseTransitionEnergy.PhaseTransitionCutoffData
import MonopoleEquations.ConnectionsAndCurvature.CovariantDerivativeCongr
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory Set
noncomputable section
namespace MonopoleEquations
namespace SolutionFrameCongr

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem fieldStrength_congr_of_eventuallyEq {e e' : Frame} {x : RealFourSpace} (h : e =ᶠ[𝓝 x] e') (A : GaugePotential r s) :
    fieldStrength e A x = fieldStrength e' A x := by
  have hx : e x = e' x := h.eq_of_nhds
  have hc : ∀ i j k, e.structureCoeff i j k x = e'.structureCoeff i j k x := fun i j k => (Frame.structureCoeff_eventuallyEq h i j k).eq_of_nhds
  simp only [fieldStrength, Frame.directionalDeriv, Frame.basisVector, hx, hc]

theorem chiralOperator_congr_of_eventuallyEq (P : QuaternionicRepresentation r s V) {e e' : Frame} {x : RealFourSpace} (h : e =ᶠ[𝓝 x] e') (A : GaugePotential r s)
    (Φ : RealFourSpace → V) : P.chiralOperator e A Φ x = P.chiralOperator e' A Φ x := by
  have hΓ : P.positiveSpinorConnection e A =ᶠ[𝓝 x] P.positiveSpinorConnection e' A := by
    have hl : ∀ᶠ y in 𝓝 x, ∀ i j k, e.connectionCoeff i j k y = e'.connectionCoeff i j k y := by
      simp only [Filter.eventually_all]; exact fun i j k => Frame.connectionCoeff_eventuallyEq h i j k
    filter_upwards [hl] with y hy
    funext i; simp only [QuaternionicRepresentation.positiveSpinorConnection, Frame.selfDualConnectionForm, hy]
  simp only [QuaternionicRepresentation.chiralOperator, covariantFirstOrderOperator]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(CovariantDerivCongr.covariantDerivAlong_eventuallyEq_of_frame_connection h hΓ (Filter.EventuallyEq.refl _ Φ) i).eq_of_nhds]

theorem isSolutionOn_congr_frame (P : QuaternionicRepresentation r s V) {t : GaugeFactor r s → ℝ} {e e' : Frame} {U : Set RealFourSpace} (hU : IsOpen U)
    (he : EqOn e e' U) {η : RealFourSpace → SelfDualTensor (InfinitesimalGaugeAlgebra r s)} {A : GaugePotential r s} {Φ : RealFourSpace → V}
    (h : P.IsSolutionOn t e U η A Φ) : P.IsSolutionOn t e' U η A Φ := by
  have hn : ∀ x ∈ U, e =ᶠ[𝓝 x] e' := fun x hx => Filter.eventuallyEq_of_mem (hU.mem_nhds hx) he
  refine ⟨h.contDiffOn_potential, h.contDiffOn_section, fun x hx => ?_, fun x hx => (chiralOperator_congr_of_eventuallyEq P (hn x hx) A Φ).symm.trans (h.chiralOperator_eq_zero x hx)⟩
  unfold QuaternionicRepresentation.curvatureResidual selfDualFieldStrength
  rw [← fieldStrength_congr_of_eventuallyEq (hn x hx) A]
  exact h.curvatureResidual_eq x hx

variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}
  {B : LiftedPrincipalBundle P 𝒜}

theorem isConnection_congr_frame {M M' : CompatibleMetric B} (he : ∀ a, EqOn (M.frame a) (M'.frame a) (𝒜.chartTarget a))
    (hov : ∀ a b, 𝒜.overlap a b ⊆ 𝒜.chartTarget a) {A : Fin 𝒜.numCharts → GaugePotential r s} (h : M.IsConnection A) : M'.IsConnection A := by
  refine ⟨h.smooth, fun a b x hx => ?_⟩
  rw [h.eq_transitionPotential a b x hx]
  simp only [transitionPotential, gaugeTransform, Frame.directionalDeriv, Frame.basisVector, he a (hov a b hx)]

end SolutionFrameCongr

open SolutionFrameCongr in
theorem conformalSolutionTransfer [Fact AtlasPropertiesHold] [Fact HasSmoothSectionCalculus] [Fact ExistsConformalCompatibleMetric] [Fact VariableCouplingIdentities]
    [Fact TopologicalChargeIndepMetric] : ConformalSolutionTransfer := by
  intro X _ _ _ _ _ _ _ r s V _ _ _ P 𝒜 B M M' f t c hP hf hconf hsol
  have hA : 𝒜.IsAdmissible := (Fact.out (p := AtlasPropertiesHold)) 𝒜
  have hφs : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (fun p => Real.exp (f p / 2)) :=
    (Real.contDiff_exp.comp (contDiff_id.div_const 2)).comp_contMDiff hf
  have hψs : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (fun p => Real.exp (-(f p / 2))) :=
    (Real.contDiff_exp.comp (contDiff_id.div_const 2).neg).comp_contMDiff hf
  obtain ⟨N, hNe, -, hNpot, hNlev⟩ := ((Fact.out (p := ExistsConformalCompatibleMetric)) M hP).1 _ hφs (fun p => Real.exp_pos _)
  have hNM : ∀ a, EqOn (N.frame a) (M'.frame a) (𝒜.chartTarget a) := fun a x hx => by
    rw [hNe a, hconf a x hx]; rfl
  let u : Configuration 𝒜 r s V := ⟨fun a y => 𝒜.localize (fun p => Real.exp (-(f p / 2))) a y • c.potential a y,
    fun a y => 𝒜.localize (fun p => Real.exp (-(f p / 2))) a y • c.matterField a y⟩
  have hcA : (fun a y => 𝒜.localize (fun p => Real.exp (f p / 2)) a y • u.potential a y) = c.potential := by
    funext a y
    simp only [u, FiniteAtlas.localize, Function.comp, smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
      one_smul]
  have hM'pot : M'.IsConnection c.potential := hsol.isSmoothConfiguration.isConnection
  have hNpot' : N.IsConnection c.potential := isConnection_congr_frame (fun a => (hNM a).symm) hA.overlap_subset hM'pot
  have hMpot : M.IsConnection u.potential := (hNpot u.potential).2 (by rw [hcA]; exact hNpot')
  have hsec : B.positiveActionCocycle.IsSmoothSection u.matterField :=
    ((Fact.out (p := HasSmoothSectionCalculus)) M.frameGeometry B.positiveActionCocycle B.positiveActionCocycle).isSmoothSection_smul (hA.isCompatible_localize _) (hA.isSmooth_localize hψs) hsol.isSmoothConfiguration.isSmoothSection
  refine ⟨u, ⟨⟨hMpot, hsec⟩, fun a => ?_⟩, fun φ₀ => ?_, fun a x _ => rfl⟩
  · have hiff := (Fact.out (p := VariableCouplingIdentities)).isConformallyRescaledSolutionOn_iff (t := t) (A := u.potential a) (Ψ := u.matterField a) hP
      (M.frame_isSmoothOn a) (hA.isSmooth_localize hf a)
    refine hiff.2 ?_
    have h1 : (fun y => Real.exp (𝒜.localize f a y / 2) • u.potential a y) = c.potential a := congrFun hcA a
    have h2 : (fun y => Real.exp (𝒜.localize f a y / 2) • u.matterField a y) = c.matterField a := by
      funext y
      simp only [u, FiniteAtlas.localize, Function.comp, smul_smul, ← Real.exp_add, add_neg_cancel,
        Real.exp_zero, one_smul]
    have h3 : ((M.frame a).conformalRescale fun y => Real.exp (𝒜.localize f a y / 2)) = N.frame a := (hNe a).symm
    rw [h1, h2, h3]
    exact isSolutionOn_congr_frame P (hA.isOpen_chartTarget a) (fun x hx => (hNM a hx).symm) (hsol.isSolutionOn a)
  · have hdet : ∀ a, ∀ x ∈ 𝒜.chartTarget a, 0 < ((N.frame a).coframe x ∘L M'.frame a x).det := by
      intro a x hx
      have hinv := (M'.frame_isSmoothOn a).isInvertible x hx
      rw [Frame.coframe, hNM a hx, ContinuousLinearMap.IsInvertible.inverse_comp_self hinv,
        ContinuousLinearMap.det, ContinuousLinearMap.coe_id, LinearMap.det_id]
      exact one_pos
    rw [← hNlev u.potential hMpot φ₀, hcA]
    exact ((((Fact.out (p := TopologicalChargeIndepMetric)) hP).1 N M' c.potential hNpot').2 hdet c.potential hM'pot φ₀).symm

instance instFactConformalSolutionTransfer
    [Fact AtlasPropertiesHold] [Fact HasSmoothSectionCalculus] [Fact ExistsConformalCompatibleMetric] [Fact VariableCouplingIdentities] [Fact TopologicalChargeIndepMetric] :
    Fact ConformalSolutionTransfer := ⟨conformalSolutionTransfer⟩

end MonopoleEquations
