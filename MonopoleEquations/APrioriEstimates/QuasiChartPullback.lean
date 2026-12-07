import MonopoleEquations.APrioriEstimates.PulledBackOperatorAction
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open Metric Set Filter
noncomputable section
namespace MonopoleEquations.QuasiChartPullback
open MonopoleEquations LeftRightQuaternionMul SelfDualCurrentCovariance

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜}
  {S : ConformalStructureData B} {Ω : Set X} {p : X} {Q : IsometricBallChart S.metric.frameGeometry Ω p}

theorem isOpen_domain_inter_preimage (hΩ : IsOpen Ω) (L : LocalChartLift Q) : IsOpen (L.domain ∩ Q.map ⁻¹' Ω) :=
  (Q.continuousOn_map.mono fun z hz => (L.domain_subset hz).1).isOpen_inter_preimage L.isOpen_domain hΩ

theorem normalizesImagI_lift (L : LocalChartLift Q) : ∀ z ∈ L.domain ∩ Q.map ⁻¹' Ω, NormalizesImagI (L.lift z).1 := by
  intro z hz
  have hz1 := L.domain_subset hz.1
  have hJ := Q.frameChange_normalizesComplexStructure L.chartIndex z ⟨hz1.1, hz1.2, hz.2⟩
  have hI : Q.frame.IsLocalIsometry L.domain (S.metric.frame L.chartIndex) (𝒜.chartTarget L.chartIndex) (𝒜.chart L.chartIndex ∘ Q.map) (Q.frameChange L.chartIndex) :=
    isLocalIsometry_restrict (Q.isLocalIsometry L.chartIndex) L.isOpen_domain L.domain_subset (𝒜.chart L.chartIndex).open_target subset_rfl
      ((Q.isLocalIsometry L.chartIndex).mapsTo.mono_left L.domain_subset) fun _ _ => rfl
  rw [frameChange_eq_of_isLocalIsometry hI L.isTransition.isLocalIsometry (fun _ _ => rfl) hz.1] at hJ
  exact normalizesImagI_of_normalizesComplexStructure (norm_eq_one_and_mem_unitary_of_isTransition L.isTransition hz.1).2.1 hJ

theorem isTransition_lift (hΩ : IsOpen Ω) (L : LocalChartLift Q) :
    IsTransition Q.frame (L.domain ∩ Q.map ⁻¹' Ω) (S.metric.frame L.chartIndex) (𝒜.chartTarget L.chartIndex) (𝒜.chart L.chartIndex ∘ Q.map) L.lift :=
  isTransition_restrict L.isTransition (isOpen_domain_inter_preimage hΩ L) inter_subset_left (𝒜.chart L.chartIndex).open_target subset_rfl
    (L.isTransition.isLocalIsometry.mapsTo.mono_left inter_subset_left)

end
end MonopoleEquations.QuasiChartPullback

namespace MonopoleEquations
open MonopoleEquations.QuasiChartPullback MonopoleEquations.SelfDualCurrentCovariance

theorem quasiChartPullback_exists [Fact LeftRightMulIsDoubleCover] [Fact SpinCoverLiftProperties] [Fact LocalIsometryNaturality] [Fact TransitionGroupoidLaws] [Fact ConnectionTransitionCovariance]
    [Fact FieldEquationTransitionCovariance] [Fact PrincipalSymbolEquivariance] [Fact NaturalUnderLocalIsometry] [Fact ParallelMapProperties] [Fact SelfDualCurrentIdentities] [Fact TwistedConnectionCovariance]
    [Fact SeedAndUnitaryGaugeReduction] [Fact SeedOrbitPolynomialBound] [Fact AtlasPropertiesHold] : QuasiChartPullbackExists := by
  intro δ₀ n hn X _ _ _ _ _ _ _ 𝒜 B S Ω hS p Q c hc
  have hV : bifundamentalDoubletFirstRep.IsQuaternionicUnitary := (Fact.out : BifundamentalDoubletFirstRepIsQuaternionicUnitary)
  have hadm : 𝒜.IsAdmissible := by
    have h := @Fact.out AtlasPropertiesHold _
    exact h 𝒜
  have hsm : ∀ u : X → ℝ, ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ u → 𝒜.IsSmooth (𝒜.localize u) := fun u hu => hadm.isSmooth_localize hu
  have hB := hS.hasDiagonalTransitions
  have hD := pulledBackConfiguration_isValid (Q := Q) hB hc
  have hf' : ∀ b, ContDiffOn ℝ ∞ (𝒜.localize S.conformalFactor b) (𝒜.chartTarget b) := fun b => hsm S.conformalFactor hS.contMDiff_conformalFactor b
  refine ⟨pulledBackConfiguration Q c, rfl, rfl, hD, fun u hu => contDiffOn_comp_map_of_contMDiff hsm u hu, ?_, ?_⟩
  · intro σ lam O U' hU' hsub hlam hlamΩ hsol
    have hball : U' ⊆ ball (0 : RealFourSpace) 1 := fun z hz => (hsub hz).1
    have key : ∀ x ∈ U', (∀ a, bifundamentalDoubletFirstRep.curvatureResidual firstRepCouplings Q.frame (pulledBackConfiguration Q c).potential (pulledBackConfiguration Q c).spinor x a =
        curvatureEquationRhs n Q.frame (S.conformalFactor ∘ Q.map) (fun y => σ * S.cutoff (Q.map y)) (lam ∘ Q.map) a (x, (pulledBackConfiguration Q c).spinor x)) ∧
        bifundamentalDoubletFirstRep.chiralOperator Q.frame (pulledBackConfiguration Q c).potential (pulledBackConfiguration Q c).spinor x =
          chiralEquationRhs Q.frame (S.conformalFactor ∘ Q.map) (fun y => σ * S.cutoff (Q.map y)) (x, (pulledBackConfiguration Q c).spinor x) := by
      intro x hx
      have hxb := hball hx
      have hxO : Q.map x ∈ O := (hsub hx).2
      set L := localDatumAt Q hxb
      have hxL : x ∈ L.domain := mem_domain_localChartLiftAt Q hxb
      have T := L.isTransition
      have hA : ∀ z ∈ L.domain, (pulledBackConfiguration Q c).potential z = transitionPotential Q.frame (𝒜.chart L.chartIndex ∘ Q.map) L.lift (c.potential L.chartIndex) z :=
        fun z hz => (pulledBackConfiguration_eq_of_mem_domain hB hc L hz).1
      have hΦ : ∀ z ∈ L.domain, (pulledBackConfiguration Q c).spinor z = bifundamentalDoubletFirstRep.positiveAction (L.lift z) (c.matterField L.chartIndex ((𝒜.chart L.chartIndex ∘ Q.map) z)) :=
        fun z hz => (pulledBackConfiguration_eq_of_mem_domain hB hc L hz).2
      have hfe : ∀ z ∈ L.domain, (S.conformalFactor ∘ Q.map) z = 𝒜.localize S.conformalFactor L.chartIndex ((𝒜.chart L.chartIndex ∘ Q.map) z) :=
        fun z hz => comp_map_apply_eq_localize L S.conformalFactor hz
      have hAs := hc.isConnection.smooth L.chartIndex
      have hΦs := hc.isSmoothSection.1 L.chartIndex
      have src : Q.map x ∈ (𝒜.chart L.chartIndex).source := (L.domain_subset hxL).2
      set y := (𝒜.chart L.chartIndex ∘ Q.map) x with hy_def
      have hy : y ∈ 𝒜.chartTargetOver O L.chartIndex := show y ∈ 𝒜.chartTarget L.chartIndex ∩ (𝒜.chart L.chartIndex).symm ⁻¹' O from
        ⟨(𝒜.chart L.chartIndex).map_source src, by
        simp only [hy_def, mem_preimage, Function.comp_apply, (𝒜.chart L.chartIndex).left_inv src]; exact hxO⟩
      have P' := hsol L.chartIndex
      have heq := ((Fact.out : FieldEquationTransitionCovariance).chiralOperator_transition hV T hAs hΦs hA).1 hΦ x hxL
      have hρ : (fun y => σ * S.cutoff (Q.map y)) x = (fun y => σ * 𝒜.localize S.cutoff L.chartIndex y) y := by
        show σ * S.cutoff (Q.map x) = σ * 𝒜.localize S.cutoff L.chartIndex y
        rw [← comp_map_apply_eq_localize L S.cutoff hxL]; rfl
      have hl : (lam ∘ Q.map) x = 𝒜.localize lam L.chartIndex y := comp_map_apply_eq_localize L lam hxL
      have hcases : (NormalizesImagI (L.lift x).1 ∧ quarterTwistSelfDualCurvature Q.frame (S.conformalFactor ∘ Q.map) x = conjImMatrix (L.lift x).1 0 0 •
            selfDualTensorMap (L.lift x).1 (1 : ℝ →L[ℝ] ℝ) (quarterTwistSelfDualCurvature (S.metric.frame L.chartIndex) (𝒜.localize S.conformalFactor L.chartIndex) y) ∧
          ∃ U₁, x ∈ U₁ ∧ IsTransition Q.frame U₁ (S.metric.frame L.chartIndex) (𝒜.chartTarget L.chartIndex) (𝒜.chart L.chartIndex ∘ Q.map) L.lift ∧
            ∀ z ∈ U₁, NormalizesImagI (L.lift z).1) ∨
          ((fun y => σ * 𝒜.localize S.cutoff L.chartIndex y) y = 0 ∧ 𝒜.localize lam L.chartIndex y = 1) := by
        by_cases hΩ : Q.map x ∈ Ω
        · have hxN : x ∈ L.domain ∩ Q.map ⁻¹' Ω := ⟨hxL, hΩ⟩
          have TN := isTransition_lift hS.isOpen L
          have hN := normalizesImagI_lift L
          exact Or.inl ⟨hN x hxN, quarterTwistSelfDualCurvature_eq_of_isTransition TN hN (hf' L.chartIndex) (fun z hz => hfe z hz.1) hxN,
            _, hxN, TN, hN⟩
        · right
          have e1 : 𝒜.localize S.cutoff L.chartIndex y = S.cutoff (Q.map x) := (comp_map_apply_eq_localize L S.cutoff hxL).symm
          have e2 : 𝒜.localize lam L.chartIndex y = lam (Q.map x) := (comp_map_apply_eq_localize L lam hxL).symm
          refine ⟨?_, ?_⟩
          · show σ * 𝒜.localize S.cutoff L.chartIndex y = 0
            rw [e1]
            by_contra h
            exact hΩ (hS.tsupport_cutoff_subset (subset_tsupport _ (right_ne_zero_of_mul h)))
          · rw [e2]
            by_contra h
            exact hΩ (hlamΩ _ h)
      constructor
      · intro a
        have hsw : bifundamentalDoubletFirstRep.curvatureResidual firstRepCouplings (S.metric.frame L.chartIndex) (c.potential L.chartIndex) (c.matterField L.chartIndex) y = WithLp.toLp 2 fun b =>
            curvatureEquationRhs n (S.metric.frame L.chartIndex) (𝒜.localize S.conformalFactor L.chartIndex) (fun y => σ * 𝒜.localize S.cutoff L.chartIndex y) (𝒜.localize lam L.chartIndex) b
              (y, c.matterField L.chartIndex y) := PiLp.ext fun b => P'.curvatureResidual_eq b y hy
        rw [heq.2 firstRepCouplings, hsw, hΦ x hxL]
        exact (perturbedCurvature_positiveAction_eq_selfDualTensorMap hn (T.mem_unitary x hxL) hρ hl (hcases.imp (fun h => ⟨h.1, h.2.1⟩) id) _ a).symm
      · have e2 : bifundamentalDoubletFirstRep.chiralOperator (S.metric.frame L.chartIndex) (c.potential L.chartIndex) (c.matterField L.chartIndex) y =
            chiralEquationRhs (S.metric.frame L.chartIndex) (𝒜.localize S.conformalFactor L.chartIndex) (fun y => σ * 𝒜.localize S.cutoff L.chartIndex y) (y, c.matterField L.chartIndex y) :=
          P'.chiralOperator_eq y hy
        rw [heq.1, e2, hΦ x hxL]
        exact (perturbedOperator_positiveAction_eq_negativeAction T (hf' L.chartIndex) hfe hxL hρ (hcases.imp (fun h => h.2.2) (fun h => h.1)) _).symm
    refine ⟨⟨isSmoothOn_mono Q.frame_isSmoothOn hU' hball, hD.potential_contDiffOn.mono hball, hD.spinor_contDiffOn.mono hball⟩,
      (contDiffOn_comp_map_of_contMDiff hsm S.conformalFactor hS.contMDiff_conformalFactor).mono hball,
      (contDiffOn_const.mul (contDiffOn_comp_map_of_contMDiff hsm S.cutoff hS.contMDiff_cutoff)).mono hball,
      (contDiffOn_comp_map_of_contMDiff hsm lam hlam).mono hball, ?_, ?_⟩
    · intro a x hx; exact (key x hx).1 a
    · intro x hx; exact (key x hx).2
  · intro x hx b hb
    obtain ⟨L, rfl, hxL⟩ := exists_localChartLift_mem_domain Q hx b hb
    have T := L.isTransition
    have hA : ∀ z ∈ L.domain, (pulledBackConfiguration Q c).potential z = transitionPotential Q.frame (𝒜.chart L.chartIndex ∘ Q.map) L.lift (c.potential L.chartIndex) z :=
      fun z hz => (pulledBackConfiguration_eq_of_mem_domain hB hc L hz).1
    have hΦ : ∀ z ∈ L.domain, (pulledBackConfiguration Q c).spinor z = bifundamentalDoubletFirstRep.positiveAction (L.lift z) (c.matterField L.chartIndex ((𝒜.chart L.chartIndex ∘ Q.map) z)) :=
      fun z hz => (pulledBackConfiguration_eq_of_mem_domain hB hc L hz).2
    have hfe : ∀ z ∈ L.domain, (S.conformalFactor ∘ Q.map) z = 𝒜.localize S.conformalFactor L.chartIndex ((𝒜.chart L.chartIndex ∘ Q.map) z) :=
      fun z hz => comp_map_apply_eq_localize L S.conformalFactor hz
    have hAs := hc.isConnection.smooth L.chartIndex
    have hΦs := hc.isSmoothSection.1 L.chartIndex
    obtain ⟨hnP, -, -, hp, hq, hg, hmu, -⟩ := (Fact.out : FieldEquationTransitionCovariance).norm_action_of_mem_unitary hV (T.mem_unitary x hxL)
    have hdef := (Fact.out : DoubletFirstMomentNormSqDecomp) 1 3
    refine ⟨?_, ?_, ?_, fun hΩ => ?_⟩
    · show ‖(pulledBackConfiguration Q c).spinor x‖ = _
      rw [hΦ x hxL]; exact hnP _
    · exact ((Fact.out : FieldEquationTransitionCovariance).fieldStrength_transition T hAs hA x hxL).2.2.2.2.2.1
    · show doubletFirstDefect 1 3 ((pulledBackConfiguration Q c).spinor x) = _
      rw [hΦ x hxL]
      have e1 := (hdef (bifundamentalDoubletFirstRep.positiveAction (L.lift x) (c.matterField L.chartIndex (𝒜.chart L.chartIndex (Q.map x))))).1
      have e2 := (hdef (c.matterField L.chartIndex (𝒜.chart L.chartIndex (Q.map x)))).1
      rw [hmu, hnP] at e1
      show doubletFirstDefect 1 3 (bifundamentalDoubletFirstRep.positiveAction (L.lift x) (c.matterField L.chartIndex (𝒜.chart L.chartIndex (Q.map x)))) = _
      linarith
    · have hΩo := hS.isOpen
      have TN := isTransition_lift hΩo L
      have hN := normalizesImagI_lift L
      have hxN : x ∈ L.domain ∩ Q.map ⁻¹' Ω := ⟨hxL, hΩ⟩
      have hNx := hN x hxN
      have hfeN : ∀ z ∈ L.domain ∩ Q.map ⁻¹' Ω, (S.conformalFactor ∘ Q.map) z = 𝒜.localize S.conformalFactor L.chartIndex ((𝒜.chart L.chartIndex ∘ Q.map) z) :=
        fun z hz => hfe z hz.1
      have hW := @Fact.out TwistedConnectionCovariance _
      have hWC := (hW (1 / 4 : ℝ) hV TN hN hAs (hf' L.chartIndex) hΦs
        (fun z hz => hA z hz.1) hfeN (fun z hz => hΦ z hz.1)).2 x hxN
      obtain ⟨-, hBn, hkap, -⟩ := hWC
      have hinv := hn.distSeedOrbit_invariant
      have hpol := (Fact.out : SeedOrbitPolynomialBound).2.2.2
      refine ⟨?_, ?_, hBn, hkap, norm_twistTerm_eq_of_isTransition T (hf' L.chartIndex) hfe hxL, fun ε hKV => ⟨?_, ?_, ?_⟩⟩
      · show distSeedOrbit ((pulledBackConfiguration Q c).spinor x) = _
        rw [hΦ x hxL, positiveAction_apply_eq_quaternionMul_act, (hinv _).2.2 _ hp hNx, (hinv _).1 _ hg]; rfl
      · show seedOrbitPolynomial ((pulledBackConfiguration Q c).spinor x) = _
        rw [hΦ x hxL, positiveAction_apply_eq_quaternionMul_act, hpol.2 _ hp hNx, hpol.1 _ hg]; rfl
      · show ‖Q.frame.connectionFormJKPart x‖ ≤ ε
        rw [hkap]; exact hKV.1
      · show ‖quarterTwistSelfDualCurvature Q.frame (S.conformalFactor ∘ Q.map) x - unitSelfDualI‖ ≤ ε
        rw [norm_quarterTwistSelfDualCurvature_sub_eq_of_isTransition TN hN (hf' L.chartIndex) hfeN hxN]; exact hKV.2.1
      · show ‖Q.frame.twistAntiSelfDualCurvature (Q.frame.scaledComplexGradient (1 / 4) (S.conformalFactor ∘ Q.map)) x‖ ≤ ε
        rw [norm_twistAntiSelfDualCurvature_eq_of_isTransition (1 / 4) TN hN (hf' L.chartIndex) hfeN hxN]; exact hKV.2.2

instance instFactQuasiChartPullbackExists
    [Fact LeftRightMulIsDoubleCover] [Fact SpinCoverLiftProperties] [Fact LocalIsometryNaturality] [Fact TransitionGroupoidLaws] [Fact ConnectionTransitionCovariance]
    [Fact FieldEquationTransitionCovariance] [Fact PrincipalSymbolEquivariance] [Fact NaturalUnderLocalIsometry] [Fact ParallelMapProperties] [Fact SelfDualCurrentIdentities] [Fact TwistedConnectionCovariance]
    [Fact SeedAndUnitaryGaugeReduction] [Fact SeedOrbitPolynomialBound] [Fact AtlasPropertiesHold] : Fact QuasiChartPullbackExists := ⟨quasiChartPullback_exists⟩

end MonopoleEquations
