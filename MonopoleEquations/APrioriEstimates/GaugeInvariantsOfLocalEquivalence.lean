import MonopoleEquations.APrioriEstimates.GaugeEquivariance
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open Metric Set Filter
noncomputable section
namespace MonopoleEquations
namespace LocalUnitaryGauge

theorem exists_ball_gaugeTransform_of_isLocallyGaugeEquivalent {D : LocalConfiguration 2 2 RepresentationSpace} {A' : GaugePotential 2 2} {Ψ' : RealFourSpace → RepresentationSpace} (hl : D.IsLocallyGaugeEquivalent A' Ψ') {y : RealFourSpace} (hy : y ∈ D.domain) :
    ∃ r > 0, ∃ g : RealFourSpace → GaugeAmbientAlgebra 2 2, ball y r ⊆ D.domain ∧ IsSmoothUnitaryOn g (ball y r) ∧
      A' =ᶠ[𝓝 y] gaugeTransform D.frame g D.potential ∧ Ψ' =ᶠ[𝓝 y] (fun z => bifundamentalDoubletFirstRep.groupAction (g z) (D.spinor z)) ∧
      ∀ z ∈ ball y r, A' z = gaugeTransform D.frame g D.potential z ∧ Ψ' z = bifundamentalDoubletFirstRep.groupAction (g z) (D.spinor z) := by
  obtain ⟨r, hr, g, hb, hu, he⟩ := hl y hy
  have he' : ∀ z ∈ ball y r, A' z = gaugeTransform D.frame g D.potential z ∧ Ψ' z = bifundamentalDoubletFirstRep.groupAction (g z) (D.spinor z) :=
    fun z hz => ⟨(he z hz).1.symm, (he z hz).2.symm⟩
  refine ⟨r, hr, g, hb, hu, ?_, ?_, he'⟩
  · filter_upwards [ball_mem_nhds y hr] with z hz using (he' z hz).1
  · filter_upwards [ball_mem_nhds y hr] with z hz using (he' z hz).2

theorem gaugeInvariants_of_isLocallyGaugeEquivalent [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary] [Fact DoubletFirstMomentNormSqDecomp] [Fact CurvatureGaugeCovariant] [Fact GaugeInvarianceProperties] {δ₀ : ℝ} {n : RepresentationSpace → RankTwoGaugeAlgebra}
    (hT : OrbitTubularNeighborhood δ₀ n) (D : LocalConfiguration 2 2 RepresentationSpace) (f : RealFourSpace → ℝ) (hok : D.IsSmooth) :
    ∀ (A' : GaugePotential 2 2) (Ψ' : RealFourSpace → RepresentationSpace), D.IsLocallyGaugeEquivalent A' Ψ' → LocalConfiguration.IsSmooth ⟨D.domain, D.frame, A', Ψ'⟩ ∧
    (∀ ρ lam, D.IsPinnedSolution n f ρ lam → LocalConfiguration.IsPinnedSolution ⟨D.domain, D.frame, A', Ψ'⟩ n f ρ lam) ∧
    ∀ y ∈ D.domain, distSeedOrbit (Ψ' y) = distSeedOrbit (D.spinor y) ∧ ‖Ψ' y‖ = ‖D.spinor y‖ ∧ doubletFirstDefect 1 3 (Ψ' y) = doubletFirstDefect 1 3 (D.spinor y) ∧
      ‖twistedCovariantDeriv D.frame f A' Ψ' y‖ = ‖twistedCovariantDeriv D.frame f D.potential D.spinor y‖ ∧ ‖antiSelfDualFieldStrength D.frame A' y‖ = ‖antiSelfDualFieldStrength D.frame D.potential y‖ ∧
      ‖selfDualFieldStrength D.frame A' y‖ = ‖selfDualFieldStrength D.frame D.potential y‖ ∧ (∀ c, topologicalChargeDensity c (fieldStrength D.frame A' y) = topologicalChargeDensity c (fieldStrength D.frame D.potential y)) ∧
      ∀ d t, LocalConfiguration.FieldJetBound bifundamentalDoubletFirstRep ⟨D.domain, D.frame, A', Ψ'⟩ d y t ↔ D.FieldJetBound bifundamentalDoubletFirstRep d y t := by
  intro A' Ψ' hl
  have hP : bifundamentalDoubletFirstRep.IsQuaternionicUnitary := (Fact.out : BifundamentalDoubletFirstRepIsQuaternionicUnitary)
  have loc : ∀ y ∈ D.domain, ∃ r > 0, ∃ g : RealFourSpace → GaugeAmbientAlgebra 2 2, ball y r ⊆ D.domain ∧ IsSmoothUnitaryOn g (ball y r) ∧
      (D.restrict (ball y r)).IsSmooth ∧
      A' =ᶠ[𝓝 y] gaugeTransform D.frame g D.potential ∧ Ψ' =ᶠ[𝓝 y] (fun z => bifundamentalDoubletFirstRep.groupAction (g z) (D.spinor z)) ∧
      ∀ z ∈ ball y r, A' z = gaugeTransform D.frame g D.potential z ∧ Ψ' z = bifundamentalDoubletFirstRep.groupAction (g z) (D.spinor z) := by
    intro y hy
    obtain ⟨r, hr, g, hb, hu, hA, hΦ, he⟩ := exists_ball_gaugeTransform_of_isLocallyGaugeEquivalent hl hy
    exact ⟨r, hr, g, hb, hu, ⟨isSmoothOn_mono hok.frame_isSmoothOn isOpen_ball hb, hok.potential_contDiffOn.mono hb, hok.spinor_contDiffOn.mono hb⟩,
      hA, hΦ, he⟩
  have hok' : LocalConfiguration.IsSmooth ⟨D.domain, D.frame, A', Ψ'⟩ := by
    refine ⟨hok.frame_isSmoothOn, contDiffOn_of_locally_contDiffOn fun y hy => ?_,
      contDiffOn_of_locally_contDiffOn fun y hy => ?_⟩
    · obtain ⟨r, hr, g, hb, hu, hokB, -, -, he⟩ := loc y hy
      have hs := ((Fact.out : CurvatureGaugeCovariant) 2 2 D.frame _ D.potential g hokB.frame_isSmoothOn hokB.potential_contDiffOn hu).1
      exact ⟨ball y r, isOpen_ball, mem_ball_self hr,
        (hs.congr fun z hz => (he z hz).1).mono inter_subset_right⟩
    · obtain ⟨r, hr, g, hb, hu, hokB, -, -, he⟩ := loc y hy
      have hs : ContDiffOn ℝ ∞ (fun z => bifundamentalDoubletFirstRep.groupAction (g z) (D.spinor z)) (ball y r) :=
        (hP.contDiff_groupAction.comp_contDiffOn hu.contDiffOn).clm_apply hokB.spinor_contDiffOn
      exact ⟨ball y r, isOpen_ball, mem_ball_self hr,
        (hs.congr fun z hz => (he z hz).2).mono inter_subset_right⟩
  refine ⟨hok', fun ρ lam hps => ⟨hok', hps.contDiffOn_f, hps.contDiffOn_rho, hps.contDiffOn_lam, fun a x hx => ?_, fun x hx => ?_⟩,
    fun y hy => ?_⟩
  · obtain ⟨r, hr, g, hb, hu, hokB, hAe, hΦe, he⟩ := loc x hx
    obtain ⟨-, H⟩ := (Fact.out : GaugeInvarianceProperties) 2 2 RepresentationSpace bifundamentalDoubletFirstRep firstRepCouplings hP (D.restrict (ball x r)) g hokB hu
    obtain ⟨-, -, -, -, hη, -, -⟩ := H x (mem_ball_self hr)
    calc LocalConfiguration.curvatureResidual bifundamentalDoubletFirstRep firstRepCouplings ⟨D.domain, D.frame, A', Ψ'⟩ a x = bifundamentalDoubletFirstRep.curvatureResidual firstRepCouplings D.frame A' Ψ' x a := rfl
      _ = bifundamentalDoubletFirstRep.curvatureResidual firstRepCouplings D.frame (gaugeTransform D.frame g D.potential) (fun z => bifundamentalDoubletFirstRep.groupAction (g z) (D.spinor z)) x a := by
        rw [weightedDensity_congr bifundamentalDoubletFirstRep firstRepCouplings D.frame hAe hΦe]
      _ = InfinitesimalGaugeAlgebra.adjointAction (g x) (D.curvatureResidual bifundamentalDoubletFirstRep firstRepCouplings a x) := hη a
      _ = InfinitesimalGaugeAlgebra.adjointAction (g x) (curvatureEquationRhs n D.frame f ρ lam a (x, D.spinor x)) := by rw [hps.curvatureResidual_eq a x hx]
      _ = curvatureEquationRhs n D.frame f ρ lam a (x, bifundamentalDoubletFirstRep.groupAction (g x) (D.spinor x)) :=
        adjointAction_fieldEquationRhs hP hT (hu.mem_unitary x (mem_ball_self hr)) D.frame f ρ lam a x _
      _ = curvatureEquationRhs n D.frame f ρ lam a (x, Ψ' x) := by rw [(he x (mem_ball_self hr)).2]
  · obtain ⟨r, hr, g, hb, hu, hokB, hAe, hΦe, he⟩ := loc x hx
    obtain ⟨-, H⟩ := (Fact.out : GaugeInvarianceProperties) 2 2 RepresentationSpace bifundamentalDoubletFirstRep firstRepCouplings hP (D.restrict (ball x r)) g hokB hu
    obtain ⟨-, -, -, -, -, hD, -⟩ := H x (mem_ball_self hr)
    calc bifundamentalDoubletFirstRep.chiralOperator D.frame A' Ψ' x
        = bifundamentalDoubletFirstRep.chiralOperator D.frame (gaugeTransform D.frame g D.potential) (fun z => bifundamentalDoubletFirstRep.groupAction (g z) (D.spinor z)) x := firstOrderOperator_congr bifundamentalDoubletFirstRep D.frame hAe hΦe
      _ = bifundamentalDoubletFirstRep.groupAction (g x) (bifundamentalDoubletFirstRep.chiralOperator D.frame D.potential D.spinor x) := hD
      _ = bifundamentalDoubletFirstRep.groupAction (g x) (chiralEquationRhs D.frame f ρ (x, D.spinor x)) := by rw [hps.chiralOperator_eq x hx]
      _ = chiralEquationRhs D.frame f ρ (x, bifundamentalDoubletFirstRep.groupAction (g x) (D.spinor x)) := groupAction_chiralEquationRhs hP _ D.frame f ρ x _
      _ = chiralEquationRhs D.frame f ρ (x, Ψ' x) := by rw [(he x (mem_ball_self hr)).2]
  · obtain ⟨r, hr, g, hb, hu, hokB, hAe, hΦe, he⟩ := loc y hy
    have hyB : y ∈ ball y r := mem_ball_self hr
    have hgu := hu.mem_unitary y hyB
    have hΨ : Ψ' y = bifundamentalDoubletFirstRep.groupAction (g y) (D.spinor y) := (he y hyB).2
    obtain ⟨-, hF, hgd, -, -, hAdn, hcw, -⟩ := (Fact.out : CurvatureGaugeCovariant) 2 2 D.frame _ D.potential g hokB.frame_isSmoothOn hokB.potential_contDiffOn hu
    obtain ⟨-, H⟩ := (Fact.out : GaugeInvarianceProperties) 2 2 RepresentationSpace bifundamentalDoubletFirstRep firstRepCouplings hP (D.restrict (ball y r)) g hokB hu
    obtain ⟨-, hJ, -⟩ := H y hyB
    have hfs : fieldStrength D.frame A' y = fieldStrength D.frame (gaugeTransform D.frame g D.potential) y := fieldStrength_congr D.frame hAe
    have hdf : ∀ v : RepresentationSpace, bifundamentalDoubletFirstRep.weightedMomentMapNormSq firstRepCouplings v = ‖v‖ ^ 4 / 3 + doubletFirstDefect 1 3 v := fun v =>
      ((Fact.out : DoubletFirstMomentNormSqDecomp) 1 3 v).1
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hΨ]; exact (hT.distSeedOrbit_invariant (D.spinor y)).1 (g y) hgu
    · rw [hΨ]; exact hP.norm_groupAction hgu _
    · have h1 := hdf (Ψ' y)
      have h2 := hdf (D.spinor y)
      rw [hΨ, hP.weightedMomentMapNormSq_groupAction hgu, hP.norm_groupAction hgu] at h1
      rw [hΨ]; linarith
    · rw [twistedCovariantDeriv_congr D.frame f hAe hΦe]
      have hdg : DifferentiableAt ℝ g y :=
        (hu.contDiffOn.contDiffAt (isOpen_ball.mem_nhds hyB)).differentiableAt (by simp)
      have hdΦ : DifferentiableAt ℝ D.spinor y :=
        (hok.spinor_contDiffOn.contDiffAt (hok.frame_isSmoothOn.isOpen.mem_nhds hy)).differentiableAt (by simp)
      have hc : twistedCovariantDeriv D.frame f (gaugeTransform D.frame g D.potential) (fun z => bifundamentalDoubletFirstRep.groupAction (g z) (D.spinor z)) y =
          WithLp.toLp 2 fun i => bifundamentalDoubletFirstRep.groupAction (g y) (twistedCovariantDeriv D.frame f D.potential D.spinor y i) := by
        ext1 i
        exact covariantDerivAlong_groupAction (A := D.potential) hP i ((D.frame.connectionFormICoeff y i + quarterComplexGradient D.frame f y i) • bifundamentalDoubletFirstRep.quaternionMul (imaginaryUnits 0))
          (by rw [mul_smul_comm, smul_mul_assoc, hP.groupAction_commute_quaternionMul]) rfl rfl (hgd y hyB i) hdg hdΦ
      rw [hc]
      exact norm_cotangentTensor_map_of_isometry _ (hP.norm_groupAction hgu) _
    · unfold antiSelfDualFieldStrength
      rw [hfs]
      exact norm_selfDualTensor_map_of_isometry _ (hAdn y hyB) _ _ (antiSelfDualPart_adjointAction (g y) (hF y hyB))
    · unfold selfDualFieldStrength
      rw [hfs]
      exact norm_selfDualTensor_map_of_isometry _ (hAdn y hyB) _ _ (selfDualPart_adjointAction (g y) (hF y hyB))
    · intro c
      rw [hfs]; exact hcw y hyB c
    · intro d t
      exact (fieldJetBound_congr bifundamentalDoubletFirstRep (D1 := ⟨D.domain, D.frame, A', Ψ'⟩) (D2 := (D.restrict (ball y r)).applyGaugeTransform bifundamentalDoubletFirstRep g)
        rfl hAe hΦe d t).trans ((hJ d t).trans
        (fieldJetBound_congr bifundamentalDoubletFirstRep (D1 := D.restrict (ball y r)) (D2 := D) rfl (EventuallyEq.refl _ _)
          (EventuallyEq.refl _ _) d t))

end LocalUnitaryGauge
end MonopoleEquations
