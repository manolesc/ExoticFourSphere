import MonopoleEquations.ConnectionsAndCurvature.TransitionImaginaryTensorPullback
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace TransitionConnectionCovariance
variable {r s : ℕ}

theorem contDiffOn_transitionPotential [Fact LocalIsometryNaturality] {e e' : Frame} {U U' : Set RealFourSpace} {ψ : RealFourSpace → RealFourSpace}
    {k : RealFourSpace → SpinGaugeMonoid r s} {A' : GaugePotential r s} (h : IsTransition e U e' U' ψ k) (hA' : ContDiffOn ℝ ∞ A' U') :
    ContDiffOn ℝ ∞ (transitionPotential e ψ k A') U := by
  have he := h.isLocalIsometry.source_smoothOn
  have hO : ContDiffOn ℝ ∞ (SpinGaugeMonoid.frameChange k) U := (Fact.out : LocalIsometryNaturality).contDiffOn_frameChange h.isLocalIsometry
  have hg : ContDiffOn ℝ ∞ (SpinGaugeMonoid.gaugePart k) U :=
    (contDiff_snd.comp contDiff_snd).comp_contDiffOn h.contDiffOn
  have hAψ : ContDiffOn ℝ ∞ (fun x => A' (ψ x)) U := hA'.comp h.isLocalIsometry.contDiffOn h.isLocalIsometry.mapsTo
  have hp : ∀ i, ContDiffOn ℝ ∞ (fun x => pullbackPotential A' ψ (SpinGaugeMonoid.frameChange k) x i) U := fun i => by
    simp only [pullbackPotential, cotangentTensorMap_apply, ContinuousLinearMap.id_apply]
    exact ContDiffOn.sum fun j _ =>
      ((EuclideanSpace.proj j : RealFourSpace →L[ℝ] ℝ).contDiff.comp_contDiffOn
        (hO.clm_apply contDiffOn_const)).smul (contDiffOn_piLp_iff.1 hAψ j)
  unfold transitionPotential gaugeTransform
  exact contDiffOn_toLp fun i =>
    ((InfinitesimalGaugeAlgebra.contDiff_adjointAction.comp_contDiffOn hg).clm_apply (hp i)).sub
      (InfinitesimalGaugeAlgebra.ofGaugeAlgebra.contDiff.comp_contDiffOn ((he.contDiffOn_directionalDeriv hg i).mul
        ((GaugeAlgebraBracketFormulas.starCLM : GaugeAmbientAlgebra r s →L[ℝ] GaugeAmbientAlgebra r s).contDiff.comp_contDiffOn hg)))

theorem isTransition_gauge_and_potential_eq [Fact LeftRightMulIsDoubleCover] {e : Frame} {U : Set RealFourSpace} {g : RealFourSpace → GaugeAmbientAlgebra r s} (he : e.IsSmoothOn U)
    (hg : ContDiffOn ℝ ∞ g U) (hu : ∀ x ∈ U, g x ∈ unitary (GaugeAmbientAlgebra r s)) :
    IsTransition e U e U id (fun x => (1, 1, g x)) ∧
      ∀ A : GaugePotential r s, transitionPotential e id (fun x => (1, 1, g x)) A = gaugeTransform e g A := by
  have hact : leftRightMulCLM 1 1 = 1 := (Fact.out : LeftRightMulIsDoubleCover).2.1
  have hO : ∀ x, SpinGaugeMonoid.frameChange (fun x => ((1 : ℍ), (1 : ℍ), g x)) x = 1 := fun x => by
    simp [SpinGaugeMonoid.frameChange, hact]
  refine ⟨⟨⟨he, he, contDiffOn_id, Set.mapsTo_id _, fun x _ v => by simp [hO], fun x _ => ?_⟩,
    contDiffOn_const.prodMk (contDiffOn_const.prodMk hg), fun x hx => ?_⟩, fun A => ?_⟩
  · rw [hO, fderiv_id]; rfl
  · have h1 := Unitary.mem_iff.1 (hu x hx)
    rw [Unitary.mem_iff]
    exact ⟨Prod.ext (by simp) (Prod.ext (by simp) h1.1),
      Prod.ext (by simp) (Prod.ext (by simp) h1.2)⟩
  · funext x
    have hp : pullbackPotential A id (SpinGaugeMonoid.frameChange fun x => ((1 : ℍ), (1 : ℍ), g x)) = A := by
      funext y; ext j; simp only [pullbackPotential, hO, cotangentTensorMap_one_apply]; rfl
    simp only [transitionPotential, hp]
    rfl

end TransitionConnectionCovariance

open TransitionConnectionCovariance in
theorem transitionCovariance [Fact LocalIsometryNaturality] [Fact TwoFormDecomposition] [Fact LeftRightMulIsDoubleCover] : ConnectionTransitionCovariance where
  isParallel_pullback_spinor_adjoint := fun {r s V} _ _ {P e e' U U' ψ k A A'} hP h hA => by
    have hu : ∀ x ∈ U, _ := fun x hx => mul_star_eq_one_of_mem_unitary (h.mem_unitary x hx)
    exact ⟨isParallel_quaternionMul_add_infinitesimalAction P hP h hA (ContinuousLinearMap.fst ℝ ℍ (ℍ × GaugeAmbientAlgebra r s)) e.selfDualConnectionForm e'.selfDualConnectionForm
        (fun x hx => (hu x hx).2.1) (fun x hx i => (connectionForms_eq_of_isTransition h hx i).1),
      isParallel_quaternionMul_add_infinitesimalAction P hP h hA ((ContinuousLinearMap.fst ℝ ℍ (GaugeAmbientAlgebra r s)).comp
          (ContinuousLinearMap.snd ℝ ℍ (ℍ × GaugeAmbientAlgebra r s))) e.antiSelfDualConnectionForm e'.antiSelfDualConnectionForm
        (fun x hx => (hu x hx).2.2.2) (fun x hx i => (connectionForms_eq_of_isTransition h hx i).2),
      isParallel_adjointConnection_pullback h hA⟩
  isParallel_pullback_selfDualTensor := fun {r s W W'} _ _ _ _ {e e' U U' ψ k Γ Γ' κ} h hκ => by
    have hu : ∀ x ∈ U, _ := fun x hx => mul_star_eq_one_of_mem_unitary (h.mem_unitary x hx)
    exact ⟨isParallel_imaginaryTensor_pullback h hκ (ContinuousLinearMap.fst ℝ ℍ (ℍ × GaugeAmbientAlgebra r s)) e.selfDualConnectionForm e'.selfDualConnectionForm
        (fun x hx => ⟨(hu x hx).1, (hu x hx).2.1⟩) (fun x hx i => (connectionForms_eq_of_isTransition h hx i).1),
      isParallel_imaginaryTensor_pullback h hκ ((ContinuousLinearMap.fst ℝ ℍ (GaugeAmbientAlgebra r s)).comp
          (ContinuousLinearMap.snd ℝ ℍ (ℍ × GaugeAmbientAlgebra r s))) e.antiSelfDualConnectionForm e'.antiSelfDualConnectionForm
        (fun x hx => ⟨(hu x hx).2.2.1, (hu x hx).2.2.2⟩) (fun x hx i => (connectionForms_eq_of_isTransition h hx i).2)⟩
  connectionForm_eq_of_isTransition := fun h x hx i => connectionForms_eq_of_isTransition h hx i
  contDiffOn_transitionPotential := fun h hA' => contDiffOn_transitionPotential h hA'
  gaugeTransform_isTransition := fun he hg hu => isTransition_gauge_and_potential_eq he hg hu

instance instFactTransitionCovariance [Fact LocalIsometryNaturality] [Fact TwoFormDecomposition] [Fact LeftRightMulIsDoubleCover] :
    Fact ConnectionTransitionCovariance := ⟨transitionCovariance⟩

end MonopoleEquations
