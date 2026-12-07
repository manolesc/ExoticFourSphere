import MonopoleEquations.PhaseTransitionEnergy.DiagonalQuaternionPotentialSmoothness
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open Set
noncomputable section
namespace MonopoleEquations
namespace DiagonalQuaternionPotential

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X} {P : QuaternionicRepresentation 2 2 RepresentationSpace}
  {B : LiftedPrincipalBundle P 𝒜}

theorem interpolatedPotential_eq_transitionPotential (hTC : ConnectionTransitionCovariance) (hIA : LocalIsometryNaturality) (hA : 𝒜.IsAdmissible) (M : CompatibleMetric B) {Ω : Set X}
    {ζ f : X → ℝ} (hD : B.HasDiagonalTransitions) (hΩ : IsOpen Ω) (hN : B.NormalizesImagIOn Ω) (hsupp : tsupport ζ ⊆ Ω)
    (hf : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ f) (a b : Fin 𝒜.numCharts) (x : RealFourSpace) (hx : x ∈ 𝒜.overlap a b) :
    (M.frame a).selfDualConnectionPotential x + 𝒜.localize ζ a x • (M.frame a).reducedPotentialDifference ((M.frame a).scaledComplexGradient (1 / 4) (𝒜.localize f a)) x =
    transitionPotential (M.frame a) (𝒜.transition a b) (B.liftedTransition a b) (fun y => (M.frame b).selfDualConnectionPotential y +
      𝒜.localize ζ b y • (M.frame b).reducedPotentialDifference ((M.frame b).scaledComplexGradient (1 / 4) (𝒜.localize f b)) y) x := by
  set e := M.frame a with he_def
  set e' := M.frame b with he'_def
  set k := B.liftedTransition a b with hk_def
  set ψ := 𝒜.transition a b with hψ_def
  set p := (k x).1 with hp_def
  set q := (k x).2.1 with hq_def
  set Pf : RealFourSpace → ℍ := fun y => (k y).1 with hPf_def
  have hTr : IsTransition e (𝒜.overlap a b) e' (𝒜.chartTarget b) ψ k := M.isTransition a b
  have hov : 𝒜.overlap a b ∈ 𝓝 x := (hA.isOpen_overlap a b).mem_nhds hx
  have hkd : DifferentiableAt ℝ k x :=
    ((B.contDiffOn_liftedTransition a b).differentiableOn (by simp) x hx).differentiableAt hov
  have hPd : DifferentiableAt ℝ Pf x := hkd.fst
  have hp : ‖p‖ = 1 := norm_fst_eq_one_of_mem_unitary (B.liftedTransition_mem_unitary a b x hx)
  have hkx : k x = diagonalGaugeElement p q := hD a b x hx
  have hg : SpinGaugeMonoid.gaugePart k x = ((![p, p] : Fin 2 → ℍ), (1 : Fin 2 → ℂ)) := by
    show (k x).2.2 = _
    rw [hkx]; rfl
  have hgev : SpinGaugeMonoid.gaugePart k =ᶠ[𝓝 x] fun y => (((![Pf y, Pf y] : Fin 2 → ℍ), (1 : Fin 2 → ℂ)) : GaugeAmbientAlgebra 2 2) := by
    filter_upwards [hov] with y hy
    exact congrArg (fun t : SpinGaugeMonoid 2 2 => t.2.2) (hD a b y hy)
  have hdg : ∀ i, e.directionalDeriv i (SpinGaugeMonoid.gaugePart k) x = ((![e.directionalDeriv i Pf x, e.directionalDeriv i Pf x] : Fin 2 → ℍ), (0 : Fin 2 → ℂ)) :=
    fun i => by
      rw [← directionalDeriv_diagonal_pair e i hPd]
      unfold Frame.directionalDeriv; rw [hgev.fderiv_eq]
  have hO : ∀ i j, SpinGaugeMonoid.frameChange k x (EuclideanSpace.single i 1) j = leftRightMulMatrix p q i j := fun i j => leftRightMulCLM_star_single_apply p q i j
  have hζx : 𝒜.localize ζ a x = 𝒜.localize ζ b (ψ x) := hA.isCompatible_localize ζ a b x hx
  have hψx : ψ x ∈ 𝒜.chartTarget b := hTr.isLocalIsometry.mapsTo hx
  have hfbd : DifferentiableAt ℝ (𝒜.localize f b) (ψ x) :=
    ((hA.isSmooth_localize hf b).differentiableOn (by simp) _ hψx).differentiableAt ((hA.isOpen_chartTarget b).mem_nhds hψx)
  have hfev : 𝒜.localize f a =ᶠ[𝓝 x] fun y => 𝒜.localize f b (ψ y) := by
    filter_upwards [hov] with y hy; exact hA.isCompatible_localize f a b y hy
  have hcov : ∀ i, covariantDeriv e (0 : Connection ℝ) (𝒜.localize f a) x i =
      ∑ j, leftRightMulMatrix p q i j * covariantDeriv e' (0 : Connection ℝ) (𝒜.localize f b) (ψ x) j := by
    intro i
    have h1 := hIA.directionalDeriv_comp hTr.isLocalIsometry x hx hfbd i
    have h2 : e.directionalDeriv i (𝒜.localize f a) x = e.directionalDeriv i (fun y => 𝒜.localize f b (ψ y)) x := by
      unfold Frame.directionalDeriv; rw [hfev.fderiv_eq]
    simp only [covariantDeriv, covariantDerivAlong, PiLp.toLp_apply, Pi.zero_apply, ContinuousLinearMap.zero_apply, add_zero]
    rw [h2, h1]
    simp only [hO, smul_eq_mul]
  have hθ : NormalizesImagI p → ∀ i, e.scaledComplexGradient (1 / 4) (𝒜.localize f a) x i =
      conjImMatrix p 0 0 * ∑ j, leftRightMulMatrix p q i j * e'.scaledComplexGradient (1 / 4) (𝒜.localize f b) (ψ x) j := by
    intro hNp i
    simp only [Frame.scaledComplexGradient, PiLp.smul_apply, smul_eq_mul, complexStructure_apply, hcov]
    rw [complexStructure_comm_leftRightMulMatrix_of_normalizesImagI q hNp hp]
    set T := fun j => ∑ n, leftRightMulMatrix (imaginaryUnits 0) 1 j n * covariantDeriv e' (0 : Connection ℝ) (𝒜.localize f b) (ψ x) n
    rw [show ∑ j, leftRightMulMatrix p q i j * (-(1 / 4 : ℝ) * T j) = -(1 / 4 : ℝ) * ∑ j, leftRightMulMatrix p q i j * T j by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring]
    ring
  ext i : 1
  rw [selfDualConnectionPotential_add_smul_reducedPotentialDifference]
  have hA' : (fun y => e'.selfDualConnectionPotential y + 𝒜.localize ζ b y • e'.reducedPotentialDifference (e'.scaledComplexGradient (1 / 4) (𝒜.localize f b)) y) =
      fun y => WithLp.toLp 2 fun j => diagonalQuaternionInclusion (e'.selfDualConnectionForm y j +
        𝒜.localize ζ b y • (e'.scaledComplexGradient (1 / 4) (𝒜.localize f b) y j • imaginaryUnits 0 - e'.connectionFormJKPart y j)) :=
    funext fun y => selfDualConnectionPotential_add_smul_reducedPotentialDifference _ _ _ _
  rw [hA']
  simp only [PiLp.toLp_apply, transitionPotential, gaugeTransform, pullbackPotential]
  rw [cotangentTensorMap_diagonalQuaternionInclusion, hg, hdg i, adjointAction_diagonalQuaternionInclusion, ofGaugeAlgebra_diagonal_mul_star, ← map_sub]
  apply diagonalQuaternionInclusion_eq_of_imCoords_eq
  have hspin := (hTC.connectionForm_eq_of_isTransition hTr x hx i).1
  simp only [hO] at hspin ⊢
  rw [sum_smul_add_smul, ← hζx]
  refine imCoords_add_smul_eq_conj_sub hspin ?_
  by_cases hz : 𝒜.localize ζ a x = 0
  · exact Or.inl hz
  right
  have hxU : x ∈ 𝒜.chartTargetOver Ω a := ⟨hA.overlap_subset a b hx, hsupp (subset_tsupport _ hz)⟩
  have hNev : ∀ᶠ y in 𝓝 x, NormalizesImagI (Pf y) :=
    Filter.mem_of_superset (((hA.isOpen_overlap a b).inter (hA.isOpen_chartImage Ω hΩ a)).mem_nhds ⟨hx, hxU⟩)
      fun y hy => hN a b y hy
  have hNp : NormalizesImagI p := hNev.self_of_nhds
  obtain ⟨hD1, hD2⟩ := fderiv_mul_star_imJ_imK_eq_zero hPd hNev hp (e.basisVector i x)
  simp only [connectionFormJKPart_apply, sum_smul_smul_imaginaryUnits_sub_eq]
  rw [hθ hNp i, hspin]
  exact imCoords_reduced_eq_imCoords_conj_of_normalizesImagI _ hNp hD1 hD2

end
end DiagonalQuaternionPotential

theorem interpolatedPotentialIsConnection_holds [Fact ConnectionTransitionCovariance] [Fact LocalIsometryNaturality] [Fact AtlasPropertiesHold] : InterpolatedPotentialIsConnection := by
  intro X _ _ _ _ _ 𝒜 P B M Ω ζ f _ hD hΩ hN hζ hsupp hf
  have hA : 𝒜.IsAdmissible := (Fact.out (p := AtlasPropertiesHold)) 𝒜
  exact ⟨fun a => DiagonalQuaternionPotential.contDiffOn_selfDualConnectionPotential_add_smul (M.frame_isSmoothOn a) (hA.isSmooth_localize hζ a) (hA.isSmooth_localize hf a),
    fun a b x hx => DiagonalQuaternionPotential.interpolatedPotential_eq_transitionPotential Fact.out Fact.out hA M hD hΩ hN hsupp hf a b x hx⟩

instance instFactLevelPotential [Fact ConnectionTransitionCovariance] [Fact LocalIsometryNaturality] [Fact AtlasPropertiesHold] :
    Fact InterpolatedPotentialIsConnection := ⟨interpolatedPotentialIsConnection_holds⟩

end MonopoleEquations
