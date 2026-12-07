import MonopoleEquations.ThinTubeGluing.SeedPotentialLocallyConstant
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open Set Filter Complex
noncomputable section
namespace MonopoleEquations
namespace RotatedPowerFrameChange
open PlanarFieldEquations DeckPeriodicTubeSolutions FieldPullbackCovariance

theorem diagonalFrameChange_arg_eq_branchedFrameChange {x : RealFourSpace} (hu : planeComplexCoord x ≠ 0) : diagonalFrameChange (arg (planeComplexCoord x)) x = branchedFrameChange baseType (planeComplexCoord x) := by
  rw [diagonalFrameChange, rotatedHalfArg_arg hu, branchedFrameChange, torusExp_baseType]
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ rfl))
  funext i; fin_cases i <;> simp [diagonalGaugeElement] <;> congr 1 <;> ring

theorem gaugePart_diagonalFrameChange (β : ℝ) : SpinGaugeMonoid.gaugePart (diagonalFrameChange β) = fun y => torusExp (-(3 / 2 : ℝ) • baseType) (2 * rotatedHalfArg β (planeComplexCoord y)) := by
  funext y; rw [torusExp_baseType]
  refine Prod.ext ?_ rfl
  funext i; fin_cases i <;> simp [SpinGaugeMonoid.gaugePart, diagonalFrameChange, diagonalGaugeElement] <;> congr 1 <;> ring

theorem complexCoord_basisVector_zero (x : RealFourSpace) : planeComplexCoord (branchedCoverMetric.orthonormalFrame.basisVector 0 x) = (Real.exp (-branchedCoverMetric.logConformalFactor (planeComplexCoord x)) : ℂ) := by
  apply Complex.ext <;> simp [Frame.basisVector, WarpedMetric.orthonormalFrame, WarpedMetric.frameScales, planeComplexCoord, -Complex.ofReal_exp]

theorem complexCoord_basisVector_one (x : RealFourSpace) : planeComplexCoord (branchedCoverMetric.orthonormalFrame.basisVector 1 x) = 0 := by
  apply Complex.ext <;> simp [Frame.basisVector, WarpedMetric.orthonormalFrame, WarpedMetric.frameScales, planeComplexCoord, -Complex.ofReal_exp]

theorem complexCoord_basisVector_two (x : RealFourSpace) : planeComplexCoord (branchedCoverMetric.orthonormalFrame.basisVector 2 x) = (Real.exp (-branchedCoverMetric.logConformalFactor (planeComplexCoord x)) : ℂ) * Complex.I := by
  apply Complex.ext <;> simp [Frame.basisVector, WarpedMetric.orthonormalFrame, WarpedMetric.frameScales, planeComplexCoord, -Complex.ofReal_exp]

theorem complexCoord_basisVector_three (x : RealFourSpace) : planeComplexCoord (branchedCoverMetric.orthonormalFrame.basisVector 3 x) = 0 := by
  apply Complex.ext <;> simp [Frame.basisVector, WarpedMetric.orthonormalFrame, WarpedMetric.frameScales, planeComplexCoord, -Complex.ofReal_exp]

theorem two_mul_rotatedHalfArg_eq (β : ℝ) (v : ℂ) :
    2 * rotatedHalfArg β v = β + (Complex.log (v * Complex.exp (-β * Complex.I))).im := by
  rw [rotatedHalfArg, Complex.log_im]; ring

def fderivArgComplexCoord (x : RealFourSpace) : RealFourSpace →L[ℝ] ℝ :=
  Complex.imCLM.comp (((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (planeComplexCoord x)⁻¹).restrictScalars ℝ).comp complexCoordCLM)

theorem fderivArgComplexCoord_apply (x w : RealFourSpace) : fderivArgComplexCoord x w = (planeComplexCoord w * (planeComplexCoord x)⁻¹).im := by
  simp [fderivArgComplexCoord, complexCoordCLM_apply]

theorem hasFDerivAt_two_mul_rotatedHalfArg {β : ℝ} {x : RealFourSpace} (hx : planeComplexCoord x ∈ rotatedHalfPlane β) :
    HasFDerivAt (fun y => 2 * rotatedHalfArg β (planeComplexCoord y)) (fderivArgComplexCoord x) x := by
  set c := Complex.exp (-β * Complex.I) with hcdef
  have hc : c ≠ 0 := Complex.exp_ne_zero _
  have hsl : planeComplexCoord x * c ∈ slitPlane := mul_exp_neg_mem_slitPlane_of_mem_rotatedHalfPlane hx
  have h1 : HasDerivAt (fun v : ℂ => Complex.log (v * c)) ((planeComplexCoord x)⁻¹) (planeComplexCoord x) := by
    have := (Complex.hasStrictDerivAt_log hsl).hasDerivAt.comp (planeComplexCoord x) ((hasDerivAt_id (planeComplexCoord x)).mul_const c)
    have e : (planeComplexCoord x * c)⁻¹ * (1 * c) = (planeComplexCoord x)⁻¹ := by
      rw [one_mul, mul_inv, mul_assoc, inv_mul_cancel₀ hc, mul_one]
    rw [e] at this
    exact this
  have h2 := h1.hasFDerivAt.restrictScalars ℝ
  have h3 := (Complex.imCLM.hasFDerivAt).comp (planeComplexCoord x) h2
  have hp : HasFDerivAt planeComplexCoord complexCoordCLM x := by rw [complexCoord_eq_coe_complexCoordCLM]; exact complexCoordCLM.hasFDerivAt
  have h4 := (h3.comp x hp).const_add β
  have e : (fun y => 2 * rotatedHalfArg β (planeComplexCoord y)) =
      fun y => β + ((Complex.imCLM ∘ fun v : ℂ => Complex.log (v * c)) ∘ planeComplexCoord) y := by
    funext y; rw [two_mul_rotatedHalfArg_eq]; rfl
  rw [e]; exact h4

theorem directionalDeriv_gaugePart_mul_star {β : ℝ} {x : RealFourSpace} (hx : planeComplexCoord x ∈ rotatedHalfPlane β) (i : Fin 4) :
    branchedCoverMetric.orthonormalFrame.directionalDeriv i (SpinGaugeMonoid.gaugePart (diagonalFrameChange β)) x * star (SpinGaugeMonoid.gaugePart (diagonalFrameChange β) x) =
      fderivArgComplexCoord x (branchedCoverMetric.orthonormalFrame.basisVector i x) • InfinitesimalGaugeAlgebra.toGaugeAlgebra (torusVector (-(3 / 2 : ℝ) • baseType)) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hU, -, -, hD, -⟩ := WarpedFrameAndMetricProperties.frameChangeActionProperties_holds
  rw [gaugePart_diagonalFrameChange]
  have hg := (hD (-(3 / 2 : ℝ) • baseType) (2 * rotatedHalfArg β (planeComplexCoord x))).hasFDerivAt.comp x (hasFDerivAt_two_mul_rotatedHalfArg hx)
  have hg' : HasFDerivAt (fun y => torusExp (-(3 / 2 : ℝ) • baseType) (2 * rotatedHalfArg β (planeComplexCoord y))) _ x := hg
  simp only [Frame.directionalDeriv]
  rw [hg'.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply]
  rw [smul_mul_assoc, mul_assoc, Unitary.mul_star_self_of_mem (hU _ _), mul_one]

theorem gaugeTransform_apply_eq_adjointAction_sub (e : Frame) (g : RealFourSpace → GaugeAmbientAlgebra 2 2) (A : GaugePotential 2 2) (x : RealFourSpace) (i : Fin 4) :
    gaugeTransform e g A x i = InfinitesimalGaugeAlgebra.adjointAction (g x) (A x i) - InfinitesimalGaugeAlgebra.ofGaugeAlgebra (e.directionalDeriv i g x * star (g x)) := rfl

theorem torusVector_smul (a : ℝ) (y : Fin 4 → ℝ) : torusVector (a • y) = a • torusVector y := by
  simp only [torusVector, Pi.smul_apply, smul_eq_mul, mul_smul, smul_add]

theorem fieldSpace_ext {v v' : FieldSpace} (h0 : v.fst 0 = v'.fst 0) (h1 : v.fst 1 = v'.fst 1) (h2 : v.fst 2 = v'.fst 2)
    (h3 : v.fst 3 = v'.fst 3) (hs : v.snd = v'.snd) : v = v' := by
  have hf : v.fst = v'.fst := by
    apply PiLp.ext; intro i; fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact h3
  exact WithLp.ofLp_injective 2 (Prod.ext hf hs)

theorem adjointAction_cotangentTensorMap_id (O : RealFourSpace →L[ℝ] RealFourSpace) (G : GaugeAmbientAlgebra 2 2) (w : CotangentTensor (InfinitesimalGaugeAlgebra 2 2)) (i : Fin 4) :
    InfinitesimalGaugeAlgebra.adjointAction G (pullbackTensorMap O (ContinuousLinearMap.id ℝ _) w i) = pullbackTensorMap O (InfinitesimalGaugeAlgebra.adjointAction G) w i := by
  have key : ∀ (κ : InfinitesimalGaugeAlgebra 2 2 →L[ℝ] InfinitesimalGaugeAlgebra 2 2),
      pullbackTensorMap O κ w i = ∑ j, O (EuclideanSpace.single i 1) j • κ (w j) := by
    intro κ
    simp [pullbackTensorMap, piLpProj]
  rw [key, key]
  simp [map_sum, map_smul]

theorem toBranchedFrame_fst (u : ℂ) (i : Fin 4) : (toBranchedFrame baseType hyperbolicProductSeed u).fst i = (fieldSymmetryAction (branchedFrameChange baseType u) (hyperbolicProductSeed (threeHalvesPow u))).fst i +
    (![(-(Real.exp (-branchedCoverMetric.logConformalFactor u) * u.im / ‖u‖ ^ 2)) • torusVector ((3 / 2 : ℝ) • baseType), 0,
      (Real.exp (-branchedCoverMetric.logConformalFactor u) * u.re / ‖u‖ ^ 2) • torusVector ((3 / 2 : ℝ) • baseType), 0] : Fin 4 → InfinitesimalGaugeAlgebra 2 2) i := rfl

theorem toBranchedFrame_snd (u : ℂ) : (toBranchedFrame baseType hyperbolicProductSeed u).snd = bifundamentalDoubletFirstRep.positiveAction (branchedFrameChange baseType u) firstRepBasePointAtOne := by
  show bifundamentalDoubletFirstRep.positiveAction (branchedFrameChange baseType u) (hyperbolicProductSeed (threeHalvesPow u)).snd + 0 = _
  rw [add_zero]; rfl

theorem transitionPotential_liftedPotential_seed_apply {x : RealFourSpace} (hu : planeComplexCoord x ≠ 0) (i : Fin 4) :
    transitionPotential branchedCoverMetric.orthonormalFrame (fiberwiseExtension (rotatedThreeHalvesPow (arg (planeComplexCoord x)))) (diagonalFrameChange (arg (planeComplexCoord x))) (liftedPotential hyperbolicProductSeed) x i =
      (fieldSymmetryAction (branchedFrameChange baseType (planeComplexCoord x)) (hyperbolicProductSeed (threeHalvesPow (planeComplexCoord x)))).fst i -
        fderivArgComplexCoord x (branchedCoverMetric.orthonormalFrame.basisVector i x) • torusVector (-(3 / 2 : ℝ) • baseType) := by
  have hk := diagonalFrameChange_arg_eq_branchedFrameChange hu
  have hz : planeComplexCoord (fiberwiseExtension (rotatedThreeHalvesPow (arg (planeComplexCoord x))) x) = threeHalvesPow (planeComplexCoord x) := by rw [complexCoord_fiberwiseExtension, rotatedThreeHalvesPow_arg hu]
  rw [transitionPotential, gaugeTransform_apply_eq_adjointAction_sub, directionalDeriv_gaugePart_mul_star (mem_rotatedHalfPlane_arg hu), map_smul, InfinitesimalGaugeAlgebra.ofGaugeAlgebra_toGaugeAlgebra]
  congr 1
  show InfinitesimalGaugeAlgebra.adjointAction (diagonalFrameChange (arg (planeComplexCoord x)) x).2.2 (pullbackTensorMap (SpinGaugeMonoid.frameChange (diagonalFrameChange (arg (planeComplexCoord x))) x) (ContinuousLinearMap.id ℝ _)
    ((hyperbolicProductSeed (planeComplexCoord (fiberwiseExtension (rotatedThreeHalvesPow (arg (planeComplexCoord x))) x))).fst) i) = _
  rw [adjointAction_cotangentTensorMap_id, hz]
  simp only [SpinGaugeMonoid.frameChange, hk]
  rfl

theorem inv_im_eq_neg_im_div_norm_sq (u : ℂ) : (u⁻¹).im = -u.im / ‖u‖ ^ 2 := by
  rw [Complex.inv_im, Complex.normSq_eq_norm_sq]

theorem inv_re_eq_re_div_norm_sq (u : ℂ) : (u⁻¹).re = u.re / ‖u‖ ^ 2 := by
  rw [Complex.inv_re, Complex.normSq_eq_norm_sq]

theorem toLp_transitionPotential_seed_eq_toBranchedFrame {x : RealFourSpace} (hu : planeComplexCoord x ≠ 0) :
    (WithLp.toLp 2 (transitionPotential branchedCoverMetric.orthonormalFrame (fiberwiseExtension (rotatedThreeHalvesPow (arg (planeComplexCoord x)))) (diagonalFrameChange (arg (planeComplexCoord x))) (liftedPotential hyperbolicProductSeed) x,
      bifundamentalDoubletFirstRep.positiveAction (diagonalFrameChange (arg (planeComplexCoord x)) x) firstRepBasePointAtOne) : FieldSpace) = toBranchedFrame baseType hyperbolicProductSeed (planeComplexCoord x) := by
  have hY : torusVector (-(3 / 2 : ℝ) • baseType) = (-(3 / 2 : ℝ)) • torusVector baseType := torusVector_smul _ _
  have hY' : torusVector ((3 / 2 : ℝ) • baseType) = (3 / 2 : ℝ) • torusVector baseType := torusVector_smul _ _
  apply fieldSpace_ext
  · show transitionPotential _ _ _ _ x 0 = _
    rw [transitionPotential_liftedPotential_seed_apply hu, toBranchedFrame_fst, fderivArgComplexCoord_apply, complexCoord_basisVector_zero, hY, hY']
    simp only [Matrix.cons_val_zero]
    rw [sub_eq_add_neg, smul_smul, smul_smul, ← neg_smul]
    congr 2
    rw [Complex.im_ofReal_mul, inv_im_eq_neg_im_div_norm_sq]
    ring
  · show transitionPotential _ _ _ _ x 1 = _
    rw [transitionPotential_liftedPotential_seed_apply hu, toBranchedFrame_fst, fderivArgComplexCoord_apply, complexCoord_basisVector_one]
    simp
  · show transitionPotential _ _ _ _ x 2 = _
    rw [transitionPotential_liftedPotential_seed_apply hu, toBranchedFrame_fst, fderivArgComplexCoord_apply, complexCoord_basisVector_two, hY, hY']
    simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Matrix.cons_val_one]
    rw [sub_eq_add_neg, smul_smul, smul_smul, ← neg_smul]
    congr 2
    rw [mul_assoc, Complex.im_ofReal_mul, Complex.I_mul_im, inv_re_eq_re_div_norm_sq]
    ring
  · show transitionPotential _ _ _ _ x 3 = _
    rw [transitionPotential_liftedPotential_seed_apply hu, toBranchedFrame_fst, fderivArgComplexCoord_apply, complexCoord_basisVector_three]
    simp
  · show bifundamentalDoubletFirstRep.positiveAction _ firstRepBasePointAtOne = _
    rw [toBranchedFrame_snd, diagonalFrameChange_arg_eq_branchedFrameChange hu]

end RotatedPowerFrameChange
end MonopoleEquations
