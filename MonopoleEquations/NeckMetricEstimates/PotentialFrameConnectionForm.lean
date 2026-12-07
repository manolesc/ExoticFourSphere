import MonopoleEquations.NeckMetricEstimates.PotentialFrameDerivativeIdentities
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open Filter
noncomputable section
namespace MonopoleEquations
namespace PotentialFrameComplexStructure
open ParallelComplexStructureCurvature

variable {u : RealFourSpace → ℝ} {U : Set RealFourSpace} {x : RealFourSpace}

theorem isSmoothNear_of_contDiffOn (hU : IsOpen U) (hu : ContDiffOn ℝ ∞ u U) (hx : x ∈ U) : IsSmoothNear u x := by
  filter_upwards [hU.mem_nhds hx] with y hy
  exact hu.contDiffAt (hU.mem_nhds hy)

theorem potentialFrame_isSmoothOn [Fact ComplexSecondDerivCalculus] [Fact InverseSqrtProperties] (hU : IsOpen U) (hu : ContDiffOn ℝ ∞ u U)
    (hp : ∀ x ∈ U, complexSecondDeriv u x ∈ posDefOperators) : (potentialFrame u).IsSmoothOn U := by
  refine ⟨hU, ?_, fun x hx => ((Fact.out : InverseSqrtProperties).isInvertible_invSqrt_of_mem _ (hp x hx)).1⟩
  have hl : ContDiffOn ℝ ∞ (complexSecondDeriv u) U := fun x hx =>
    ((Fact.out : ComplexSecondDerivCalculus).isSmoothNear_complexSecondDeriv (isSmoothNear_of_contDiffOn hU hu hx)).self_of_nhds.contDiffWithinAt
  exact (Fact.out : InverseSqrtProperties).invSqrt_spec.1.comp hl fun x hx => (hp x hx).2

theorem potentialFrame_apply_complexStructure [Fact ComplexSecondDerivCalculus] [Fact InverseSqrtProperties] (hU : IsOpen U) (hu : ContDiffOn ℝ ∞ u U)
    (hp : ∀ x ∈ U, complexSecondDeriv u x ∈ posDefOperators) (hx : x ∈ U) (v : RealFourSpace) : potentialFrame u x (complexStructure v) = complexStructure (potentialFrame u x v) :=
  (Fact.out : InverseSqrtProperties).invSqrt_comm_of_comm _ (hp x hx) ((Fact.out : ComplexSecondDerivCalculus).complexSecondDeriv_selfAdjoint_complexLinear (isSmoothNear_of_contDiffOn hU hu hx)).2 v

theorem inner_potentialFrame_apply_comm [Fact InverseSqrtProperties] (hp : ∀ x ∈ U, complexSecondDeriv u x ∈ posDefOperators) (hx : x ∈ U) (v w : RealFourSpace) :
    ⟪potentialFrame u x v, w⟫ = ⟪v, potentialFrame u x w⟫ := ((Fact.out : InverseSqrtProperties).invSqrt_spec.2 _ (hp x hx)).1.1 v w

theorem connectionCoeff_potentialFrame_eq [Fact ConnectionCoeffCoordinateFormula] [Fact ComplexSecondDerivCalculus] [Fact InverseSqrtProperties] (hU : IsOpen U) (hu : ContDiffOn ℝ ∞ u U)
    (hp : ∀ x ∈ U, complexSecondDeriv u x ∈ posDefOperators) (hx : x ∈ U) (i j k : Fin 4) :
    let e := potentialFrame u
    let T := thirdFDeriv u x
    e.connectionCoeff i j k x = e.coframe x (fderiv ℝ e x (e.basisVector i x) (stdBasisVector j)) k +
      (T (e.basisVector i x) (e.basisVector j x) (e.basisVector k x) + T (e.basisVector i x) (complexStructure (e.basisVector j x)) (complexStructure (e.basisVector k x)) +
        T (complexStructure (e.basisVector i x)) (e.basisVector j x) (complexStructure (e.basisVector k x)) - T (complexStructure (e.basisVector i x)) (e.basisVector k x) (complexStructure (e.basisVector j x))) / 4 := by
  intro e T
  have he : e.IsSmoothOn U := potentialFrame_isSmoothOn hU hu hp
  have hs := isSmoothNear_of_contDiffOn hU hu hx
  have h0 : ContDiffAt ℝ ∞ u x := hs.self_of_nhds
  have hg : ∀ v w Z, fderiv ℝ (fun y => ⟪e.coframe y v, e.coframe y w⟫) x Z =
      (T Z v w + T Z (complexStructure v) (complexStructure w)) / 2 := by
    intro v w Z
    rw [← fderiv_inner_complexSecondDeriv hs]
    have : (fun y => ⟪e.coframe y v, e.coframe y w⟫) =ᶠ[𝓝 x] fun y => ⟪complexSecondDeriv u y v, w⟫ := by
      filter_upwards [hU.mem_nhds hx] with y hy
      rw [← ((Fact.out : InverseSqrtProperties).isInvertible_invSqrt_of_mem _ (hp y hy)).2.2.2.2]
      change ⟪complexSecondDeriv u y (e y _), e y _⟫ = _
      rw [he.frame_apply_coframe hy, he.frame_apply_coframe hy]
    rw [this.fderiv_eq]
  have hv : fderiv ℝ (e.basisVector j) x (e.basisVector i x) = fderiv ℝ e x (e.basisVector i x) (stdBasisVector j) :=
    fderiv_clm_comp_apply (ContinuousLinearMap.apply ℝ RealFourSpace (stdBasisVector j)) (he.differentiableAt he.contDiffOn hx) _
  have hc := (Fact.out : ConnectionCoeffCoordinateFormula) e U he x hx i j k
  dsimp only at hc
  rw [hc, hg, hg, hg, hv]
  have s1 := thirdFDeriv_swap_left h0 (e.basisVector j x) (e.basisVector i x) (e.basisVector k x)
  have s2 := thirdFDeriv_swap_left h0 (e.basisVector j x) (complexStructure (e.basisVector i x)) (complexStructure (e.basisVector k x))
  have s3 := thirdFDeriv_swap_left h0 (e.basisVector k x) (e.basisVector i x) (e.basisVector j x)
  have s4 := thirdFDeriv_swap_left h0 (e.basisVector k x) (complexStructure (e.basisVector i x)) (complexStructure (e.basisVector j x))
  have s5 := thirdFDeriv_swap_right hs (e.basisVector i x) (e.basisVector k x) (e.basisVector j x)
  simp only [T]
  linarith

theorem connectionForm_potentialFrame_eq [Fact ConnectionCoeffCoordinateFormula] [Fact ComplexSecondDerivCalculus] [Fact InverseSqrtProperties] (hU : IsOpen U) (hu : ContDiffOn ℝ ∞ u U)
    (hp : ∀ x ∈ U, complexSecondDeriv u x ∈ posDefOperators) (hx : x ∈ U) (i : Fin 4) :
    let e := potentialFrame u
    e.connectionCoeff i 0 2 x + e.connectionCoeff i 3 1 x = 0 ∧ e.connectionCoeff i 0 3 x + e.connectionCoeff i 1 2 x = 0 ∧
    e.connectionCoeff i 0 1 x + e.connectionCoeff i 2 3 x = -(∑ j, thirdFDeriv u x (complexStructure (e.basisVector i x)) (e.basisVector j x) (e.basisVector j x)) / 4 ∧
    fderiv ℝ (fun y => Real.log (e.volumeDensity y)) x (e.basisVector i x) =
      (∑ j, thirdFDeriv u x (e.basisVector i x) (e.basisVector j x) (e.basisVector j x)) / 2 := by
  intro e
  have he : e.IsSmoothOn U := potentialFrame_isSmoothOn hU hu hp
  have hs := isSmoothNear_of_contDiffOn hU hu hx
  have hd : DifferentiableAt ℝ e x := he.differentiableAt he.contDiffOn hx
  have hJ : ∀ y ∈ U, ∀ v, e y (complexStructure v) = complexStructure (e y v) := fun y hy => potentialFrame_apply_complexStructure hU hu hp hy
  have hS : ∀ y ∈ U, ∀ v w, ⟪e y v, w⟫ = ⟪v, e y w⟫ := fun y hy => inner_potentialFrame_apply_comm hp hy
  set D := fderiv ℝ e x (e.basisVector i x) with hD
  have DJ : ∀ v, D (complexStructure v) = complexStructure (D v) := fun v =>
    clm_fderiv_apply_eq_of_eventuallyEq (ContinuousLinearMap.apply ℝ RealFourSpace (complexStructure v)) (complexStructureCLM ∘L ContinuousLinearMap.apply ℝ RealFourSpace v) hd
      (by filter_upwards [hU.mem_nhds hx] with y hy; exact hJ y hy v) _
  have DS : ∀ v w, ⟪D v, w⟫ = ⟪v, D w⟫ := fun v w => by
    rw [real_inner_comm]
    exact clm_fderiv_apply_eq_of_eventuallyEq (innerSL ℝ w ∘L ContinuousLinearMap.apply ℝ RealFourSpace v)
      (innerSL ℝ v ∘L ContinuousLinearMap.apply ℝ RealFourSpace w) hd
      (by
        filter_upwards [hU.mem_nhds hx] with y hy
        change ⟪w, e y v⟫ = ⟪v, e y w⟫
        rw [← hS y hy, real_inner_comm]) _
  have CJ : ∀ v, e.coframe x (complexStructure v) = complexStructure (e.coframe x v) := fun v => by
    conv_lhs => rw [← he.frame_apply_coframe hx v, ← hJ x hx, he.coframe_apply_frame hx]
  have CS : ∀ v w, ⟪e.coframe x v, w⟫ = ⟪v, e.coframe x w⟫ := fun v w => by
    conv_lhs => rw [← he.frame_apply_coframe hx w, ← hS x hx, he.frame_apply_coframe hx]
  have htr := comp_entries_sum_eq_zero_of_comm_complexStructure CJ DJ CS DS
  have hB := entries_of_comm_complexStructure (B := e.coframe x ∘L D) (fun v => by
    simp only [ContinuousLinearMap.comp_apply, DJ, CJ])
  simp only [ContinuousLinearMap.comp_apply] at hB
  obtain ⟨⟨b1, b2, b3, b4⟩, b5, b6, b7, b8⟩ := hB
  have hJe₀ : complexStructure (e.basisVector 0 x) = e.basisVector 1 x := by simp only [Frame.basisVector]; rw [← hJ x hx, complexStructure_stdBasisVector_zero]
  have hJe₁ : complexStructure (e.basisVector 1 x) = -e.basisVector 0 x := by simp only [Frame.basisVector]; rw [← hJ x hx, complexStructure_stdBasisVector_one, map_neg]
  have hJe₂ : complexStructure (e.basisVector 2 x) = e.basisVector 3 x := by simp only [Frame.basisVector]; rw [← hJ x hx, complexStructure_stdBasisVector_two]
  have v₃ : complexStructure (e.basisVector 3 x) = -e.basisVector 2 x := by simp only [Frame.basisVector]; rw [← hJ x hx, complexStructure_stdBasisVector_three, map_neg]
  have L := fun j k => connectionCoeff_potentialFrame_eq hU hu hp hx i j k
  dsimp only at L
  rw [fderiv_log_volumeDensity he hx]
  set X := e.basisVector i x
  have sa := fun j k => thirdFDeriv_swap_right hs X (e.basisVector j x) (e.basisVector k x)
  have sc := fun j k => thirdFDeriv_swap_right hs (complexStructure X) (e.basisVector j x) (e.basisVector k x)
  have sk := fun j k => e.connectionCoeff_swap_right i j k x
  have L02 := L 0 2
  have L13 := L 1 3
  have L03 := L 0 3
  have L12 := L 1 2
  have L01 := L 0 1
  have L23 := L 2 3
  have L00 := L 0 0
  have L11 := L 1 1
  have L22 := L 2 2
  have L33 := L 3 3
  change e.connectionCoeff _ _ _ _ = e.coframe x (D _) _ + (thirdFDeriv u x X (e.basisVector _ x) (e.basisVector _ x) +
    thirdFDeriv u x X (complexStructure (e.basisVector _ x)) (complexStructure (e.basisVector _ x)) + thirdFDeriv u x (complexStructure X) (e.basisVector _ x) (complexStructure (e.basisVector _ x)) -
    thirdFDeriv u x (complexStructure X) (e.basisVector _ x) (complexStructure (e.basisVector _ x))) / 4 at L02 L13 L03 L12 L01 L23 L00 L11 L22 L33
  simp only [hJe₀, hJe₁, hJe₂, v₃, map_neg, neg_apply, neg_neg] at L02 L13 L03 L12 L01 L23 L00 L11 L22 L33
  simp only [Fin.sum_univ_four, ← hD]
  refine ⟨?_, ?_, ?_, ?_⟩
  · linarith [sk 1 3, sc 0 3, sc 1 2]
  · linarith [sc 1 3, sc 0 2]
  · linarith [sa 0 1, sa 2 3]
  · linarith [sk 0 0, sk 1 1, sk 2 2, sk 3 3]

end PotentialFrameComplexStructure

open PotentialFrameComplexStructure in
theorem potentialFrameConnectionForm_holds [Fact ConnectionCoeffCoordinateFormula] [Fact ComplexSecondDerivCalculus] [Fact InverseSqrtProperties] : PotentialFrameConnectionForm := by
  intro u U hU hu hp
  refine ⟨potentialFrame_isSmoothOn hU hu hp, fun x hx => ?_⟩
  have hm := fun i => connectionForm_potentialFrame_eq hU hu hp hx i
  dsimp only at hm
  set e := potentialFrame u with he
  have hc := fun i => ParallelComplexStructureCurvature.twoFormToQuaternionLeft_eq_of_antisymm (fun k l => e.connectionCoeff i k l x) (fun k l => e.connectionCoeff_swap_right i k l x)
  simp only [← ConnectionCurvatureIdentities.selfDualConnectionForm_eq] at hc
  have hJ : ∀ v, e x (complexStructure v) = complexStructure (e x v) := potentialFrame_apply_complexStructure hU hu hp hx
  have hJe₀ : complexStructure (e.basisVector 0 x) = e.basisVector 1 x := by simp only [Frame.basisVector]; rw [← hJ, complexStructure_stdBasisVector_zero]
  have hJe₁ : complexStructure (e.basisVector 1 x) = -e.basisVector 0 x := by simp only [Frame.basisVector]; rw [← hJ, complexStructure_stdBasisVector_one, map_neg]
  have hJe₂ : complexStructure (e.basisVector 2 x) = e.basisVector 3 x := by simp only [Frame.basisVector]; rw [← hJ, complexStructure_stdBasisVector_two]
  have v₃ : complexStructure (e.basisVector 3 x) = -e.basisVector 2 x := by simp only [Frame.basisVector]; rw [← hJ, complexStructure_stdBasisVector_three, map_neg]
  constructor
  · ext1 i
    obtain ⟨h1, h2, h3, h4⟩ := hc i
    obtain ⟨m1, m2, -, -⟩ := hm i
    rw [m1] at h3
    rw [m2] at h4
    change e.selfDualConnectionForm x i - (e.selfDualConnectionForm x i).imI • imaginaryUnits 0 = 0
    ext <;> simp [imaginaryUnits, h1, h3, h4]
  · have hcov : ∀ i, covariantDeriv e (0 : Connection ℝ) (fun y => Real.log (e.volumeDensity y)) x i =
        (∑ j, thirdFDeriv u x (e.basisVector i x) (e.basisVector j x) (e.basisVector j x)) / 2 := by
      intro i
      rw [← (hm i).2.2.2]
      simp [covariantDerivAlong, Frame.directionalDeriv]
    have hsig : ∀ i, e.connectionFormICoeff x i = -(∑ j, thirdFDeriv u x (complexStructure (e.basisVector i x)) (e.basisVector j x) (e.basisVector j x)) / 8 := by
      intro i
      change (e.selfDualConnectionForm x i).imI = _
      rw [(hc i).2.1, (hm i).2.2.1]; ring
    ext i
    simp only [PiLp.add_apply, Frame.scaledComplexGradient, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul, hsig]
    fin_cases i <;> simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, Fin.reduceFinMk, complexStructure_apply_zero, complexStructure_apply_one, complexStructure_apply_two, complexStructure_apply_three,
      hcov, hJe₀, hJe₁, hJe₂, v₃, map_neg, neg_apply, Finset.sum_neg_distrib] <;> ring

instance instFactPotentialFrameConnectionForm [Fact ConnectionCoeffCoordinateFormula] [Fact ComplexSecondDerivCalculus] [Fact InverseSqrtProperties] :
    Fact PotentialFrameConnectionForm := ⟨potentialFrameConnectionForm_holds⟩

end MonopoleEquations
