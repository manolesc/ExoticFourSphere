import MonopoleEquations.BubblingCompactness.SegmentParallelTransport
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace RadialGaugeUniqueness

variable {r s : ℕ}

theorem fderiv_component_apply {A : GaugePotential r s} {x : RealFourSpace} (hx : DifferentiableAt ℝ A x) (m : Fin 4) (v : RealFourSpace) :
    fderiv ℝ (fun y => A y m) x v = fderiv ℝ A x v m := by
  have h := ((piLpProj (InfinitesimalGaugeAlgebra r s) m).hasFDerivAt.comp x hx.hasFDerivAt).fderiv
  exact congrArg (fun L : RealFourSpace →L[ℝ] InfinitesimalGaugeAlgebra r s => L v) h

theorem add_sum_smul_fderiv_single_eq_zero {A : GaugePotential r s} (hA : ContDiff ℝ ∞ A) (hr : ∀ w, contract w (A w) = 0) (x : RealFourSpace) (j : Fin 4) :
    A x j + ∑ m, x m • fderiv ℝ A x (EuclideanSpace.single j 1) m = 0 := by
  have hAd : DifferentiableAt ℝ A x := (hA.differentiable (by simp)) x
  have hc : ∀ m : Fin 4, HasFDerivAt (fun y : RealFourSpace => y m) (EuclideanSpace.proj m : RealFourSpace →L[ℝ] ℝ) x :=
    fun m => (EuclideanSpace.proj m : RealFourSpace →L[ℝ] ℝ).hasFDerivAt
  have hf : ∀ m : Fin 4, HasFDerivAt (fun y => A y m) (piLpProj (InfinitesimalGaugeAlgebra r s) m ∘L fderiv ℝ A x) x :=
    fun m => (piLpProj (InfinitesimalGaugeAlgebra r s) m).hasFDerivAt.comp x hAd.hasFDerivAt
  have hS := HasFDerivAt.sum (u := Finset.univ) fun m _ => (hc m).smul (hf m)
  have h0 : (∑ m, (fun y : RealFourSpace => y m) • fun y => A y m) = fun _ => (0 : InfinitesimalGaugeAlgebra r s) := by
    funext y; rw [Finset.sum_apply]; exact hr y
  rw [h0] at hS
  have hz := congrArg (fun L : RealFourSpace →L[ℝ] InfinitesimalGaugeAlgebra r s => L (EuclideanSpace.single j 1))
    ((hasFDerivAt_const (0 : InfinitesimalGaugeAlgebra r s) x).unique hS)
  simp only [] at hz
  simp [Finset.sum_add_distrib] at hz
  rw [hz, add_comm]

theorem add_fderiv_apply_self_eq_sum_smul_fieldStrength {A : GaugePotential r s} (hA : ContDiff ℝ ∞ A) (hr : ∀ w, contract w (A w) = 0) (x : RealFourSpace) (j : Fin 4) :
    A x j + fderiv ℝ A x x j = ∑ i, x i • fieldStrength Frame.flat A x i j := by
  have hAd : DifferentiableAt ℝ A x := (hA.differentiable (by simp)) x
  have h1 := add_sum_smul_fderiv_single_eq_zero hA hr x j
  have h2 : ∑ i, x i • A x i = 0 := hr x
  have h3 : fderiv ℝ A x x j = ∑ i, x i • fderiv ℝ A x (EuclideanSpace.single i 1) j := by
    rw [continuousLinearMap_apply_eq_sum_smul_single (fderiv ℝ A x) x]; simp
  have h4 : ∑ i, x i • InfinitesimalGaugeAlgebra.bracket (A x i) (A x j) = 0 := by
    have : ∑ i, x i • InfinitesimalGaugeAlgebra.bracket (A x i) (A x j) = InfinitesimalGaugeAlgebra.bracket (∑ i, x i • A x i) (A x j) := by
      simp [map_sum, map_smul]
    rw [this, h2]; simp
  have h5 : ∑ i, x i • fderiv ℝ A x (EuclideanSpace.single j 1) i = -A x j :=
    eq_neg_of_add_eq_zero_right h1
  rw [h3]
  simp only [fieldStrength_flat_eq, fderiv_component_apply hAd, smul_add, smul_sub, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, h4, h5]
  abel

theorem eq_of_contract_eq_zero_of_fieldStrength_eq {A A' : GaugePotential r s} (hA : ContDiff ℝ ∞ A) (hA' : ContDiff ℝ ∞ A')
    (hr : ∀ w, contract w (A w) = 0) (hr' : ∀ w, contract w (A' w) = 0)
    (hF : ∀ w, fieldStrength Frame.flat A w = fieldStrength Frame.flat A' w) : A = A' := by
  funext w
  refine PiLp.ext fun j => ?_
  set u : RealFourSpace → InfinitesimalGaugeAlgebra r s := fun y => A y j - A' y j with hu_def
  have hud : ∀ y, HasFDerivAt u
      (piLpProj (InfinitesimalGaugeAlgebra r s) j ∘L fderiv ℝ A y - piLpProj (InfinitesimalGaugeAlgebra r s) j ∘L fderiv ℝ A' y) y := fun y =>
    ((piLpProj (InfinitesimalGaugeAlgebra r s) j).hasFDerivAt.comp y ((hA.differentiable (by simp)) y).hasFDerivAt).sub
      ((piLpProj (InfinitesimalGaugeAlgebra r s) j).hasFDerivAt.comp y ((hA'.differentiable (by simp)) y).hasFDerivAt)
  have hu : ∀ y, u y + (fderiv ℝ A y y j - fderiv ℝ A' y y j) = 0 := fun y => by
    have e1 := add_fderiv_apply_self_eq_sum_smul_fieldStrength hA hr y j
    have e2 := add_fderiv_apply_self_eq_sum_smul_fieldStrength hA' hr' y j
    rw [hF y] at e1
    rw [hu_def, show A y j - A' y j + (fderiv ℝ A y y j - fderiv ℝ A' y y j) =
      (A y j + fderiv ℝ A y y j) - (A' y j + fderiv ℝ A' y y j) by abel, e1, e2, sub_self]
  have hφ : ∀ t : ℝ, HasDerivAt (fun t : ℝ => t • u (t • w)) 0 t := fun t => by
    have hl : HasDerivAt (fun t : ℝ => t • w) ((1 : ℝ) • w) t := (hasDerivAt_id t).smul_const w
    have hc := (hud (t • w)).comp_hasDerivAt t hl
    have hp := (hasDerivAt_id t).smul hc
    refine hp.congr_deriv ?_
    have e := hu (t • w)
    simp only [map_smul, PiLp.smul_apply, one_smul, id, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.comp_apply, piLpProj_apply, Function.comp_apply] at e ⊢
    rw [← e, smul_sub, add_comm]
  have hconst := is_const_of_deriv_eq_zero (f := fun t : ℝ => t • u (t • w))
    (fun t => (hφ t).differentiableAt) (fun t => (hφ t).deriv) 1 0
  simp only [one_smul, zero_smul, hu_def] at hconst
  exact sub_eq_zero.mp hconst

theorem fieldStrength_flat_zero (x : RealFourSpace) (i j : Fin 4) : fieldStrength Frame.flat (0 : GaugePotential r s) x i j = 0 := by
  simp [fieldStrength_flat_eq]

theorem gaugeTransform_eq_zero_of_fieldStrength_eq_zero [Fact SegmentTransportProperties] [Fact CurvatureGaugeCovariant] {A : GaugePotential r s} (hA : ContDiff ℝ ∞ A)
    (hF : ∀ w, fieldStrength Frame.flat A w = 0) : gaugeTransform Frame.flat (fun w => segmentParallelTransport A w 0) A = 0 := by
  have hflat : Frame.flat.IsSmoothOn univ :=
    ⟨isOpen_univ, contDiffOn_const, fun _ _ => ⟨ContinuousLinearEquiv.refl ℝ RealFourSpace, rfl⟩⟩
  have GC := (Fact.out : CurvatureGaugeCovariant) r s Frame.flat univ A (fun w => segmentParallelTransport A w 0) hflat hA.contDiffOn
    (isSmoothUnitaryOn_segmentParallelTransport hA)
  refine eq_of_contract_eq_zero_of_fieldStrength_eq (contDiffOn_univ.mp GC.1) contDiff_zero_fun (contract_gaugeTransform_eq_zero hA) (fun w => by simp [contract])
    fun w => ?_
  refine PiLp.ext fun i => PiLp.ext fun j => ?_
  rw [GC.2.1 w trivial i j, hF w, fieldStrength_flat_zero]
  simp

end RadialGaugeUniqueness

open RadialGaugeUniqueness in
theorem radialGaugeExistsUnique_of_parallelTransportProperties [Fact SegmentTransportProperties] [Fact CurvatureGaugeCovariant] : RadialGaugeExistsUnique := fun _ _ _ hA =>
  ⟨isSmoothUnitaryOn_segmentParallelTransport hA, contract_gaugeTransform_eq_zero hA, fun _ hA' hr hr' hF => eq_of_contract_eq_zero_of_fieldStrength_eq hA hA' hr hr' hF, gaugeTransform_eq_zero_of_fieldStrength_eq_zero hA⟩

instance instFactRadialGaugeExistsUnique [Fact SegmentTransportProperties] [Fact CurvatureGaugeCovariant] : Fact RadialGaugeExistsUnique :=
  ⟨radialGaugeExistsUnique_of_parallelTransportProperties⟩

end MonopoleEquations
