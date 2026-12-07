import MonopoleEquations.ThinTubeGluing.PulledBackSeedSmoothness
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace SlitPlaneSeedPullback
open PlanarFieldEquations DeckPeriodicTubeSolutions

theorem quaternion_mul_comm_of_imI_imK_eq_zero (p q : ℍ) (h1 : p.imI = 0) (h2 : p.imK = 0) (h3 : q.imI = 0) (h4 : q.imK = 0) :
    p * q = q * p := by
  ext <;> simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul] <;>
    simp [h1, h2, h3, h4] <;> ring

theorem mul_comm_of_inSpanOneJ (a b : GaugeAmbientAlgebra 2 2) (ha : InSpanOneJ a) (hb : InSpanOneJ b) : a * b = b * a := by
  refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
  · exact quaternion_mul_comm_of_imI_imK_eq_zero _ _ (ha i).1 (ha i).2 (hb i).1 (hb i).2
  · exact mul_comm _ _

theorem logConformalFactor_eq_of_norm_eq [Fact BranchedCoverMetricProperties] {u v : ℂ} (h : ‖u‖ = ‖v‖) : branchedCoverMetric.logConformalFactor u = branchedCoverMetric.logConformalFactor v := by
  have hz : ‖threeHalvesPow u‖ = ‖threeHalvesPow v‖ := by
    rw [((Fact.out : BranchedCoverMetricProperties).2.1 u).1, ((Fact.out : BranchedCoverMetricProperties).2.1 v).1, h]
  have h0 : u = 0 ↔ v = 0 := by rw [← norm_eq_zero, h, norm_eq_zero]
  simp only [branchedCoverMetric, radialCutoff, hz, h, h0]

theorem cubeRootOfUnity_eq_exp : cubeRootOfUnity = Complex.exp ((thirdTurnAngle : ℂ) * Complex.I) := rfl

theorem norm_cubeRootOfUnity_mul (u : ℂ) : ‖cubeRootOfUnity * u‖ = ‖u‖ := by
  rw [norm_mul, cubeRootOfUnity_eq_exp, Complex.norm_exp_ofReal_mul_I, one_mul]

theorem re_cubeRootOfUnity_mul (u : ℂ) : (cubeRootOfUnity * u).re = Real.cos thirdTurnAngle * u.re - Real.sin thirdTurnAngle * u.im := by
  rw [Complex.mul_re, cubeRootOfUnity_eq_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

theorem im_cubeRootOfUnity_mul (u : ℂ) : (cubeRootOfUnity * u).im = Real.sin thirdTurnAngle * u.re + Real.cos thirdTurnAngle * u.im := by
  rw [Complex.mul_im, cubeRootOfUnity_eq_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]; ring

theorem fieldSymmetryAction_snd (k : SpinGaugeMonoid 2 2) (v : FieldSpace) : (fieldSymmetryAction k v).snd = bifundamentalDoubletFirstRep.positiveAction k v.snd := by
  simp [fieldSymmetryAction, orthogonalSumProd, orthogonalSumSnd]

theorem fieldSymmetryAction_rotationLift_argDifferentialTerm [Fact FrameChangeActionProperties] [Fact BranchedCoverMetricProperties] (h : GaugeAmbientAlgebra 2 2) (hu : h ∈ unitary (GaugeAmbientAlgebra 2 2)) (hj : InSpanOneJ h)
    (Y : Fin 4 → ℝ) (u : ℂ) : fieldSymmetryAction (rotationLift thirdTurnAngle h) (argDifferentialTerm Y (cubeRootOfUnity * u)) = argDifferentialTerm Y u := by
  have hc := (Fact.out : FrameChangeActionProperties).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 thirdTurnAngle h (argDifferentialTerm Y (cubeRootOfUnity * u))
  have hσ := logConformalFactor_eq_of_norm_eq (norm_cubeRootOfUnity_mul u)
  have hsc := Real.sin_sq_add_cos_sq thirdTurnAngle
  refine fieldSpace_ext (PiLp.ext fun i => ?_) (by rw [fieldSymmetryAction_snd, argDifferentialTerm_snd, argDifferentialTerm_snd, map_zero])
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue]
    rw [hc.1, argDifferentialTerm_fst, argDifferentialTerm_fst]
    simp only [PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.tail_cons, smul_smul, ← add_smul]
    rw [adjointAction_smul_torusVector_of_inSpanOneJ h hu hj, hσ, norm_cubeRootOfUnity_mul, re_cubeRootOfUnity_mul, im_cubeRootOfUnity_mul]
    congr 1
    linear_combination (-(Real.exp (-branchedCoverMetric.logConformalFactor u) * u.im / ‖u‖ ^ 2)) * hsc
  · simp only [Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
    rw [hc.2.2.1, argDifferentialTerm_fst, argDifferentialTerm_fst]; simp
  · simp only [Fin.reduceFinMk, Fin.isValue]
    rw [hc.2.1, argDifferentialTerm_fst, argDifferentialTerm_fst]
    simp only [PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.tail_cons, smul_smul, ← add_smul]
    rw [adjointAction_smul_torusVector_of_inSpanOneJ h hu hj, hσ, norm_cubeRootOfUnity_mul, re_cubeRootOfUnity_mul, im_cubeRootOfUnity_mul]
    congr 1
    linear_combination (Real.exp (-branchedCoverMetric.logConformalFactor u) * u.re / ‖u‖ ^ 2) * hsc
  · simp only [Fin.reduceFinMk, Fin.isValue]
    rw [hc.2.2.2, argDifferentialTerm_fst, argDifferentialTerm_fst]; simp

theorem typeIsotropy_mem_unitary [Fact FrameChangeActionProperties] (y : Fin 4 → ℝ) : typeIsotropy y ∈ unitary (GaugeAmbientAlgebra 2 2) :=
  Submonoid.mul_mem _ (torusExp_mem_unitary _ _) (Unitary.star_mem imaginaryUnitGauge_mem_unitary)

theorem inSpanOneJ_typeIsotropy (y : Fin 4 → ℝ) : InSpanOneJ (typeIsotropy y) := inSpanOneJ_mul _ _ (inSpanOneJ_torusExp _ _) (inSpanOneJ_star _ inSpanOneJ_imaginaryUnitGauge)

theorem torusExp_conj_imaginaryUnitGauge_cancel [Fact FrameChangeActionProperties] (y Y : Fin 4 → ℝ) (φ : ℝ) :
    torusExp y Real.pi * star imaginaryUnitGauge * (torusExp Y φ * torusExp y (-Real.pi) * imaginaryUnitGauge) = torusExp Y φ := by
  have hab : torusExp y Real.pi * torusExp y (-Real.pi) = 1 := by rw [← torusExp_add, add_neg_cancel, torusExp_zero]
  have hns : imaginaryUnitGauge * star imaginaryUnitGauge = 1 := Unitary.mul_star_self_of_mem imaginaryUnitGauge_mem_unitary
  have hgbn : InSpanOneJ (torusExp Y φ * torusExp y (-Real.pi) * imaginaryUnitGauge) :=
    inSpanOneJ_mul _ _ (inSpanOneJ_mul _ _ (inSpanOneJ_torusExp _ _) (inSpanOneJ_torusExp _ _)) inSpanOneJ_imaginaryUnitGauge
  rw [mul_assoc (torusExp y Real.pi) (star imaginaryUnitGauge), mul_comm_of_inSpanOneJ (star imaginaryUnitGauge) _ (inSpanOneJ_star _ inSpanOneJ_imaginaryUnitGauge) hgbn,
    mul_assoc (torusExp Y φ * torusExp y (-Real.pi)) imaginaryUnitGauge (star imaginaryUnitGauge), ← mul_assoc (torusExp y Real.pi),
    ← mul_assoc (torusExp y Real.pi) (torusExp Y φ), mul_comm_of_inSpanOneJ (torusExp y Real.pi) (torusExp Y φ) (inSpanOneJ_torusExp _ _) (inSpanOneJ_torusExp _ _),
    mul_assoc (torusExp Y φ) (torusExp y Real.pi), hab, hns, mul_one, mul_one]

theorem fieldSymmetryAction_rotationLift_toBranchedFrameVariation [Fact FrameChangeActionProperties] [Fact SeedReferenceProperties] [Fact ActionKernelProperties] [Fact BifundamentalDoubletFirstRepKernel] [Fact TypeClassificationProperties] (y : Fin 4 → ℝ)
    (hy : y ∈ positiveClassTypes) {u : ℂ} (hu : u ≠ 0) :
    fieldSymmetryAction (rotationLift thirdTurnAngle (typeIsotropy y)) (toBranchedFrameVariation y hyperbolicProductSeed (cubeRootOfUnity * u)) = toBranchedFrameVariation y hyperbolicProductSeed u := by
  have hu' : cubeRootOfUnity * u ≠ 0 := mul_ne_zero (by rw [cubeRootOfUnity_eq_exp]; exact Complex.exp_ne_zero _) hu
  have hθ : ((‖cubeRootOfUnity * u‖ : ℝ) : ℂ) * Complex.exp (((Complex.arg u + thirdTurnAngle : ℝ) : ℂ) * Complex.I) = cubeRootOfUnity * u := by
    rw [norm_cubeRootOfUnity_mul, cubeRootOfUnity_eq_exp]
    conv_rhs => rw [← norm_mul_exp_arg_mul_I u]
    push_cast; rw [add_mul, Complex.exp_add]; ring
  rw [toBranchedFrameVariation_seed_eq_of_exp y hy hu' hθ]
  have hs : ((‖cubeRootOfUnity * u‖ ^ (3 / 2 : ℝ) : ℝ) : ℂ) *
      Complex.exp ((((3 / 2 : ℝ) * (Complex.arg u + thirdTurnAngle) : ℝ) : ℂ) * Complex.I) = -threeHalvesPow u := by
    rw [norm_cubeRootOfUnity_mul, threeHalvesPow_eq_norm_rpow_mul_exp_arg hu, show ((3 / 2 : ℝ) * (Complex.arg u + thirdTurnAngle) : ℝ) =
      (3 / 2 : ℝ) * Complex.arg u + Real.pi by unfold thirdTurnAngle; ring]
    push_cast; rw [add_mul, Complex.exp_add, Complex.exp_pi_mul_I]; ring
  have hS := ((Fact.out : SeedReferenceProperties).2.2.2.1 (-threeHalvesPow u)).1
  rw [neg_neg] at hS
  have hk2 := rotationLift_mem_unitary ((Complex.arg u + thirdTurnAngle) / 2) (torusExp_mem_unitary (-(3 / 2 : ℝ) • y) (Complex.arg u + thirdTurnAngle))
  rw [hs, hS, ← fieldSymmetryAction_mul_of_mem_unitary hk2 negationLift_mem_unitary, ← fieldSymmetryAction_mul_of_mem_unitary (rotationLift_mem_unitary thirdTurnAngle (typeIsotropy_mem_unitary y)) (Submonoid.mul_mem _ hk2 negationLift_mem_unitary)]
  show fieldSymmetryAction _ (hyperbolicProductSeed (threeHalvesPow u)) = fieldSymmetryAction (branchedFrameChange y u) (hyperbolicProductSeed (threeHalvesPow u))
  congr 1
  rw [negationLift_eq_rotationLift, ← rotationLift_add_mul, ← rotationLift_add_mul, branchedFrameChange]
  have hsm := ((Fact.out : TypeClassificationProperties).2.2.2.2.1 y y thirdTurnAngle).2.2 (-(3 / 2 : ℝ))
  rw [show -(3 / 2 : ℝ) * thirdTurnAngle = -Real.pi by unfold thirdTurnAngle; ring] at hsm
  rw [show thirdTurnAngle + ((Complex.arg u + thirdTurnAngle) / 2 + -Real.pi) = Complex.arg u / 2 by unfold thirdTurnAngle; ring,
    typeIsotropy, torusExp_add, hsm, torusExp_conj_imaginaryUnitGauge_cancel]

theorem toBranchedFrame_eq_fieldSymmetryAction_rotationLift [Fact FrameChangeActionProperties] [Fact SeedReferenceProperties] [Fact ActionKernelProperties] [Fact BifundamentalDoubletFirstRepKernel] [Fact TypeClassificationProperties] [Fact BranchedCoverMetricProperties]
    (y : Fin 4 → ℝ) (hy : y ∈ positiveClassTypes) {u : ℂ} (hu : u ≠ 0) :
    toBranchedFrame y hyperbolicProductSeed u = fieldSymmetryAction (rotationLift thirdTurnAngle (typeIsotropy y)) (toBranchedFrame y hyperbolicProductSeed (cubeRootOfUnity * u)) := by
  rw [toBranchedFrame_eq_variation_add_argDifferentialTerm y hyperbolicProductSeed (cubeRootOfUnity * u), map_add, fieldSymmetryAction_rotationLift_toBranchedFrameVariation y hy hu, fieldSymmetryAction_rotationLift_argDifferentialTerm _ (typeIsotropy_mem_unitary y) (inSpanOneJ_typeIsotropy y), ← toBranchedFrame_eq_variation_add_argDifferentialTerm]

end SlitPlaneSeedPullback
end MonopoleEquations
