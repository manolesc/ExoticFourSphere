import MonopoleEquations.ThinTubeGluing.NormalizedModelSolutions
open scoped Quaternion RealInnerProductSpace ContDiff
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations DeckPeriodicTubeSolutions
namespace TypeIsotropyCube

theorem frameChangeAction_congr (k k' : SpinGaugeMonoid 2 2) (h1 : leftRightMulCLM (star k.1) (star k.2.1) = leftRightMulCLM (star k'.1) (star k'.2.1))
    (h2 : InfinitesimalGaugeAlgebra.adjointAction k.2.2 = InfinitesimalGaugeAlgebra.adjointAction k'.2.2) (h3 : bifundamentalDoubletFirstRep.positiveAction k = bifundamentalDoubletFirstRep.positiveAction k') : fieldSymmetryAction k = fieldSymmetryAction k' := by
  simp only [fieldSymmetryAction, h1, h2, h3]

theorem leftRightMulCLM_star_neg_one : leftRightMulCLM (star (-1 : ℍ)) (star (-1 : ℍ)) = leftRightMulCLM (star (1 : ℍ)) (star (1 : ℍ)) := by
  have h : ∀ m n, leftRightMulMatrix (star (-1 : ℍ)) (star (-1 : ℍ)) m n = leftRightMulMatrix (star (1 : ℍ)) (star (1 : ℍ)) m n := by
    intro m n; simp [leftRightMulMatrix]
  simp only [leftRightMulCLM, h]

def centralSignElement (e₁ e₂ : ℝ) : GaugeAmbientAlgebra 2 2 := (![(e₁ : ℍ), (e₂ : ℍ)], ![((-e₁ : ℝ) : ℂ), ((-e₁ : ℝ) : ℂ)])

theorem centralSignElement_mul_mul_star {e₁ e₂ : ℝ} (h1 : IsSign e₁) (h2 : IsSign e₂) (x : GaugeAmbientAlgebra 2 2) :
    centralSignElement e₁ e₂ * x * star (centralSignElement e₁ e₂) = x := by
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;>
  · refine Prod.ext (funext fun a => ?_) (funext fun b => ?_)
    · fin_cases a <;> simp [centralSignElement]
    · fin_cases b <;> simp [centralSignElement]

theorem adjointAction_centralSignElement {e₁ e₂ : ℝ} (h1 : IsSign e₁) (h2 : IsSign e₂) : InfinitesimalGaugeAlgebra.adjointAction (centralSignElement e₁ e₂) = InfinitesimalGaugeAlgebra.adjointAction 1 := by
  refine ContinuousLinearMap.ext fun ξ => ?_
  simp [InfinitesimalGaugeAlgebra.adjointAction, InfinitesimalGaugeAlgebra.mulLeftRight, centralSignElement_mul_mul_star h1 h2]

theorem complexMatrixEntry_neg (z : ℂ) (a b : Fin 2) : complexMulMatrix (-z) a b = -complexMulMatrix z a b := by
  fin_cases a <;> fin_cases b <;> simp [complexMulMatrix]

theorem adjointMatrix_neg (g : ℍ) (k l : Fin 3) : conjImMatrix (-g) k l = conjImMatrix g k l := by
  simp [conjImMatrix]

theorem blockMatrix_sign_eq_neg {e₁ e₂ : ℝ} (h1 : IsSign e₁) (h2 : IsSign e₂) (i j : BifundamentalIndex ⊕ Fin 2) :
    blockDiagonal (bifundamentalMatrix (e₁ : ℍ) (e₂ : ℍ) ((-e₁ : ℝ) : ℂ)) (doubletMatrix (e₁ : ℍ) ((-e₁ : ℝ) : ℂ)) i j =
      -blockDiagonal (bifundamentalMatrix 1 1 1) (doubletMatrix 1 1) i j := by
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;>
  rcases i with i | i <;> rcases j with j | j <;> simp [blockDiagonal, bifundamentalMatrix, doubletMatrix, complexMatrixEntry_neg, adjointMatrix_neg]

theorem positiveAction_neg_one_neg_one_centralSignElement {e₁ e₂ : ℝ} (h1 : IsSign e₁) (h2 : IsSign e₂) :
    bifundamentalDoubletFirstRep.positiveAction ((-1, -1, centralSignElement e₁ e₂) : SpinGaugeMonoid 2 2) = bifundamentalDoubletFirstRep.positiveAction 1 := by
  refine ContinuousLinearMap.ext fun v => ?_
  apply PiLp.ext; intro i
  show (-1 : ℍ) * ∑ j, v j * blockDiagonal (bifundamentalMatrix (e₁ : ℍ) (e₂ : ℍ) ((-e₁ : ℝ) : ℂ)) (doubletMatrix (e₁ : ℍ) ((-e₁ : ℝ) : ℂ)) i j =
    (1 : ℍ) * ∑ j, v j * blockDiagonal (bifundamentalMatrix 1 1 1) (doubletMatrix 1 1) i j
  simp only [blockMatrix_sign_eq_neg h1 h2]
  simp [Finset.sum_neg_distrib, mul_neg]

theorem quaternionExpJ_mul_imaginaryUnit_of_cos_eq_zero (θ e : ℝ) (hc : Real.cos θ = 0) (hs : Real.sin θ = -e) : quaternionExpJ θ * imaginaryUnits 1 = (e : ℍ) := by
  ext <;> simp [quaternionExpJ, imaginaryUnits, hc, hs]

theorem quaternionExpJ_mul_imaginaryUnit_eq_neg_one (y : ℝ) (h : y = 1 / 6 ∨ y = -1 / 2) : quaternionExpJ (3 * Real.pi * y) * imaginaryUnits 1 = ((-1 : ℝ) : ℍ) := by
  rcases h with rfl | rfl
  · rw [show 3 * Real.pi * (1 / 6) = Real.pi / 2 by ring]
    exact quaternionExpJ_mul_imaginaryUnit_of_cos_eq_zero _ _ Real.cos_pi_div_two (by simp)
  · rw [show 3 * Real.pi * (-1 / 2) = Real.pi / 2 - 2 * Real.pi by ring]
    exact quaternionExpJ_mul_imaginaryUnit_of_cos_eq_zero _ _ (by rw [Real.cos_sub_two_pi, Real.cos_pi_div_two])
      (by rw [Real.sin_sub_two_pi, Real.sin_pi_div_two]; norm_num)

theorem quaternionExpJ_mul_imaginaryUnit_eq_one (y : ℝ) (h : y = -1 / 6 ∨ y = 1 / 2) : quaternionExpJ (3 * Real.pi * y) * imaginaryUnits 1 = ((1 : ℝ) : ℍ) := by
  rcases h with rfl | rfl
  · rw [show 3 * Real.pi * (-1 / 6) = -(Real.pi / 2) by ring]
    exact quaternionExpJ_mul_imaginaryUnit_of_cos_eq_zero _ _ (by simp) (by simp)
  · rw [show 3 * Real.pi * (1 / 2) = -(Real.pi / 2) + 2 * Real.pi by ring]
    exact quaternionExpJ_mul_imaginaryUnit_of_cos_eq_zero _ _ (by rw [Real.cos_add_two_pi]; simp) (by rw [Real.sin_add_two_pi]; simp)

theorem exp_three_pi_mul_I_eq_one (k : ℤ) (t : ℝ) (ht : t = 2 * k / 3) :
    Complex.exp (((3 * Real.pi : ℝ) : ℂ) * t * Complex.I) = ((1 : ℝ) : ℂ) := by
  subst ht
  rw [show ((3 * Real.pi : ℝ) : ℂ) * ((2 * k / 3 : ℝ) : ℂ) * Complex.I = k * (2 * Real.pi * Complex.I) by
    push_cast; ring]
  simp [Complex.exp_int_mul_two_pi_mul_I k]

theorem exp_three_pi_mul_I_eq_neg_one (k : ℤ) (t : ℝ) (ht : t = 1 / 3 + 2 * k / 3) :
    Complex.exp (((3 * Real.pi : ℝ) : ℂ) * t * Complex.I) = ((-1 : ℝ) : ℂ) := by
  subst ht
  rw [show ((3 * Real.pi : ℝ) : ℂ) * ((1 / 3 + 2 * k / 3 : ℝ) : ℂ) * Complex.I =
    Real.pi * Complex.I + k * (2 * Real.pi * Complex.I) by push_cast; ring]
  rw [Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_int_mul_two_pi_mul_I]
  simp

theorem star_imaginaryUnitGauge_pow_three : (star imaginaryUnitGauge) ^ 3 = imaginaryUnitGauge := by
  refine Prod.ext (funext fun a => ?_) (funext fun b => ?_)
  · fin_cases a <;> (simp [imaginaryUnitGauge, pow_succ]; ext <;> simp [imaginaryUnits])
  · simp [imaginaryUnitGauge]

theorem typeIsotropy_pow_three [Fact FrameChangeActionProperties] (y : Fin 4 → ℝ) : typeIsotropy y ^ 3 = torusExp y (3 * Real.pi) * imaginaryUnitGauge := by
  obtain ⟨-, -, -, -, -, -, -, -, hnG, -, hadd, hcomm, -⟩ := (Fact.out : FrameChangeActionProperties)
  have hc : Commute (torusExp y Real.pi) (star imaginaryUnitGauge) := by
    have h0 : imaginaryUnitGauge * star imaginaryUnitGauge = 1 := Unitary.mul_star_self_of_mem hnG
    have h1 : star imaginaryUnitGauge * imaginaryUnitGauge = 1 := Unitary.star_mul_self_of_mem hnG
    show torusExp y Real.pi * star imaginaryUnitGauge = star imaginaryUnitGauge * torusExp y Real.pi
    calc torusExp y Real.pi * star imaginaryUnitGauge = star imaginaryUnitGauge * imaginaryUnitGauge * (torusExp y Real.pi * star imaginaryUnitGauge) := by rw [h1, one_mul]
      _ = star imaginaryUnitGauge * (imaginaryUnitGauge * torusExp y Real.pi) * star imaginaryUnitGauge := by simp only [mul_assoc]
      _ = star imaginaryUnitGauge * (torusExp y Real.pi * imaginaryUnitGauge) * star imaginaryUnitGauge := by rw [hcomm]
      _ = star imaginaryUnitGauge * torusExp y Real.pi * (imaginaryUnitGauge * star imaginaryUnitGauge) := by simp only [mul_assoc]
      _ = star imaginaryUnitGauge * torusExp y Real.pi := by rw [h0, mul_one]
  have h3 : torusExp y Real.pi ^ 3 = torusExp y (3 * Real.pi) := by
    rw [show 3 * Real.pi = Real.pi + Real.pi + Real.pi by ring, hadd, hadd, pow_succ, pow_two]
  rw [typeIsotropy, hc.mul_pow, h3, star_imaginaryUnitGauge_pow_three]

theorem typeIsotropy_pow_three_eq_centralSignElement [Fact FrameChangeActionProperties] {y : Fin 4 → ℝ} {e₁ e₂ : ℝ} (h0 : quaternionExpJ (3 * Real.pi * y 0) * imaginaryUnits 1 = (e₁ : ℍ))
    (h1 : quaternionExpJ (3 * Real.pi * y 1) * imaginaryUnits 1 = (e₂ : ℍ))
    (h2 : Complex.exp (((3 * Real.pi : ℝ) : ℂ) * y 2 * Complex.I) = ((-e₁ : ℝ) : ℂ))
    (h3 : Complex.exp (((3 * Real.pi : ℝ) : ℂ) * y 3 * Complex.I) = ((-e₁ : ℝ) : ℂ)) :
    typeIsotropy y ^ 3 = centralSignElement e₁ e₂ := by
  rw [typeIsotropy_pow_three]
  refine Prod.ext (funext fun a => ?_) (funext fun b => ?_)
  · fin_cases a
    · exact (show quaternionExpJ (3 * Real.pi * y 0) * imaginaryUnits 1 = _ from h0)
    · exact (show quaternionExpJ (3 * Real.pi * y 1) * imaginaryUnits 1 = _ from h1)
  · fin_cases b
    · exact (show Complex.exp (((3 * Real.pi : ℝ) : ℂ) * y 2 * Complex.I) * 1 = _ by rw [mul_one, h2]; rfl)
    · exact (show Complex.exp (((3 * Real.pi : ℝ) : ℂ) * y 3 * Complex.I) * 1 = _ by rw [mul_one, h3]; rfl)

theorem exists_typeIsotropy_pow_three_eq_centralSignElement [Fact FrameChangeActionProperties] {y : Fin 4 → ℝ} (hy : y ∈ positiveClassTypes) :
    ∃ e₁ e₂ : ℝ, IsSign e₁ ∧ IsSign e₂ ∧ typeIsotropy y ^ 3 = centralSignElement e₁ e₂ := by
  obtain ⟨h01, h1⟩ := hy
  rcases h01 with ⟨h0, k, l, h2, h3⟩ | ⟨h0, k, l, h2, h3⟩
  · exact ⟨-1, -1, Or.inr rfl, Or.inr rfl, typeIsotropy_pow_three_eq_centralSignElement (quaternionExpJ_mul_imaginaryUnit_eq_neg_one _ h0) (quaternionExpJ_mul_imaginaryUnit_eq_neg_one _ h1)
      (by rw [exp_three_pi_mul_I_eq_one k _ h2]; norm_num) (by rw [exp_three_pi_mul_I_eq_one l _ h3]; norm_num)⟩
  · exact ⟨1, -1, Or.inl rfl, Or.inr rfl, typeIsotropy_pow_three_eq_centralSignElement (quaternionExpJ_mul_imaginaryUnit_eq_one _ h0) (quaternionExpJ_mul_imaginaryUnit_eq_neg_one _ h1)
      (by rw [exp_three_pi_mul_I_eq_neg_one k _ h2]) (by rw [exp_three_pi_mul_I_eq_neg_one l _ h3])⟩

theorem rotationLift_thirdTurnAngle_pow_three [Fact FrameChangeActionProperties] (h : GaugeAmbientAlgebra 2 2) : rotationLift thirdTurnAngle h ^ 3 = ((-1, -1, h ^ 3) : SpinGaugeMonoid 2 2) := by
  obtain ⟨-, -, -, -, -, hrot, -⟩ := (Fact.out : FrameChangeActionProperties)
  rw [pow_succ, pow_two, ← hrot, ← hrot, pow_succ, pow_two]
  have e : thirdTurnAngle + thirdTurnAngle + thirdTurnAngle = 2 * Real.pi := by simp only [thirdTurnAngle]; ring
  rw [e]
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · ext <;> simp [rotationLift, quaternionExpJ, neg_div, mul_div_cancel_left₀]
  · ext <;> simp [rotationLift, quaternionExpJ, mul_div_cancel_left₀]

end TypeIsotropyCube
open TypeIsotropyCube

theorem typeIsotropy_pow_three_central [Fact FrameChangeActionProperties] : RotationLiftCubeActsTrivially := by
  intro y hy v
  obtain ⟨e₁, e₂, h1, h2, hv⟩ := exists_typeIsotropy_pow_three_eq_centralSignElement hy
  rw [rotationLift_thirdTurnAngle_pow_three, hv]
  have := frameChangeAction_congr ((-1, -1, centralSignElement e₁ e₂) : SpinGaugeMonoid 2 2) 1 leftRightMulCLM_star_neg_one (adjointAction_centralSignElement h1 h2) (positiveAction_neg_one_neg_one_centralSignElement h1 h2)
  obtain ⟨-, h1', -⟩ := (Fact.out : FrameChangeActionProperties)
  rw [this, h1']

instance instFactCentralSignElementProperties [Fact FrameChangeActionProperties] : Fact RotationLiftCubeActsTrivially := ⟨typeIsotropy_pow_three_central⟩

end MonopoleEquations
