import MonopoleEquations.ThinTubeGluing.SolutionCount
import MonopoleEquations.GaugeRepresentations.QuaternionicRepresentationFacts
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations
namespace TorusExpCentralElement

theorem bifundamentalDoubletFirstRep_isQuaternionicUnitary : bifundamentalDoubletFirstRep.IsQuaternionicUnitary := QuaternionicRepresentationFacts.bifundamentalDoubletFirstRepIsQuaternionicUnitary

theorem groupAction_mul_apply (g h : GaugeAmbientAlgebra 2 2) (v : MatterSpace) : bifundamentalDoubletFirstRep.groupAction (g * h) v = bifundamentalDoubletFirstRep.groupAction g (bifundamentalDoubletFirstRep.groupAction h v) :=
  congrArg (fun L => L v) (bifundamentalDoubletFirstRep_isQuaternionicUnitary.groupAction_mul g h)

theorem groupAction_quaternionMul_apply (g : GaugeAmbientAlgebra 2 2) (a : ℍ) (v : MatterSpace) : bifundamentalDoubletFirstRep.groupAction g (bifundamentalDoubletFirstRep.quaternionMul a v) = bifundamentalDoubletFirstRep.quaternionMul a (bifundamentalDoubletFirstRep.groupAction g v) :=
  congrArg (fun L => L v) (bifundamentalDoubletFirstRep_isQuaternionicUnitary.groupAction_commute_quaternionMul g a)

theorem groupAction_star_groupAction_apply {g : GaugeAmbientAlgebra 2 2} (hg : g ∈ unitary (GaugeAmbientAlgebra 2 2)) (v : MatterSpace) :
    bifundamentalDoubletFirstRep.groupAction (star g) (bifundamentalDoubletFirstRep.groupAction g v) = v := congrArg (fun L => L v) (bifundamentalDoubletFirstRep_isQuaternionicUnitary.groupAction_star_mul_self hg)

theorem quaternionMul_mul_apply (a b : ℍ) (v : MatterSpace) : bifundamentalDoubletFirstRep.quaternionMul (a * b) v = bifundamentalDoubletFirstRep.quaternionMul a (bifundamentalDoubletFirstRep.quaternionMul b v) :=
  congrArg (fun L => L v) (bifundamentalDoubletFirstRep_isQuaternionicUnitary.quaternionMul_mul a b)

theorem imaginaryUnitGauge_mem_unitary [Fact FrameChangeActionProperties] : imaginaryUnitGauge ∈ unitary (GaugeAmbientAlgebra 2 2) := by
  obtain ⟨-, -, -, -, -, -, -, -, h, -⟩ := (Fact.out : FrameChangeActionProperties); exact h

theorem torusExp_mem_unitary [Fact FrameChangeActionProperties] (y : Fin 4 → ℝ) (θ : ℝ) : torusExp y θ ∈ unitary (GaugeAmbientAlgebra 2 2) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, h, -⟩ := (Fact.out : FrameChangeActionProperties); exact h y θ

theorem torusExp_add [Fact FrameChangeActionProperties] (y : Fin 4 → ℝ) (θ θ' : ℝ) : torusExp y (θ + θ') = torusExp y θ * torusExp y θ' := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, h, -⟩ := (Fact.out : FrameChangeActionProperties); exact h y θ θ'

theorem continuous_torusExp [Fact FrameChangeActionProperties] (y : Fin 4 → ℝ) : Continuous (torusExp y) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := (Fact.out : FrameChangeActionProperties)
  exact continuous_iff_continuousAt.2 fun θ => (h y θ).continuousAt

theorem quaternionMul_groupAction_imaginaryUnitGauge_basePointSpinor [Fact FrameChangeActionProperties] : bifundamentalDoubletFirstRep.quaternionMul (imaginaryUnits 1) (bifundamentalDoubletFirstRep.groupAction imaginaryUnitGauge basePointSpinor) = basePointSpinor := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := (Fact.out : FrameChangeActionProperties); exact h

def centralElementOfSigns (e₁ e₂ : ℝ) : GaugeAmbientAlgebra 2 2 := (![(e₁ : ℍ), (e₂ : ℍ)], ![((-e₁ : ℝ) : ℂ), ((-e₁ : ℝ) : ℂ)])

theorem complexMulMatrix_neg (z : ℂ) (a b : Fin 2) : complexMulMatrix (-z) a b = -complexMulMatrix z a b := by
  fin_cases a <;> fin_cases b <;> simp [complexMulMatrix]

theorem conjImMatrix_neg (g : ℍ) (k l : Fin 3) : conjImMatrix (-g) k l = conjImMatrix g k l := by
  simp [conjImMatrix]

theorem blockDiagonal_bifundamentalMatrix_signs_eq_neg {e₁ e₂ : ℝ} (h1 : IsSign e₁) (h2 : IsSign e₂) (i j : BifundamentalIndex ⊕ Fin 2) :
    blockDiagonal (bifundamentalMatrix (e₁ : ℍ) (e₂ : ℍ) ((-e₁ : ℝ) : ℂ)) (doubletMatrix (e₁ : ℍ) ((-e₁ : ℝ) : ℂ)) i j =
      -blockDiagonal (bifundamentalMatrix 1 1 1) (doubletMatrix 1 1) i j := by
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;>
  rcases i with i | i <;> rcases j with j | j <;> simp [blockDiagonal, bifundamentalMatrix, doubletMatrix, complexMulMatrix_neg, conjImMatrix_neg]

theorem positiveAction_centralElementOfSigns {e₁ e₂ : ℝ} (h1 : IsSign e₁) (h2 : IsSign e₂) :
    bifundamentalDoubletFirstRep.positiveAction ((-1, -1, centralElementOfSigns e₁ e₂) : SpinGaugeMonoid 2 2) = bifundamentalDoubletFirstRep.positiveAction 1 := by
  refine ContinuousLinearMap.ext fun v => ?_
  apply PiLp.ext; intro i
  show (-1 : ℍ) * ∑ j, v j * blockDiagonal (bifundamentalMatrix (e₁ : ℍ) (e₂ : ℍ) ((-e₁ : ℝ) : ℂ)) (doubletMatrix (e₁ : ℍ) ((-e₁ : ℝ) : ℂ)) i j =
    (1 : ℍ) * ∑ j, v j * blockDiagonal (bifundamentalMatrix 1 1 1) (doubletMatrix 1 1) i j
  simp only [blockDiagonal_bifundamentalMatrix_signs_eq_neg h1 h2]
  simp [Finset.sum_neg_distrib, mul_neg]

theorem quaternionExpJ_mul_imaginaryUnits_of_cos_eq_zero (θ e : ℝ) (hc : Real.cos θ = 0) (hs : Real.sin θ = -e) : quaternionExpJ θ * imaginaryUnits 1 = (e : ℍ) := by
  ext <;> simp [quaternionExpJ, imaginaryUnits, hc, hs]

theorem quaternionExpJ_mul_imaginaryUnits_eq_neg_one (y : ℝ) (h : y = 1 / 6 ∨ y = -1 / 2) : quaternionExpJ (3 * Real.pi * y) * imaginaryUnits 1 = ((-1 : ℝ) : ℍ) := by
  rcases h with rfl | rfl
  · rw [show 3 * Real.pi * (1 / 6) = Real.pi / 2 by ring]
    exact quaternionExpJ_mul_imaginaryUnits_of_cos_eq_zero _ _ Real.cos_pi_div_two (by simp)
  · rw [show 3 * Real.pi * (-1 / 2) = Real.pi / 2 - 2 * Real.pi by ring]
    exact quaternionExpJ_mul_imaginaryUnits_of_cos_eq_zero _ _ (by rw [Real.cos_sub_two_pi, Real.cos_pi_div_two])
      (by rw [Real.sin_sub_two_pi, Real.sin_pi_div_two]; norm_num)

theorem quaternionExpJ_mul_imaginaryUnits_eq_one (y : ℝ) (h : y = -1 / 6 ∨ y = 1 / 2) : quaternionExpJ (3 * Real.pi * y) * imaginaryUnits 1 = ((1 : ℝ) : ℍ) := by
  rcases h with rfl | rfl
  · rw [show 3 * Real.pi * (-1 / 6) = -(Real.pi / 2) by ring]
    exact quaternionExpJ_mul_imaginaryUnits_of_cos_eq_zero _ _ (by simp) (by simp)
  · rw [show 3 * Real.pi * (1 / 2) = -(Real.pi / 2) + 2 * Real.pi by ring]
    exact quaternionExpJ_mul_imaginaryUnits_of_cos_eq_zero _ _ (by rw [Real.cos_add_two_pi]; simp) (by rw [Real.sin_add_two_pi]; simp)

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

theorem torusExp_mul_imaginaryUnitGauge_eq_centralElementOfSigns {y : Fin 4 → ℝ} {e₁ e₂ : ℝ} (h0 : quaternionExpJ (3 * Real.pi * y 0) * imaginaryUnits 1 = (e₁ : ℍ))
    (h1 : quaternionExpJ (3 * Real.pi * y 1) * imaginaryUnits 1 = (e₂ : ℍ))
    (h2 : Complex.exp (((3 * Real.pi : ℝ) : ℂ) * y 2 * Complex.I) = ((-e₁ : ℝ) : ℂ))
    (h3 : Complex.exp (((3 * Real.pi : ℝ) : ℂ) * y 3 * Complex.I) = ((-e₁ : ℝ) : ℂ)) :
    torusExp y (3 * Real.pi) * imaginaryUnitGauge = centralElementOfSigns e₁ e₂ := by
  refine Prod.ext (funext fun a => ?_) (funext fun b => ?_)
  · fin_cases a
    · exact (show quaternionExpJ (3 * Real.pi * y 0) * imaginaryUnits 1 = _ from h0)
    · exact (show quaternionExpJ (3 * Real.pi * y 1) * imaginaryUnits 1 = _ from h1)
  · fin_cases b
    · exact (show Complex.exp (((3 * Real.pi : ℝ) : ℂ) * y 2 * Complex.I) * 1 = _ by rw [mul_one, h2]; rfl)
    · exact (show Complex.exp (((3 * Real.pi : ℝ) : ℂ) * y 3 * Complex.I) * 1 = _ by rw [mul_one, h3]; rfl)

theorem exists_signs_torusExp_mul_imaginaryUnitGauge_eq {y : Fin 4 → ℝ} (hy : y ∈ positiveClassTypes) :
    ∃ e₁ e₂ : ℝ, IsSign e₁ ∧ IsSign e₂ ∧ torusExp y (3 * Real.pi) * imaginaryUnitGauge = centralElementOfSigns e₁ e₂ := by
  obtain ⟨h01, h1⟩ := hy
  rcases h01 with ⟨h0, k, l, h2, h3⟩ | ⟨h0, k, l, h2, h3⟩
  · exact ⟨-1, -1, Or.inr rfl, Or.inr rfl, torusExp_mul_imaginaryUnitGauge_eq_centralElementOfSigns (quaternionExpJ_mul_imaginaryUnits_eq_neg_one _ h0) (quaternionExpJ_mul_imaginaryUnits_eq_neg_one _ h1)
      (by rw [exp_three_pi_mul_I_eq_one k _ h2]; norm_num) (by rw [exp_three_pi_mul_I_eq_one l _ h3]; norm_num)⟩
  · exact ⟨1, -1, Or.inl rfl, Or.inr rfl, torusExp_mul_imaginaryUnitGauge_eq_centralElementOfSigns (quaternionExpJ_mul_imaginaryUnits_eq_one _ h0) (quaternionExpJ_mul_imaginaryUnits_eq_neg_one _ h1)
      (by rw [exp_three_pi_mul_I_eq_neg_one k _ h2]) (by rw [exp_three_pi_mul_I_eq_neg_one l _ h3])⟩

@[simp] theorem imaginaryUnits_one_re : (imaginaryUnits 1).re = 0 := rfl
@[simp] theorem imaginaryUnits_one_imI : (imaginaryUnits 1).imI = 0 := rfl
@[simp] theorem imaginaryUnits_one_imJ : (imaginaryUnits 1).imJ = 1 := rfl
@[simp] theorem imaginaryUnits_one_imK : (imaginaryUnits 1).imK = 0 := rfl
@[simp] theorem quaternionExpJ_re (a : ℝ) : (quaternionExpJ a).re = Real.cos a := rfl
@[simp] theorem quaternionExpJ_imI (a : ℝ) : (quaternionExpJ a).imI = 0 := rfl
@[simp] theorem quaternionExpJ_imJ (a : ℝ) : (quaternionExpJ a).imJ = Real.sin a := rfl
@[simp] theorem quaternionExpJ_imK (a : ℝ) : (quaternionExpJ a).imK = 0 := rfl

theorem imaginaryUnits_one_mul_self : imaginaryUnits 1 * imaginaryUnits 1 = (-1 : ℍ) := by
  ext <;> simp [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]

theorem quaternionMul_groupAction_torusExp_three_mul_pi_eq_self [Fact FrameChangeActionProperties] {y : Fin 4 → ℝ} (hy : y ∈ positiveClassTypes) :
    bifundamentalDoubletFirstRep.quaternionMul (imaginaryUnits 1) (bifundamentalDoubletFirstRep.groupAction (torusExp y (3 * Real.pi)) basePointSpinor) = basePointSpinor := by
  obtain ⟨e₁, e₂, h1, h2, hT⟩ := exists_signs_torusExp_mul_imaginaryUnitGauge_eq hy
  have hT' : torusExp y (3 * Real.pi) = centralElementOfSigns e₁ e₂ * star imaginaryUnitGauge := by
    rw [← hT, mul_assoc, Unitary.mul_star_self_of_mem imaginaryUnitGauge_mem_unitary, mul_one]
  have a1 : bifundamentalDoubletFirstRep.groupAction (star imaginaryUnitGauge) basePointSpinor = bifundamentalDoubletFirstRep.quaternionMul (imaginaryUnits 1) basePointSpinor := by
    conv_lhs => rw [← quaternionMul_groupAction_imaginaryUnitGauge_basePointSpinor]
    rw [groupAction_quaternionMul_apply, groupAction_star_groupAction_apply imaginaryUnitGauge_mem_unitary]
  have hc : bifundamentalDoubletFirstRep.positiveAction ((-1, -1, centralElementOfSigns e₁ e₂) : SpinGaugeMonoid 2 2) basePointSpinor = bifundamentalDoubletFirstRep.positiveAction 1 basePointSpinor := by rw [positiveAction_centralElementOfSigns h1 h2]
  have h1' : bifundamentalDoubletFirstRep.positiveAction (1 : SpinGaugeMonoid 2 2) basePointSpinor = basePointSpinor := by
    show bifundamentalDoubletFirstRep.quaternionMul 1 (bifundamentalDoubletFirstRep.groupAction 1 basePointSpinor) = basePointSpinor
    rw [bifundamentalDoubletFirstRep_isQuaternionicUnitary.groupAction_one, bifundamentalDoubletFirstRep_isQuaternionicUnitary.quaternionMul_one]; rfl
  rw [h1'] at hc
  rw [hT', groupAction_mul_apply, a1, groupAction_quaternionMul_apply, ← quaternionMul_mul_apply, imaginaryUnits_one_mul_self]
  exact hc

theorem torusExp_neg_threeHalves_smul_neg_two_mul_pi {y : Fin 4 → ℝ} :
    torusExp (-(3 / 2 : ℝ) • y) (-(2 * Real.pi)) = torusExp y (3 * Real.pi) := by
  refine Prod.ext (funext fun a => ?_) (funext fun b => ?_)
  · fin_cases a
    · show quaternionExpJ (-(2 * Real.pi) * (-(3 / 2 : ℝ) * y 0)) = quaternionExpJ (3 * Real.pi * y 0)
      congr 1; ring
    · show quaternionExpJ (-(2 * Real.pi) * (-(3 / 2 : ℝ) * y 1)) = quaternionExpJ (3 * Real.pi * y 1)
      congr 1; ring
  · fin_cases b
    · show Complex.exp (((-(2 * Real.pi) : ℝ) : ℂ) * ((-(3 / 2 : ℝ) * y 2 : ℝ) : ℂ) * Complex.I) =
        Complex.exp (((3 * Real.pi : ℝ) : ℂ) * (y 2 : ℂ) * Complex.I)
      congr 1; push_cast; ring
    · show Complex.exp (((-(2 * Real.pi) : ℝ) : ℂ) * ((-(3 / 2 : ℝ) * y 3 : ℝ) : ℂ) * Complex.I) =
        Complex.exp (((3 * Real.pi : ℝ) : ℂ) * (y 3 : ℂ) * Complex.I)
      congr 1; push_cast; ring

theorem quaternionExpJ_add (a b : ℝ) : quaternionExpJ (a + b) = quaternionExpJ a * quaternionExpJ b := by
  ext <;> simp [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
    Real.cos_add, Real.sin_add] <;> ring

theorem quaternionExpJ_pi_div_two : quaternionExpJ (Real.pi / 2) = imaginaryUnits 1 := by
  ext <;> simp

theorem quaternionMul_groupAction_torusExp_sub_two_mul_pi [Fact FrameChangeActionProperties] {y : Fin 4 → ℝ} (hy : y ∈ positiveClassTypes) (θ : ℝ) :
    bifundamentalDoubletFirstRep.quaternionMul (quaternionExpJ (-((θ - 2 * Real.pi) / 2) / 2)) (bifundamentalDoubletFirstRep.groupAction (torusExp (-(3 / 2 : ℝ) • y) (θ - 2 * Real.pi)) basePointSpinor) =
      bifundamentalDoubletFirstRep.quaternionMul (quaternionExpJ (-θ / 4)) (bifundamentalDoubletFirstRep.groupAction (torusExp (-(3 / 2 : ℝ) • y) θ) basePointSpinor) := by
  rw [show -((θ - 2 * Real.pi) / 2) / 2 = -θ / 4 + Real.pi / 2 by ring, quaternionExpJ_add, quaternionExpJ_pi_div_two, quaternionMul_mul_apply,
    sub_eq_add_neg, torusExp_add, groupAction_mul_apply, torusExp_neg_threeHalves_smul_neg_two_mul_pi, ← groupAction_quaternionMul_apply _ (imaginaryUnits 1) (bifundamentalDoubletFirstRep.groupAction _ basePointSpinor), quaternionMul_groupAction_torusExp_three_mul_pi_eq_self hy]

theorem arg_ofReal_mul_exp_eq_or_eq_sub_two_mul_pi {R θ : ℝ} (hR : 0 < R) (hθ : θ ∈ Set.Icc 0 (2 * Real.pi)) :
    Complex.arg ((R : ℂ) * Complex.exp (θ * Complex.I)) = θ ∨
      Complex.arg ((R : ℂ) * Complex.exp (θ * Complex.I)) = θ - 2 * Real.pi := by
  obtain ⟨h0, h1⟩ := hθ
  have hpi := Real.pi_pos
  rcases le_or_gt θ Real.pi with h | h
  · left
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    push_cast
    exact Complex.arg_mul_cos_add_sin_mul_I hR ⟨by linarith, h⟩
  · right
    have e : Complex.exp (θ * Complex.I) = Complex.exp (((θ - 2 * Real.pi : ℝ) : ℂ) * Complex.I) := by
      rw [show ((θ - 2 * Real.pi : ℝ) : ℂ) * Complex.I = θ * Complex.I - 2 * Real.pi * Complex.I by
        push_cast; ring, Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]
    rw [e, Complex.exp_mul_I]
    push_cast
    have := Complex.arg_mul_cos_add_sin_mul_I (r := R) (θ := θ - 2 * Real.pi) hR ⟨by linarith, by linarith⟩
    push_cast at this
    exact this

theorem quaternionExpJ_mul_imaginaryUnits_one_eq_one {y : Fin 4 → ℝ} (h : y 1 = 1 / 6 ∨ y 1 = -1 / 2) :
    quaternionExpJ (2 * Real.pi * (-(3 / 2 : ℝ) * y 1)) * imaginaryUnits 1 = 1 := by
  have e : quaternionExpJ (2 * Real.pi * (-(3 / 2 : ℝ) * y 1)) * imaginaryUnits 1 = ((1 : ℝ) : ℍ) := by
    rcases h with h | h <;> rw [h]
    · rw [show 2 * Real.pi * (-(3 / 2 : ℝ) * (1 / 6)) = -(Real.pi / 2) by ring]
      exact quaternionExpJ_mul_imaginaryUnits_of_cos_eq_zero _ _ (by simp) (by simp)
    · rw [show 2 * Real.pi * (-(3 / 2 : ℝ) * (-1 / 2)) = -(Real.pi / 2) + 2 * Real.pi by ring]
      exact quaternionExpJ_mul_imaginaryUnits_of_cos_eq_zero _ _ (by rw [Real.cos_add_two_pi]; simp) (by rw [Real.sin_add_two_pi]; simp)
  rw [e]; simp

end TorusExpCentralElement
open TorusExpCentralElement

theorem rotatingSeedClassPositive_holds [Fact FrameChangeActionProperties] : RotatingSeedClassPositive := by
  intro y hy R δ hR hδ
  refine ⟨torusExp (-(3 / 2 : ℝ) • y), continuous_torusExp _, torusExp_mem_unitary _, ?_, ?_⟩
  · intro θ hθ
    have e : bifundamentalDoubletFirstRep.positiveAction (branchedFrameChange y ((R : ℂ) * Complex.exp (θ * Complex.I))) basePointSpinor =
        bifundamentalDoubletFirstRep.quaternionMul (quaternionExpJ (-θ / 4)) (bifundamentalDoubletFirstRep.groupAction (torusExp (-(3 / 2 : ℝ) • y) θ) basePointSpinor) := by
      rcases arg_ofReal_mul_exp_eq_or_eq_sub_two_mul_pi hR hθ with h | h
      · show bifundamentalDoubletFirstRep.quaternionMul (quaternionExpJ (-(Complex.arg _ / 2) / 2)) (bifundamentalDoubletFirstRep.groupAction (torusExp _ (Complex.arg _)) basePointSpinor) = _
        rw [h, show -(θ / 2) / 2 = -θ / 4 by ring]
      · show bifundamentalDoubletFirstRep.quaternionMul (quaternionExpJ (-(Complex.arg _ / 2) / 2)) (bifundamentalDoubletFirstRep.groupAction (torusExp _ (Complex.arg _)) basePointSpinor) = _
        rw [h]; exact quaternionMul_groupAction_torusExp_sub_two_mul_pi hy θ
    dsimp only
    rw [e, sub_self, norm_zero]; exact hδ
  · have h0 : (torusExp (-(3 / 2 : ℝ) • y) 0).1 1 = 1 := by
      show quaternionExpJ (0 * _) = 1
      ext <;> simp
    have h1 : (torusExp (-(3 / 2 : ℝ) • y) (2 * Real.pi)).1 1 = quaternionExpJ (2 * Real.pi * (-(3 / 2 : ℝ) * y 1)) := by
      simp [torusExp]
    rw [h0, h1, quaternionExpJ_mul_imaginaryUnits_one_eq_one hy.2]
    simp

instance instFactRotatingSeedClassPositive [Fact FrameChangeActionProperties] : Fact RotatingSeedClassPositive := ⟨rotatingSeedClassPositive_holds⟩

end MonopoleEquations
