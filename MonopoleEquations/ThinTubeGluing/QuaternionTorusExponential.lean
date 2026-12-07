import MonopoleEquations.ThinTubeGluing.ModelSolutionData
import MonopoleEquations.GaugeRepresentations.QuaternionicRepresentationFacts
import MonopoleEquations.GaugeRepresentations.GaugeAlgebraAdjointAction
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open Set Metric
noncomputable section
namespace MonopoleEquations
namespace MomentMapSlice
open PlanarFieldEquations DeckPeriodicTubeSolutions

theorem bifundamentalDoubletFirstRep_isQuaternionicUnitary : bifundamentalDoubletFirstRep.IsQuaternionicUnitary := QuaternionicRepresentationFacts.bifundamentalDoubletFirstRepIsQuaternionicUnitary

theorem quaternionMul_mul_apply (a b : ℍ) (v : MatterSpace) : bifundamentalDoubletFirstRep.quaternionMul (a * b) v = bifundamentalDoubletFirstRep.quaternionMul a (bifundamentalDoubletFirstRep.quaternionMul b v) := by
  rw [bifundamentalDoubletFirstRep_isQuaternionicUnitary.quaternionMul_mul]; rfl
theorem quaternionMul_one_apply (v : MatterSpace) : bifundamentalDoubletFirstRep.quaternionMul 1 v = v := by rw [bifundamentalDoubletFirstRep_isQuaternionicUnitary.quaternionMul_one]; rfl
theorem groupAction_mul_apply (g h : GaugeAmbientAlgebra 2 2) (v : MatterSpace) : bifundamentalDoubletFirstRep.groupAction (g * h) v = bifundamentalDoubletFirstRep.groupAction g (bifundamentalDoubletFirstRep.groupAction h v) := by
  rw [bifundamentalDoubletFirstRep_isQuaternionicUnitary.groupAction_mul]; rfl
theorem groupAction_one_apply (v : MatterSpace) : bifundamentalDoubletFirstRep.groupAction 1 v = v := by rw [bifundamentalDoubletFirstRep_isQuaternionicUnitary.groupAction_one]; rfl
theorem groupAction_quaternionMul_apply (g : GaugeAmbientAlgebra 2 2) (a : ℍ) (v : MatterSpace) : bifundamentalDoubletFirstRep.groupAction g (bifundamentalDoubletFirstRep.quaternionMul a v) = bifundamentalDoubletFirstRep.quaternionMul a (bifundamentalDoubletFirstRep.groupAction g v) := by
  have := congrArg (fun F => F v) (bifundamentalDoubletFirstRep_isQuaternionicUnitary.groupAction_commute_quaternionMul g a); simpa using this

theorem quaternionExpJ_add (a b : ℝ) : quaternionExpJ (a + b) = quaternionExpJ a * quaternionExpJ b := by
  ext <;> simp [quaternionExpJ, Real.cos_add, Real.sin_add] <;> ring
theorem quaternionExpJ_zero : quaternionExpJ 0 = 1 := by ext <;> simp [quaternionExpJ]
theorem star_quaternionExpJ (a : ℝ) : star (quaternionExpJ a) = quaternionExpJ (-a) := by
  ext <;> simp [quaternionExpJ]
theorem norm_quaternionExpJ (a : ℝ) : ‖quaternionExpJ a‖ = 1 := by
  have h : ‖quaternionExpJ a‖ * ‖quaternionExpJ a‖ = 1 := by
    rw [← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
    simp [quaternionExpJ]
  nlinarith [norm_nonneg (quaternionExpJ a)]
theorem quaternionExpJ_eq_cos_add_sin (a : ℝ) : quaternionExpJ a = Real.cos a • (1 : ℍ) + Real.sin a • imaginaryUnits 1 := by
  ext <;> simp [quaternionExpJ, imaginaryUnits]
theorem contDiff_quaternionExpJ : ContDiff ℝ ∞ quaternionExpJ := by
  have : quaternionExpJ = fun a => Real.cos a • (1 : ℍ) + Real.sin a • imaginaryUnits 1 := funext quaternionExpJ_eq_cos_add_sin
  rw [this]
  exact (Real.contDiff_cos.smul contDiff_const).add (Real.contDiff_sin.smul contDiff_const)

def torusFrameChange (y : Fin 4 → ℝ) (θ : ℝ) : GaugeAmbientAlgebra 2 2 := torusExp (-(3 / 2 : ℝ) • y) θ
def rotatingSeed (y : Fin 4 → ℝ) (θ : ℝ) : MatterSpace := bifundamentalDoubletFirstRep.quaternionMul (quaternionExpJ (-(θ / 2) / 2)) (bifundamentalDoubletFirstRep.groupAction (torusFrameChange y θ) basePointSpinor)

theorem rotatingSeed_eq_apply_arg_complexCoord (y : Fin 4 → ℝ) (x : RealFourSpace) : rotatingSeedOfType y x = rotatingSeed y (Complex.arg (planeComplexCoord x)) := rfl

theorem torusExp_smul (c : ℝ) (y : Fin 4 → ℝ) (θ : ℝ) : torusExp (c • y) θ = torusExp y (θ * c) := by
  refine Prod.ext ?_ ?_ <;> funext i <;> fin_cases i <;> simp [torusExp] <;> congr 1 <;> push_cast <;> ring
theorem torusExp_zero (y : Fin 4 → ℝ) : torusExp y 0 = 1 := by
  refine Prod.ext ?_ ?_ <;> funext i <;> fin_cases i <;> simp [torusExp, quaternionExpJ_zero]
theorem contDiff_torusExp (y : Fin 4 → ℝ) : ContDiff ℝ ∞ (torusExp y) := by
  unfold torusExp
  refine ContDiff.prodMk ?_ ?_
  · refine contDiff_pi.2 fun i => ?_
    fin_cases i
    · exact contDiff_quaternionExpJ.comp (contDiff_id.mul contDiff_const)
    · exact contDiff_quaternionExpJ.comp (contDiff_id.mul contDiff_const)
  · refine contDiff_pi.2 fun i => ?_
    fin_cases i
    · exact ((Complex.ofRealCLM.contDiff.mul contDiff_const).mul contDiff_const).cexp
    · exact ((Complex.ofRealCLM.contDiff.mul contDiff_const).mul contDiff_const).cexp

theorem quaternionExpJ_mul_imaginaryUnit_of_cos_eq_zero (x e : ℝ) (hc : Real.cos x = 0) (hs : Real.sin x = -e) : quaternionExpJ x * imaginaryUnits 1 = (e : ℍ) := by
  ext <;> simp [quaternionExpJ, imaginaryUnits, hc, hs]

theorem quaternionExpJ_mul_imaginaryUnit_eq_one (a : ℝ) (h : a = 1 / 6 ∨ a = -1 / 2) :
    quaternionExpJ (-(2 * Real.pi * (3 / 2 * a))) * imaginaryUnits 1 = 1 := by
  rcases h with h | h <;> subst h
  · rw [show -(2 * Real.pi * (3 / 2 * (1 / 6 : ℝ))) = -(Real.pi / 2) by ring,
      quaternionExpJ_mul_imaginaryUnit_of_cos_eq_zero _ 1 (by simp) (by simp)]; simp
  · rw [show -(2 * Real.pi * (3 / 2 * (-1 / 2 : ℝ))) = Real.pi / 2 + Real.pi by ring,
      quaternionExpJ_mul_imaginaryUnit_of_cos_eq_zero _ 1 (by rw [Real.cos_add_pi]; simp) (by rw [Real.sin_add_pi]; simp)]; simp
theorem quaternionExpJ_mul_imaginaryUnit_eq_neg_one (a : ℝ) (h : a = -1 / 6 ∨ a = 1 / 2) :
    quaternionExpJ (-(2 * Real.pi * (3 / 2 * a))) * imaginaryUnits 1 = -1 := by
  rcases h with h | h <;> subst h
  · rw [show -(2 * Real.pi * (3 / 2 * (-1 / 6 : ℝ))) = Real.pi / 2 by ring,
      quaternionExpJ_mul_imaginaryUnit_of_cos_eq_zero _ (-1) (by simp) (by simp)]; simp
  · rw [show -(2 * Real.pi * (3 / 2 * (1 / 2 : ℝ))) = -(Real.pi / 2 + Real.pi) by ring,
      quaternionExpJ_mul_imaginaryUnit_of_cos_eq_zero _ (-1) (by rw [Real.cos_neg, Real.cos_add_pi]; simp)
        (by rw [Real.sin_neg, Real.sin_add_pi]; simp)]; simp
theorem cexp_neg_three_pi_mul_eq_one (a : ℝ) (k : ℤ) (h : a = 2 * k / 3) :
    Complex.exp (-(2 * ↑Real.pi * (3 / 2 * (a : ℂ)) * Complex.I)) = 1 := by
  rw [Complex.exp_eq_one_iff]; exact ⟨-k, by rw [h]; push_cast; ring⟩
theorem cexp_neg_three_pi_mul_eq_neg_one (a : ℝ) (k : ℤ) (h : a = 1 / 3 + 2 * k / 3) :
    Complex.exp (-(2 * ↑Real.pi * (3 / 2 * (a : ℂ)) * Complex.I)) = -1 := by
  rw [show -(2 * ↑Real.pi * (3 / 2 * (a : ℂ)) * Complex.I) =
      ↑Real.pi * Complex.I + ((-(k + 1) : ℤ) : ℂ) * (2 * ↑Real.pi * Complex.I) by rw [h]; push_cast; ring,
    Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_int_mul_two_pi_mul_I]; simp

theorem exists_torusFrameChange_two_pi_mul_eq_centralElement (y : Fin 4 → ℝ) (hy : y ∈ positiveClassTypes) : ∃ e : ℝ, IsSign e ∧
    torusFrameChange y (2 * Real.pi) * imaginaryUnitGauge = centralElement ![e, 1] ![(e : ℂ), e] := by
  obtain ⟨h02, h1⟩ := hy
  rcases h02 with ⟨h0, k, l, h2, h3⟩ | ⟨h0, k, l, h2, h3⟩
  · refine ⟨1, Or.inl rfl, ?_⟩
    refine Prod.ext ?_ ?_ <;> funext i <;> fin_cases i <;> simp [torusFrameChange, torusExp, imaginaryUnitGauge, centralElement]
    · exact quaternionExpJ_mul_imaginaryUnit_eq_one _ h0
    · exact quaternionExpJ_mul_imaginaryUnit_eq_one _ h1
    · exact cexp_neg_three_pi_mul_eq_one _ k h2
    · exact cexp_neg_three_pi_mul_eq_one _ l h3
  · refine ⟨-1, Or.inr rfl, ?_⟩
    refine Prod.ext ?_ ?_ <;> funext i <;> fin_cases i <;> simp [torusFrameChange, torusExp, imaginaryUnitGauge, centralElement]
    · exact quaternionExpJ_mul_imaginaryUnit_eq_neg_one _ h0
    · exact quaternionExpJ_mul_imaginaryUnit_eq_one _ h1
    · exact cexp_neg_three_pi_mul_eq_neg_one _ k h2
    · exact cexp_neg_three_pi_mul_eq_neg_one _ l h3

section
variable (hA : FrameChangeActionProperties)
include hA

theorem imaginaryUnitGauge_mem_unitary : imaginaryUnitGauge ∈ unitary (GaugeAmbientAlgebra 2 2) := hA.2.2.2.2.2.2.2.2.1
theorem torusExp_mem_unitary (y : Fin 4 → ℝ) (θ : ℝ) : torusExp y θ ∈ unitary (GaugeAmbientAlgebra 2 2) := hA.2.2.2.2.2.2.2.2.2.1 y θ
theorem torusExp_add (y : Fin 4 → ℝ) (θ θ' : ℝ) : torusExp y (θ + θ') = torusExp y θ * torusExp y θ' :=
  hA.2.2.2.2.2.2.2.2.2.2.1 y θ θ'
theorem torusExp_mul_imaginaryUnitGauge_comm (y : Fin 4 → ℝ) (θ : ℝ) : torusExp y θ * imaginaryUnitGauge = imaginaryUnitGauge * torusExp y θ := hA.2.2.2.2.2.2.2.2.2.2.2.1 y θ
theorem positiveAction_negationLift_basePointSpinor : bifundamentalDoubletFirstRep.positiveAction negationLift basePointSpinor = basePointSpinor := hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem star_imaginaryUnitGauge_mul_torusExp_comm (y : Fin 4 → ℝ) (t : ℝ) : star imaginaryUnitGauge * torusExp y t = torusExp y t * star imaginaryUnitGauge := by
  have hnG := imaginaryUnitGauge_mem_unitary hA
  calc star imaginaryUnitGauge * torusExp y t = star imaginaryUnitGauge * torusExp y t * (imaginaryUnitGauge * star imaginaryUnitGauge) := by
        rw [Unitary.mul_star_self_of_mem hnG, mul_one]
    _ = star imaginaryUnitGauge * (torusExp y t * imaginaryUnitGauge) * star imaginaryUnitGauge := by simp only [mul_assoc]
    _ = star imaginaryUnitGauge * (imaginaryUnitGauge * torusExp y t) * star imaginaryUnitGauge := by rw [torusExp_mul_imaginaryUnitGauge_comm hA]
    _ = torusExp y t * star imaginaryUnitGauge := by rw [← mul_assoc, Unitary.star_mul_self_of_mem hnG, one_mul]

theorem quaternionMul_groupAction_star_basePointSpinor : bifundamentalDoubletFirstRep.quaternionMul (quaternionExpJ (-(Real.pi / 2))) (bifundamentalDoubletFirstRep.groupAction (star imaginaryUnitGauge) basePointSpinor) = basePointSpinor := by
  have h1 : bifundamentalDoubletFirstRep.quaternionMul (imaginaryUnits 1) (bifundamentalDoubletFirstRep.groupAction imaginaryUnitGauge basePointSpinor) = basePointSpinor := by
    have := positiveAction_negationLift_basePointSpinor hA; simpa [QuaternionicRepresentation.positiveAction, negationLift] using this
  have h2 : bifundamentalDoubletFirstRep.groupAction (star imaginaryUnitGauge) basePointSpinor = bifundamentalDoubletFirstRep.quaternionMul (imaginaryUnits 1) basePointSpinor := by
    calc bifundamentalDoubletFirstRep.groupAction (star imaginaryUnitGauge) basePointSpinor = bifundamentalDoubletFirstRep.groupAction (star imaginaryUnitGauge) (bifundamentalDoubletFirstRep.quaternionMul (imaginaryUnits 1) (bifundamentalDoubletFirstRep.groupAction imaginaryUnitGauge basePointSpinor)) := by rw [h1]
      _ = bifundamentalDoubletFirstRep.quaternionMul (imaginaryUnits 1) (bifundamentalDoubletFirstRep.groupAction (star imaginaryUnitGauge) (bifundamentalDoubletFirstRep.groupAction imaginaryUnitGauge basePointSpinor)) := groupAction_quaternionMul_apply _ _ _
      _ = bifundamentalDoubletFirstRep.quaternionMul (imaginaryUnits 1) basePointSpinor := by
        rw [← groupAction_mul_apply, Unitary.star_mul_self_of_mem (imaginaryUnitGauge_mem_unitary hA), groupAction_one_apply]
  rw [h2, ← quaternionMul_mul_apply, show quaternionExpJ (-(Real.pi / 2)) * imaginaryUnits 1 = 1 by ext <;> simp [quaternionExpJ, imaginaryUnits], quaternionMul_one_apply]

theorem groupAction_torusFrameChange_two_pi (y : Fin 4 → ℝ) (hy : y ∈ positiveClassTypes) : bifundamentalDoubletFirstRep.groupAction (torusFrameChange y (2 * Real.pi)) = bifundamentalDoubletFirstRep.groupAction (star imaginaryUnitGauge) := by
  obtain ⟨e, he, hT⟩ := exists_torusFrameChange_two_pi_mul_eq_centralElement y hy
  have hnG := imaginaryUnitGauge_mem_unitary hA
  have hTu : torusFrameChange y (2 * Real.pi) ∈ unitary (GaugeAmbientAlgebra 2 2) := torusExp_mem_unitary hA _ _
  have hγ : bifundamentalDoubletFirstRep.groupAction (torusFrameChange y (2 * Real.pi) * imaginaryUnitGauge) = 1 :=
    (QuaternionicRepresentationFacts.bifundamentalDoubletFirstRepKernel _ (Submonoid.mul_mem _ hTu hnG)).2 ⟨e, 1, he, Or.inl rfl, hT⟩
  calc bifundamentalDoubletFirstRep.groupAction (torusFrameChange y (2 * Real.pi)) = bifundamentalDoubletFirstRep.groupAction (torusFrameChange y (2 * Real.pi) * imaginaryUnitGauge * star imaginaryUnitGauge) := by
        rw [mul_assoc, Unitary.mul_star_self_of_mem hnG, mul_one]
    _ = bifundamentalDoubletFirstRep.groupAction (torusFrameChange y (2 * Real.pi) * imaginaryUnitGauge) * bifundamentalDoubletFirstRep.groupAction (star imaginaryUnitGauge) := bifundamentalDoubletFirstRep_isQuaternionicUnitary.groupAction_mul _ _
    _ = bifundamentalDoubletFirstRep.groupAction (star imaginaryUnitGauge) := by rw [hγ, one_mul]

theorem rotatingSeed_add_two_pi (y : Fin 4 → ℝ) (hy : y ∈ positiveClassTypes) (θ : ℝ) : rotatingSeed y (θ + 2 * Real.pi) = rotatingSeed y θ := by
  have e1 : quaternionExpJ (-((θ + 2 * Real.pi) / 2) / 2) = quaternionExpJ (-(θ / 2) / 2) * quaternionExpJ (-(Real.pi / 2)) := by
    rw [← quaternionExpJ_add]; congr 1; ring
  have hT2 : bifundamentalDoubletFirstRep.groupAction (torusFrameChange y (2 * Real.pi)) basePointSpinor = bifundamentalDoubletFirstRep.groupAction (star imaginaryUnitGauge) basePointSpinor := by rw [groupAction_torusFrameChange_two_pi hA y hy]
  unfold rotatingSeed
  rw [show torusFrameChange y (θ + 2 * Real.pi) = torusFrameChange y θ * torusFrameChange y (2 * Real.pi) from torusExp_add hA _ _ _, e1, quaternionMul_mul_apply,
    groupAction_mul_apply, ← groupAction_quaternionMul_apply, hT2, quaternionMul_groupAction_star_basePointSpinor hA]

theorem rotatingSeed_add_two_pi_mul_int (y : Fin 4 → ℝ) (hy : y ∈ positiveClassTypes) (θ : ℝ) (n : ℤ) :
    rotatingSeed y (θ + 2 * Real.pi * n) = rotatingSeed y θ := by
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [show θ + 2 * Real.pi * ((n : ℤ) + 1 : ℤ) = (θ + 2 * Real.pi * n) + 2 * Real.pi by push_cast; ring,
      rotatingSeed_add_two_pi hA y hy]
    exact_mod_cast ih
  | pred n ih =>
    rw [← ih, ← rotatingSeed_add_two_pi hA y hy (θ + 2 * Real.pi * ((-(n : ℤ) - 1 : ℤ)))]
    congr 1; push_cast; ring

theorem rotatingSeed_congr_angle (y : Fin 4 → ℝ) (hy : y ∈ positiveClassTypes) (a b : ℝ) (h : (a : Real.Angle) = b) : rotatingSeed y a = rotatingSeed y b := by
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 h
  rw [show a = b + 2 * Real.pi * k by linarith, rotatingSeed_add_two_pi_mul_int hA y hy]

theorem typeIsotropy_mem_unitary (y : Fin 4 → ℝ) : typeIsotropy y ∈ unitary (GaugeAmbientAlgebra 2 2) :=
  Submonoid.mul_mem _ (torusExp_mem_unitary hA _ _) (Unitary.star_mem (imaginaryUnitGauge_mem_unitary hA))

theorem typeIsotropy_mul_torusFrameChange (y : Fin 4 → ℝ) (θ : ℝ) : typeIsotropy y * torusFrameChange y (θ + 2 * Real.pi / 3) = torusFrameChange y θ * star imaginaryUnitGauge := by
  simp only [typeIsotropy, torusFrameChange, torusExp_smul]
  rw [mul_assoc, star_imaginaryUnitGauge_mul_torusExp_comm hA, ← mul_assoc, ← torusExp_add hA]
  congr 2; ring

theorem positiveAction_rotationLift_rotatingSeed (y : Fin 4 → ℝ) (θ : ℝ) :
    bifundamentalDoubletFirstRep.positiveAction (rotationLift thirdTurnAngle (typeIsotropy y)) (rotatingSeed y (θ + 2 * Real.pi / 3)) = rotatingSeed y θ := by
  have e1 : quaternionExpJ (-thirdTurnAngle / 2) * quaternionExpJ (-((θ + 2 * Real.pi / 3) / 2) / 2) = quaternionExpJ (-(θ / 2) / 2) * quaternionExpJ (-(Real.pi / 2)) := by
    rw [← quaternionExpJ_add, ← quaternionExpJ_add]; congr 1; simp only [thirdTurnAngle]; ring
  simp only [QuaternionicRepresentation.positiveAction, rotationLift, rotatingSeed, ContinuousLinearMap.mul_apply]
  rw [groupAction_quaternionMul_apply, ← quaternionMul_mul_apply, ← groupAction_mul_apply, typeIsotropy_mul_torusFrameChange hA, e1, quaternionMul_mul_apply, groupAction_mul_apply, ← groupAction_quaternionMul_apply, quaternionMul_groupAction_star_basePointSpinor hA]

end

theorem complexCoord_ofCoords (u : ℂ) (δ μ : ℝ) : planeComplexCoord (ofCoords u δ μ) = u := by
  apply Complex.ext <;> simp [planeComplexCoord, ofCoords]
theorem complexCoord_screwMotion (L : DeckLattice) (x : RealFourSpace) : planeComplexCoord (L.screwMotion x) = cubeRootOfUnity * planeComplexCoord x := by
  simp [DeckLattice.screwMotion, DeckLattice.deckTransform, complexCoord_ofCoords]
theorem complexCoord_translation (L : DeckLattice) (x : RealFourSpace) : planeComplexCoord (L.translation x) = planeComplexCoord x := by
  simp [DeckLattice.translation, DeckLattice.deckTransform, complexCoord_ofCoords]
theorem arg_cubeRootOfUnity : Complex.arg cubeRootOfUnity = 2 * Real.pi / 3 := by
  rw [cubeRootOfUnity, Complex.arg_exp_mul_I, toIocMod_eq_self]
  constructor <;> linarith [Real.pi_pos]
theorem cubeRootOfUnity_ne_zero : cubeRootOfUnity ≠ 0 := Complex.exp_ne_zero _

theorem rotatingSeed_eq_positiveAction_screwMotion (hA : FrameChangeActionProperties) (y : Fin 4 → ℝ) (hy : y ∈ positiveClassTypes) (L : DeckLattice) (x : RealFourSpace) (hx : planeComplexCoord x ≠ 0) :
    rotatingSeedOfType y x = bifundamentalDoubletFirstRep.positiveAction (rotationLift thirdTurnAngle (typeIsotropy y)) (rotatingSeedOfType y (L.screwMotion x)) := by
  simp only [rotatingSeed_eq_apply_arg_complexCoord, complexCoord_screwMotion]
  rw [rotatingSeed_congr_angle hA y hy (Complex.arg (cubeRootOfUnity * planeComplexCoord x)) (Complex.arg (planeComplexCoord x) + 2 * Real.pi / 3)
    (by rw [Complex.arg_mul_coe_angle cubeRootOfUnity_ne_zero hx, arg_cubeRootOfUnity, Real.Angle.coe_add, add_comm]), positiveAction_rotationLift_rotatingSeed hA]
theorem rotatingSeed_translation (y : Fin 4 → ℝ) (L : DeckLattice) (x : RealFourSpace) : rotatingSeedOfType y (L.translation x) = rotatingSeedOfType y x := by
  simp only [rotatingSeed_eq_apply_arg_complexCoord, complexCoord_translation]

theorem contDiff_rotatingSeed (y : Fin 4 → ℝ) : ContDiff ℝ ∞ (rotatingSeed y) := by
  have h1 : ContDiff ℝ ∞ fun θ : ℝ => bifundamentalDoubletFirstRep.quaternionMul (quaternionExpJ (-(θ / 2) / 2)) :=
    bifundamentalDoubletFirstRep.quaternionMul.contDiff.comp (contDiff_quaternionExpJ.comp (by fun_prop))
  have h2 : ContDiff ℝ ∞ fun θ : ℝ => bifundamentalDoubletFirstRep.groupAction (torusFrameChange y θ) := bifundamentalDoubletFirstRep_isQuaternionicUnitary.contDiff_groupAction.comp (contDiff_torusExp _)
  exact h1.clm_apply (h2.clm_apply contDiff_const)

theorem contDiffAt_arg {z : ℂ} (h : z ∈ Complex.slitPlane) : ContDiffAt ℝ ∞ Complex.arg z := by
  have h1 : ContDiffAt ℝ ∞ Complex.log z := (Complex.contDiffAt_log h).restrict_scalars ℝ
  have h2 := (Complex.imCLM.contDiff (n := ∞)).contDiffAt.comp z h1
  exact h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w => by simp [Complex.log_im])

theorem neg_mem_slitPlane_of_not_mem {z : ℂ} (hz : z ≠ 0) (h : z ∉ Complex.slitPlane) : -z ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff] at h ⊢
  push_neg at h
  left
  have hre : z.re ≠ 0 := fun h0 => hz (Complex.ext (by simp [h0]) (by simp [h.2]))
  simp only [Complex.neg_re]
  exact neg_pos.2 (lt_of_le_of_ne h.1 hre)

theorem rotatingSeed_arg_eq_arg_neg_add_pi (hA : FrameChangeActionProperties) (y : Fin 4 → ℝ) (hy : y ∈ positiveClassTypes) {u : ℂ} (hu : u ≠ 0) :
    rotatingSeed y (Complex.arg u) = rotatingSeed y (Complex.arg (-u) + Real.pi) :=
  rotatingSeed_congr_angle hA y hy _ _ (by rw [Real.Angle.coe_add, Complex.arg_neg_coe_angle hu, add_assoc,
    Real.Angle.coe_pi_add_coe_pi, add_zero])

theorem contDiff_complexCoord : ContDiff ℝ ∞ planeComplexCoord := by
  have : planeComplexCoord = fun x : RealFourSpace => (Complex.ofRealCLM (x 0)) + (Complex.ofRealCLM (x 2)) * Complex.I := by
    funext x; apply Complex.ext <;> simp [planeComplexCoord]
  rw [this]; fun_prop

theorem isOpen_complexCoord_ne_zero : IsOpen {x : RealFourSpace | planeComplexCoord x ≠ 0} := isOpen_ne_fun contDiff_complexCoord.continuous continuous_const

theorem contDiffOn_rotatingSeed (hA : FrameChangeActionProperties) (y : Fin 4 → ℝ) (hy : y ∈ positiveClassTypes) :
    ContDiffOn ℝ ∞ (rotatingSeedOfType y) {x | planeComplexCoord x ≠ 0} := by
  intro x0 hx0
  refine ContDiffAt.contDiffWithinAt ?_
  by_cases hs : planeComplexCoord x0 ∈ Complex.slitPlane
  · exact (contDiff_rotatingSeed y).contDiffAt.comp x0 ((contDiffAt_arg hs).comp x0 contDiff_complexCoord.contDiffAt)
  · have hs' := neg_mem_slitPlane_of_not_mem hx0 hs
    have h1 : ContDiffAt ℝ ∞ (fun x => rotatingSeed y (Complex.arg (-planeComplexCoord x) + Real.pi)) x0 :=
      (contDiff_rotatingSeed y).contDiffAt.comp x0
        (((contDiffAt_arg hs').comp x0 (contDiff_complexCoord.neg.contDiffAt)).add contDiffAt_const)
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_complexCoord_ne_zero.mem_nhds hx0] with x hx
    exact rotatingSeed_arg_eq_arg_neg_add_pi hA y hy hx

end MomentMapSlice
end MonopoleEquations
