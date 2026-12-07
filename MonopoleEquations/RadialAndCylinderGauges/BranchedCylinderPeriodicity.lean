import MonopoleEquations.RadialAndCylinderGauges.BranchedCylinderFrame
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter Metric Complex
noncomputable section
namespace MonopoleEquations
namespace BranchedCylinderDescent
open PlanarFieldEquations

theorem expTwoThirds_add_piMulI (w : ℂ) : expTwoThirds (w + piMulI) = cubeRootOfUnity * expTwoThirds w := by
  rw [expTwoThirds, expTwoThirds, cubeRootOfUnity, ← Complex.exp_add]; congr 1; simp only [piMulI]; push_cast; ring

theorem im_add_piMulI (w : ℂ) : (w + piMulI).im = w.im + Real.pi := by simp [piMulI]

theorem mk_one_one_mul_mk_one_one (a b : GaugeAmbientAlgebra 2 2) : ((1, 1, a) : SpinGaugeMonoid 2 2) * (1, 1, b) = (1, 1, a * b) := by
  simp [Prod.mk_mul_mk]

def cylinderFrameField (f : ℂ → FieldSpace) (w : ℂ) : FieldSpace := fieldSymmetryAction (rotationLift (-(2 / 3) * w.im) 1) (f w)

theorem branchedOfCylinderFrame_eq_cylinderFrameField (f : ℂ → FieldSpace) : branchedOfCylinderFrame f = fun u => cylinderFrameField f (3 / 2 * Complex.log u) := by
  funext u
  rw [branchedOfCylinderFrame, cylinderFrameField, show (3 / 2 * Complex.log u).im = 3 / 2 * Complex.arg u by
    simp [Complex.mul_im, Complex.log_im]]
  congr 3; ring

section
variable (hA : FrameChangeActionProperties)
include hA

theorem mk_one_one_mem_unitary {a : GaugeAmbientAlgebra 2 2} (ha : a ∈ unitary (GaugeAmbientAlgebra 2 2)) : ((1, 1, a) : SpinGaugeMonoid 2 2) ∈ unitary (SpinGaugeMonoid 2 2) := by
  rw [← rotationLift_zero]; exact rotationLift_mem_unitary hA 0 ha

theorem fieldSymmetryAction_toCylinderFrameOfBranched_add_piMulI {h : GaugeAmbientAlgebra 2 2} (hh : h ∈ unitary (GaugeAmbientAlgebra 2 2)) (c : ℂ → FieldSpace) (w : ℂ) :
    fieldSymmetryAction (1, 1, h) (toCylinderFrameOfBranched c (w + piMulI)) =
      fieldSymmetryAction (rotationLift (2 / 3 * w.im) 1) (fieldSymmetryAction (rotationLift (2 * Real.pi / 3) h) (c (cubeRootOfUnity * expTwoThirds w))) := by
  rw [toCylinderFrameOfBranched_apply, expTwoThirds_add_piMulI, im_add_piMulI, ← rotationLift_zero, fieldSymmetryAction_rotationLift_comp hA hh one_mem_unitary_gaugeAmbientAlgebra, fieldSymmetryAction_rotationLift_comp hA one_mem_unitary_gaugeAmbientAlgebra hh, mul_one, one_mul]
  congr 2; ring

theorem isGaugePeriodic_of_isThreefoldEquivariant {h : GaugeAmbientAlgebra 2 2} (hh : h ∈ unitary (GaugeAmbientAlgebra 2 2)) (c : ℂ → FieldSpace) (hE : IsThreefoldEquivariant h c) :
    IsGaugePeriodic h (toCylinderFrameOfBranched c) := fun w => by rw [fieldSymmetryAction_toCylinderFrameOfBranched_add_piMulI hA hh, ← hE]; rfl

theorem isThreefoldEquivariant_of_isGaugePeriodic {h : GaugeAmbientAlgebra 2 2} (hh : h ∈ unitary (GaugeAmbientAlgebra 2 2)) (c : ℂ → FieldSpace) (hc : Continuous c)
    (hP : IsGaugePeriodic h (toCylinderFrameOfBranched c)) : IsThreefoldEquivariant h c := by
  have hon : ∀ u ∈ ({0}ᶜ : Set ℂ), c u = fieldSymmetryAction (rotationLift (2 * Real.pi / 3) h) (c (cubeRootOfUnity * u)) := by
    intro u hu
    have hu' : u ≠ 0 := hu
    set w := 3 / 2 * Complex.log u with hw
    have e1 : expTwoThirds w = u := by
      rw [hw, expTwoThirds, show (2 / 3 : ℂ) * (3 / 2 * Complex.log u) = Complex.log u by ring, Complex.exp_log hu']
    have key := hP w
    rw [fieldSymmetryAction_toCylinderFrameOfBranched_add_piMulI hA hh, toCylinderFrameOfBranched_apply, e1] at key
    have := congrArg (fieldSymmetryAction (rotationLift (-(2 / 3 * w.im)) 1)) key
    rwa [fieldSymmetryAction_rotationLift_cancel_of_add_eq_zero hA _ _ (by ring), fieldSymmetryAction_rotationLift_cancel_of_add_eq_zero hA _ _ (by ring)] at this
  have hcont : Continuous fun u => fieldSymmetryAction (rotationLift (2 * Real.pi / 3) h) (c (cubeRootOfUnity * u)) :=
    (fieldSymmetryAction (rotationLift (2 * Real.pi / 3) h)).continuous.comp (hc.comp (continuous_const.mul continuous_id))
  have := Continuous.ext_on (dense_compl_singleton (0 : ℂ)) hc hcont hon
  exact fun u => congrFun this u

theorem contDiff_toCylinderFrameOfBranched (hCyl : CylinderChartProperties) (hM : BranchedCoverMetricProperties) (hConf : ConformalCoordChangeCovariance) (c : ℂ → FieldSpace) (hc : ContDiffOn ℝ ∞ c puncturedPlane) :
    ContDiff ℝ ∞ (toCylinderFrameOfBranched c) :=
  contDiffOn_univ.1 (hConf _ _ _ _ _ _ (conformalCoordChange_expTwoThirds_puncturedPlane hCyl hM) 1 one_mem_unitary_gaugeAmbientAlgebra c hc).1

theorem toCylinderFrameOfBranched_gaugeAction (hCyl : CylinderChartProperties) (hM : BranchedCoverMetricProperties) (hConf : ConformalCoordChangeCovariance) (g : ℂ → GaugeAmbientAlgebra 2 2) (c : ℂ → FieldSpace)
    (hg : IsSmoothUnitaryGauge puncturedPlane g) (hc : ContDiffOn ℝ ∞ c puncturedPlane) :
    toCylinderFrameOfBranched (planarGaugeAction branchedCoverMetric g c) = planarGaugeAction (cylinderMetric 0) (fun w => g (expTwoThirds w)) (toCylinderFrameOfBranched c) := by
  funext w
  obtain ⟨-, h⟩ := hConf _ _ _ _ _ _ (conformalCoordChange_expTwoThirds_puncturedPlane hCyl hM) 1 one_mem_unitary_gaugeAmbientAlgebra c hc
  obtain ⟨-, -, -, hg', -⟩ := h w (Set.mem_univ _)
  have := hg' g hg
  simp only [one_mul, star_one, mul_one] at this
  exact this.symm

theorem contDiff_cylinderFrameField (f : ℂ → FieldSpace) (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (cylinderFrameField f) := by
  have hg : ContDiff ℝ ∞ (fun w : ℂ => -(2 / 3 : ℝ) * w.im) := contDiff_const.mul Complex.imCLM.contDiff
  exact ((contDiff_fieldSymmetryAction hA).comp (contDiff_rotationLift_one.comp hg)).clm_apply hf

theorem apply_add_three_piMulI_of_isGaugePeriodic (hG : ActionKernelProperties) {h : GaugeAmbientAlgebra 2 2} (hh : h ∈ unitary (GaugeAmbientAlgebra 2 2)) (h3 : h ^ 3 * centralInvolution ∈ actionKernel)
    (f : ℂ → FieldSpace) (hP : IsGaugePeriodic h f) (w : ℂ) : f (w + 3 * piMulI) = fieldSymmetryAction (rotationLift (2 * Real.pi) 1) (f w) := by
  have hε : centralInvolution ∈ unitary (GaugeAmbientAlgebra 2 2) := hG.2.2.2.1
  have hεε : centralInvolution * centralInvolution = 1 := hG.2.2.2.2.2.1
  have hγ : ∀ v, fieldSymmetryAction (1, 1, h ^ 3 * centralInvolution) v = v := (hG.2.2.1 _ h3).2.2.2.2.1
  have g8 : ∀ v, fieldSymmetryAction (-1, -1, 1) v = fieldSymmetryAction (1, 1, centralInvolution) v := hG.2.2.2.2.2.2.2.2.1
  have g10 : rotationLift (2 * Real.pi) 1 = (-1, -1, 1) := hG.2.2.2.2.2.2.2.2.2.2.1
  have hu := mk_one_one_mem_unitary hA hh
  have e3 : f w = fieldSymmetryAction (1, 1, centralInvolution) (f (w + 3 * piMulI)) := by
    have := hP w
    rw [hP (w + piMulI), hP (w + piMulI + piMulI), show w + piMulI + piMulI + piMulI = w + 3 * piMulI by ring,
      ← fieldSymmetryAction_mul hA hu hu, ← fieldSymmetryAction_mul hA (mul_mem hu hu) hu, mk_one_one_mul_mk_one_one, mk_one_one_mul_mk_one_one] at this
    rw [this, show h * h * h = h ^ 3 * centralInvolution * centralInvolution by rw [mul_assoc (h ^ 3), hεε, mul_one, pow_three, mul_assoc],
      ← mk_one_one_mul_mk_one_one, fieldSymmetryAction_mul hA (mk_one_one_mem_unitary hA h3.1) (mk_one_one_mem_unitary hA hε), hγ]
  rw [g10, g8, e3, ← fieldSymmetryAction_mul hA (mk_one_one_mem_unitary hA hε) (mk_one_one_mem_unitary hA hε), mk_one_one_mul_mk_one_one, hεε]
  exact (fieldSymmetryAction_one hA _).symm

theorem periodic_cylinderFrameField (hG : ActionKernelProperties) {h : GaugeAmbientAlgebra 2 2} (hh : h ∈ unitary (GaugeAmbientAlgebra 2 2)) (h3 : h ^ 3 * centralInvolution ∈ actionKernel)
    (f : ℂ → FieldSpace) (hP : IsGaugePeriodic h f) : Function.Periodic (cylinderFrameField f) (3 * piMulI) := by
  intro w
  rw [cylinderFrameField, cylinderFrameField, apply_add_three_piMulI_of_isGaugePeriodic hA hG hh h3 f hP, fieldSymmetryAction_rotationLift_comp hA one_mem_unitary_gaugeAmbientAlgebra one_mem_unitary_gaugeAmbientAlgebra, one_mul,
    show (w + 3 * piMulI).im = w.im + 3 * Real.pi by simp [piMulI]]
  congr 2; ring

theorem contDiffOn_branchedOfCylinderFrame_and_rightInverse (hG : ActionKernelProperties) (f : ℂ → FieldSpace) (h : GaugeAmbientAlgebra 2 2) (hf : ContDiff ℝ ∞ f) (hh : h ∈ unitary (GaugeAmbientAlgebra 2 2))
    (h3 : h ^ 3 * centralInvolution ∈ actionKernel) (hP : IsGaugePeriodic h f) : ContDiffOn ℝ ∞ (branchedOfCylinderFrame f) puncturedPlane ∧ toCylinderFrameOfBranched (branchedOfCylinderFrame f) = f := by
  have hper := periodic_cylinderFrameField hA hG hh h3 f hP
  constructor
  · rw [branchedOfCylinderFrame_eq_cylinderFrameField]
    refine contDiffOn_comp_log_of_periodic (K := fun w => cylinderFrameField f (3 / 2 * w)) ((contDiff_cylinderFrameField hA f hf).comp (contDiff_const.mul contDiff_id)) ?_
    intro w
    show cylinderFrameField f (3 / 2 * (w + 2 * Real.pi * I)) = cylinderFrameField f (3 / 2 * w)
    rw [show (3 / 2 : ℂ) * (w + 2 * Real.pi * I) = 3 / 2 * w + 3 * piMulI by simp only [piMulI]; ring]
    exact hper _
  · funext w
    rw [toCylinderFrameOfBranched_apply, branchedOfCylinderFrame_eq_cylinderFrameField]
    show fieldSymmetryAction (rotationLift (2 / 3 * w.im) 1) (cylinderFrameField f (3 / 2 * Complex.log (expTwoThirds w))) = f w
    rw [apply_threeHalves_mul_log_expTwoThirds_of_periodic hper w, cylinderFrameField, fieldSymmetryAction_rotationLift_cancel_of_add_eq_zero hA _ _ (by ring)]
end

theorem isSmoothUnitaryGauge_comp_log_of_periodic (G : ℂ → GaugeAmbientAlgebra 2 2) (hG : IsSmoothUnitaryGauge Set.univ G) (hp : ∀ w, G (w + 3 * piMulI) = G w) :
    IsSmoothUnitaryGauge puncturedPlane (fun u => G (3 / 2 * Complex.log u)) ∧ ∀ w, G (3 / 2 * Complex.log (expTwoThirds w)) = G w := by
  refine ⟨⟨?_, fun u _ => hG.mem_unitary _ (Set.mem_univ _)⟩, apply_threeHalves_mul_log_expTwoThirds_of_periodic hp⟩
  refine contDiffOn_comp_log_of_periodic (K := fun w => G (3 / 2 * w)) ((contDiffOn_univ.1 hG.contDiffOn).comp (contDiff_const.mul contDiff_id)) ?_
  intro w
  show G (3 / 2 * (w + 2 * Real.pi * I)) = G (3 / 2 * w)
  rw [show (3 / 2 : ℂ) * (w + 2 * Real.pi * I) = 3 / 2 * w + 3 * piMulI by simp only [piMulI]; ring]
  exact hp _

end BranchedCylinderDescent
end MonopoleEquations
