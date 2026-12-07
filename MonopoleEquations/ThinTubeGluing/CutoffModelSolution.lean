import MonopoleEquations.ThinTubeGluing.CutoffErrorDerivativeBounds
import MonopoleEquations.ThinTubeGluing.CoshWeightedStripIntegral
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter Set Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations DeckPeriodicTubeSolutions BranchedCoverPerturbedEquations
namespace CutoffModelSolution

theorem positiveAction_one_one_eq_groupAction (g : GaugeAmbientAlgebra 2 2) (v : PlanarFieldEquations.MatterSpace) : bifundamentalDoubletFirstRep.positiveAction ((1:ℍ), (1:ℍ), g) v = bifundamentalDoubletFirstRep.groupAction g v := by
  show QuaternionInnerProductSpace.leftMul 1 (bifundamentalDoubletFirstRep.groupAction g v) = bifundamentalDoubletFirstRep.groupAction g v
  refine PiLp.ext fun i => ?_
  exact one_mul _

theorem norm_threeHalvesPow [Fact BranchedCoverMetricProperties] (u : ℂ) : ‖threeHalvesPow u‖ = ‖u‖ ^ (3 / 2 : ℝ) := ((Fact.out : BranchedCoverMetricProperties).2.1 u).1

theorem continuous_norm_threeHalvesPow [Fact BranchedCoverMetricProperties] : Continuous fun u => ‖threeHalvesPow u‖ := by
  have : (fun u => ‖threeHalvesPow u‖) = fun u : ℂ => ‖u‖ ^ (3 / 2 : ℝ) := funext norm_threeHalvesPow
  rw [this]; exact continuous_norm.rpow_const (fun _ => Or.inr (by norm_num))

theorem ne_zero_of_norm_threeHalvesPow_pos [Fact BranchedCoverMetricProperties] {u : ℂ} (h : 0 < ‖threeHalvesPow u‖) : u ≠ 0 := by
  rintro rfl; rw [norm_threeHalvesPow, norm_zero, Real.zero_rpow (by norm_num)] at h; exact lt_irrefl _ h

theorem norm_threeHalvesPow_cubeRootOfUnity_mul [Fact BranchedCoverMetricProperties] (u : ℂ) : ‖threeHalvesPow (cubeRootOfUnity * u)‖ = ‖threeHalvesPow u‖ := by
  have h : ‖cubeRootOfUnity‖ = 1 := by
    rw [cubeRootOfUnity]; exact Complex.norm_exp_ofReal_mul_I _
  rw [norm_threeHalvesPow, norm_threeHalvesPow, norm_mul, h, one_mul]

def cutoffModelSolution (ρ : ℝ) (y : Fin 4 → ℝ) (zU : ℂ → FieldSpace) (u : ℂ) : FieldSpace :=
  toBranchedFrame y hyperbolicProductSeed u + radialCutoff ρ (threeHalvesPow u) • (zU u - toBranchedFrame y hyperbolicProductSeed u)

variable {ρ : ℝ} {y : Fin 4 → ℝ} {zU c' : ℂ → FieldSpace}

theorem cutoffModelSolution_eq_self_of_norm_le (hρ : 0 ≤ ρ) {u : ℂ} (h : ‖threeHalvesPow u‖ ≤ ρ + 1 / 4) : cutoffModelSolution ρ y zU u = zU u := by
  simp [cutoffModelSolution, radialCutoff_eq_one hρ h]

theorem cutoffModelSolution_eq_seed_of_le_norm (hρ : 0 ≤ ρ) {u : ℂ} (h : ρ + 3 / 4 ≤ ‖threeHalvesPow u‖) : cutoffModelSolution ρ y zU u = toBranchedFrame y hyperbolicProductSeed u := by
  simp [cutoffModelSolution, radialCutoff_eq_zero hρ h]

theorem cutoffModelSolution_eventuallyEq_self_of_norm_lt [Fact BranchedCoverMetricProperties] (hρ : 0 ≤ ρ) {u : ℂ} (h : ‖threeHalvesPow u‖ < ρ + 1 / 4) : cutoffModelSolution ρ y zU =ᶠ[𝓝 u] zU := by
  filter_upwards [(isOpen_lt continuous_norm_threeHalvesPow continuous_const).mem_nhds h] with v hv
  exact cutoffModelSolution_eq_self_of_norm_le hρ (le_of_lt hv)

theorem cutoffModelSolution_eq_toBranchedFrame_cutoffConfiguration (hX : IsBranchedExtension y c' zU) {u : ℂ} (hu : u ≠ 0) : cutoffModelSolution ρ y zU u = toBranchedFrame y (cutoffConfiguration ρ c') u := by
  rw [cutoffModelSolution, hX.2 u hu]
  simp only [toBranchedFrame, toBranchedFrameVariation, cutoffConfiguration, map_add, map_smul, map_sub]
  abel

theorem cutoffModelSolution_eventuallyEq_toBranchedFrame (hX : IsBranchedExtension y c' zU) {u : ℂ} (hu : u ≠ 0) : cutoffModelSolution ρ y zU =ᶠ[𝓝 u] toBranchedFrame y (cutoffConfiguration ρ c') := by
  filter_upwards [isOpen_puncturedPlane.mem_nhds (mem_puncturedPlane_of_ne_zero hu)] with v hv
  exact cutoffModelSolution_eq_toBranchedFrame_cutoffConfiguration hX hv

theorem contDiffAt_radialCutoff_threeHalvesPow [Fact BranchedCoverMetricProperties] (ρ : ℝ) {u : ℂ} (hu : u ≠ 0) : ContDiffAt ℝ ∞ (fun v => radialCutoff ρ (threeHalvesPow v)) u := by
  have e : (fun v => radialCutoff ρ (threeHalvesPow v)) = fun v : ℂ =>
      1 - Real.smoothTransition ((‖v‖ * ‖v‖ ^ 2 - (ρ + 1 / 4) ^ 2) / (ρ + 1 / 2)) := by
    funext v
    simp only [radialCutoff]
    congr 3
    rw [norm_threeHalvesPow, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
    rw [show (3 / 2 : ℝ) * ((2 : ℕ) : ℝ) = 1 + 2 by norm_num, Real.rpow_add' (norm_nonneg _) (by norm_num),
      Real.rpow_one, show ((2 : ℝ)) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [e]
  have hn : ContDiffAt ℝ ∞ (fun v : ℂ => ‖v‖) u := contDiffAt_norm ℝ hu
  exact contDiffAt_const.sub (contDiff_smoothTransition.contDiffAt.comp u
    (((hn.mul (hn.pow 2)).sub contDiffAt_const).div_const _))

theorem contDiff_cutoffModelSolution [Fact BranchedCoverMetricProperties] [Fact RotatingSeedProperties] (hy : y ∈ positiveClassTypes) (hzU : ContDiff ℝ ∞ zU) (hρ : 0 ≤ ρ) :
    ContDiff ℝ ∞ (cutoffModelSolution ρ y zU) := by
  rw [contDiff_iff_contDiffAt]
  intro u
  by_cases h : ‖threeHalvesPow u‖ < ρ + 1 / 4
  · exact hzU.contDiffAt.congr_of_eventuallyEq (cutoffModelSolution_eventuallyEq_self_of_norm_lt hρ h)
  · have hu : u ≠ 0 := ne_zero_of_norm_threeHalvesPow_pos (by linarith)
    have hS : ContDiffAt ℝ ∞ (toBranchedFrame y hyperbolicProductSeed) u :=
      ((Fact.out : RotatingSeedProperties) y hy).1.contDiffAt ((isOpen_ne).mem_nhds hu)
    exact hS.add ((contDiffAt_radialCutoff_threeHalvesPow ρ hu).smul (hzU.contDiffAt.sub hS))

theorem isThreefoldEquivariant_cutoffModelSolution [Fact BranchedCoverMetricProperties] [Fact RotatingSeedProperties] (hy : y ∈ positiveClassTypes) (hzU : IsThreefoldEquivariant (typeIsotropy y) zU) (hρ : 0 ≤ ρ) :
    IsThreefoldEquivariant (typeIsotropy y) (cutoffModelSolution ρ y zU) := by
  intro u
  by_cases hu : u = 0
  · subst hu
    have hz : threeHalvesPow 0 = 0 := by simp [threeHalvesPow]
    have hZ0 : cutoffModelSolution ρ y zU 0 = zU 0 := by
      rw [cutoffModelSolution, hz, radialCutoff_eq_one hρ (by simp; linarith), one_smul, add_sub_cancel]
    rw [mul_zero, hZ0]
    have := hzU 0; rwa [mul_zero] at this
  · have hS := ((Fact.out : RotatingSeedProperties) y hy).2.1 u hu
    rw [cutoffModelSolution, cutoffModelSolution, hS, hzU u]
    have hb : radialCutoff ρ (threeHalvesPow (cubeRootOfUnity * u)) = radialCutoff ρ (threeHalvesPow u) := by simp only [radialCutoff, norm_threeHalvesPow_cubeRootOfUnity_mul]
    rw [hb]
    simp only [map_add, map_smul, map_sub, thirdTurnAngle]

theorem hyperbolicProductSeed_snd (z : ℂ) : (hyperbolicProductSeed z).snd = firstRepBasePointAtOne := rfl

theorem isUnitaryGauge_pullback_cutoffModelSolution (hρ : 0 ≤ ρ) {δ : ℝ} {x : RealFourSpace}
    (h : IsUnitaryGaugeOfType y δ x (pullback zU x).snd ∧ ‖pullback zU x - toBranchedFrame y hyperbolicProductSeed (planeComplexCoord x)‖ < δ) :
    IsUnitaryGaugeOfType y δ x (pullback (cutoffModelSolution ρ y zU) x).snd ∧ ‖pullback (cutoffModelSolution ρ y zU) x - toBranchedFrame y hyperbolicProductSeed (planeComplexCoord x)‖ < δ := by
  obtain ⟨⟨φ, hφs, hφn, hφe⟩, hd⟩ := h
  set u := planeComplexCoord x
  set b := radialCutoff ρ (threeHalvesPow u) with hb
  have hb0 : 0 ≤ b := radialCutoff_nonneg _ _
  have hb1 : b ≤ 1 := radialCutoff_le_one _ _
  have hZ : pullback (cutoffModelSolution ρ y zU) x = toBranchedFrame y hyperbolicProductSeed u + b • (zU u - toBranchedFrame y hyperbolicProductSeed u) := rfl
  refine ⟨⟨b • φ, fun ξ => by rw [inner_smul_right, hφs ξ, mul_zero], ?_, ?_⟩, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hb0]
    nlinarith [norm_nonneg φ]
  · rw [hZ]
    have h1 : (zU u).snd = bifundamentalDoubletFirstRep.positiveAction (branchedFrameChange y u) (firstRepBasePointAtOne + φ) := hφe
    have h2 : (toBranchedFrame y hyperbolicProductSeed u).snd = bifundamentalDoubletFirstRep.positiveAction (branchedFrameChange y u) firstRepBasePointAtOne := by rw [toBranchedFrame_snd, hyperbolicProductSeed_snd]
    have e : (toBranchedFrame y hyperbolicProductSeed u + b • (zU u - toBranchedFrame y hyperbolicProductSeed u)).snd =
        (toBranchedFrame y hyperbolicProductSeed u).snd + b • ((zU u).snd - (toBranchedFrame y hyperbolicProductSeed u).snd) := rfl
    rw [e, h1, h2, map_add, map_add, map_smul]
    simp only [map_sub, u]
    abel
  · rw [hZ, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hb0]
    have : pullback zU x = zU u := rfl
    rw [this] at hd
    nlinarith [norm_nonneg (zU u - toBranchedFrame y hyperbolicProductSeed u)]

theorem threeHalvesPow_cpow_two_thirds_and_ne_zero {ζ : ℂ} (hζ : ζ ≠ 0) : threeHalvesPow (ζ ^ (2 / 3 : ℂ)) = ζ ∧ ζ ^ (2 / 3 : ℂ) ≠ 0 := by
  have hne : ζ ^ (2 / 3 : ℂ) ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero hζ]; exact Complex.exp_ne_zero _
  refine ⟨?_, hne⟩
  have him : (Complex.log ζ * (2 / 3)).im = Complex.arg ζ * (2 / 3) := by
    rw [show (2 / 3 : ℂ) = ((2 / 3 : ℝ) : ℂ) by push_cast; ring, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.log_im]; ring
  have h1 : -Real.pi < (Complex.log ζ * (2 / 3)).im := by
    rw [him]; nlinarith [Complex.neg_pi_lt_arg ζ, Real.pi_pos]
  have h2 : (Complex.log ζ * (2 / 3)).im ≤ Real.pi := by
    rw [him]; nlinarith [Complex.arg_le_pi ζ, Real.pi_pos]
  rw [threeHalvesPow, Complex.cpow_def_of_ne_zero hne, Complex.cpow_def_of_ne_zero hζ, Complex.log_exp h1 h2,
    show Complex.log ζ * (2 / 3) * (3 / 2) = Complex.log ζ by ring, Complex.exp_log hζ]

theorem contDiffOn_cutoffConfiguration [Fact SeedReferenceProperties] (ρ : ℝ) (hc' : ContDiffOn ℝ ∞ c' puncturedPlane) : ContDiffOn ℝ ∞ (cutoffConfiguration ρ c') puncturedPlane := by
  have hS : ContDiff ℝ ∞ hyperbolicProductSeed := (Fact.out : SeedReferenceProperties).1
  exact hS.contDiffOn.add ((contDiff_radialCutoff ρ).contDiffOn.smul (hc'.sub hS.contDiffOn))

theorem cutoffConfiguration_eq_fieldSymmetryAction_neg [Fact SeedReferenceProperties] (ρ : ℝ) (hc' : ∀ z ∈ puncturedPlane, c' z = fieldSymmetryAction negationLift (c' (-z))) :
    ∀ z ∈ puncturedPlane, cutoffConfiguration ρ c' z = fieldSymmetryAction negationLift (cutoffConfiguration ρ c' (-z)) := by
  intro z hz
  have hs := ((Fact.out : SeedReferenceProperties).2.2.2.1 z).1
  rw [cutoffConfiguration, cutoffConfiguration, hs, hc' z hz, radialCutoff_neg]
  simp only [map_add, map_smul, map_sub]

theorem fieldEquations_eq_equationSymmetryAction_neg [Fact ConformalCoordChangeCovariance] [Fact InterpolatedMetricFamilyProperties] [Fact FrameChangeActionProperties] [Fact SeedReferenceProperties] {c : ℂ → FieldSpace} (hc : ContDiffOn ℝ ∞ c puncturedPlane)
    (heq : ∀ z ∈ puncturedPlane, c z = fieldSymmetryAction negationLift (c (-z))) {z : ℂ} (hz : z ∈ puncturedPlane) :
    fieldEquations firstRepCouplings (warpedMetric 0) c z = equationSymmetryAction negationLift (fieldEquations firstRepCouplings (warpedMetric 0) c (-z)) := by
  have hChg := ((Fact.out : InterpolatedMetricFamilyProperties).2.2.2.2.2.1 0 ⟨le_rfl, zero_le_one⟩).2.2.2.1
  have hA := (Fact.out : FrameChangeActionProperties)
  have hzK : negationLift = rotationLift (-Real.pi) imaginaryUnitGauge := hA.2.2.2.2.2.2.1
  have hnG : imaginaryUnitGauge ∈ unitary (GaugeAmbientAlgebra 2 2) := hA.2.2.2.2.2.2.2.2.1
  obtain ⟨-, hC⟩ := (Fact.out : ConformalCoordChangeCovariance) puncturedPlane (warpedMetric 0) puncturedPlane (warpedMetric 0) (fun z => -z) (fun _ => -Real.pi) hChg imaginaryUnitGauge hnG c hc
  have h := ((hC z hz).2.2.1 1 3).1
  have hl : fieldPullback (fun z => -z) (fun z => rotationLift ((fun _ => -Real.pi) z) imaginaryUnitGauge) c =ᶠ[𝓝 z] c := by
    filter_upwards [isOpen_puncturedPlane.mem_nhds hz] with x hx
    simp only [fieldPullback]; rw [← hzK, ← heq x hx]
  change fieldEquations (doubletCouplings 1 3) (warpedMetric 0) c z = equationSymmetryAction negationLift (fieldEquations (doubletCouplings 1 3) (warpedMetric 0) c (-z))
  rw [← fieldEquations_congr_of_eventuallyEq hl, h, ← hzK]

end CutoffModelSolution
end MonopoleEquations
