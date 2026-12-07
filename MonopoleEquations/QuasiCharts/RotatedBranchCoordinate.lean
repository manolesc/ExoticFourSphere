import MonopoleEquations.QuasiCharts.ThreeHalvesPowerBranch
open scoped ContDiff Topology Real
open Set Filter
noncomputable section
namespace MonopoleEquations
namespace BranchedCoverChartLift
open TubeModelGeometry

def evenCoordsToComplexCLM : RealFourSpace →L[ℝ] ℂ := (ContinuousLinearMap.toSpanSingleton ℝ (1 : ℂ)) ∘L piLpProj ℝ (0 : Fin 4) +
  (ContinuousLinearMap.toSpanSingleton ℝ Complex.I) ∘L piLpProj ℝ (2 : Fin 4)

theorem evenCoordsToComplexCLM_apply (x : RealFourSpace) : evenCoordsToComplexCLM x = evenCoordsToComplex x := by apply Complex.ext <;> simp [evenCoordsToComplexCLM, evenCoordsToComplex]

theorem evenCoordsToComplex_eq_coe : evenCoordsToComplex = ⇑evenCoordsToComplexCLM := funext fun x => (evenCoordsToComplexCLM_apply x).symm

theorem evenCoordsToComplex_toLp (a b c d : ℝ) : evenCoordsToComplex (WithLp.toLp 2 ![a, b, c, d] : RealFourSpace) = ⟨a, c⟩ := rfl

theorem evenCoordsToComplex_modelCoord (k : ℤ) (z₀ : ℂ) (x : RealFourSpace) : evenCoordsToComplex (modelCoord k z₀ x) = modelCoordinate (evenCoordsToComplex x) := by
  apply Complex.ext <;> simp [evenCoordsToComplex, modelCoord]

def rotatedSlitPlane (β : ℝ) : Set ℂ := {u | u * Complex.exp (-β * Complex.I) ∈ Complex.slitPlane}

def rotatedBranchCoord (β : ℝ) (u : ℂ) : ℂ :=
  Complex.exp (3 / 2 * β * Complex.I) * PlanarFieldEquations.threeHalvesPow (u * Complex.exp (-β * Complex.I))

theorem threeHalvesPowBranch_eq_rotatedBranchCoord (β : ℝ) (x : RealFourSpace) : threeHalvesPowBranch β x = rotatedBranchCoord β (evenCoordsToComplex x) := rfl

theorem evenCoordsToComplex_ne_zero_of_mem_slitSector {β : ℝ} {x : RealFourSpace} (hx : x ∈ slitSector β) : evenCoordsToComplex x ≠ 0 := by
  intro h; have := Complex.slitPlane_ne_zero hx; rw [h, zero_mul] at this; exact this rfl

theorem isOpen_rotatedSlitPlane (β : ℝ) : IsOpen (rotatedSlitPlane β) :=
  Complex.isOpen_slitPlane.preimage (continuous_id.mul continuous_const)

theorem isOpen_slitSector (β : ℝ) : IsOpen (slitSector β) := by
  show IsOpen (evenCoordsToComplex ⁻¹' rotatedSlitPlane β)
  rw [evenCoordsToComplex_eq_coe]; exact (isOpen_rotatedSlitPlane β).preimage evenCoordsToComplexCLM.continuous

theorem contDiffAt_toLp_four (f0 f1 f2 f3 : RealFourSpace → ℝ) {y : RealFourSpace} (h0 : ContDiffAt ℝ ∞ f0 y) (h1 : ContDiffAt ℝ ∞ f1 y)
    (h2 : ContDiffAt ℝ ∞ f2 y) (h3 : ContDiffAt ℝ ∞ f3 y) :
    ContDiffAt ℝ ∞ (fun z => (WithLp.toLp 2 ![f0 z, f1 z, f2 z, f3 z] : RealFourSpace)) y := by
  have h : ContDiffAt ℝ ∞ (fun z => ![f0 z, f1 z, f2 z, f3 z]) y := by
    rw [contDiffAt_pi]; intro i; fin_cases i <;> simpa
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).symm.contDiff.contDiffAt.comp y h

theorem hasFDerivAt_toLp_four (f0 f1 f2 f3 : RealFourSpace → ℝ) (D0 D1 D2 D3 : RealFourSpace →L[ℝ] ℝ) {y : RealFourSpace} (h0 : HasFDerivAt f0 D0 y)
    (h1 : HasFDerivAt f1 D1 y) (h2 : HasFDerivAt f2 D2 y) (h3 : HasFDerivAt f3 D3 y) :
    HasFDerivAt (fun z => (WithLp.toLp 2 ![f0 z, f1 z, f2 z, f3 z] : RealFourSpace)) (piLpCLM ![D0, D1, D2, D3]) y := by
  have h : HasFDerivAt (fun z i => ![f0, f1, f2, f3] i z) (ContinuousLinearMap.pi ![D0, D1, D2, D3]) y := by
    rw [hasFDerivAt_pi]; intro i; fin_cases i <;> simpa
  have e : (fun z => (WithLp.toLp 2 ![f0 z, f1 z, f2 z, f3 z] : RealFourSpace)) =
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).symm ∘ (fun z i => ![f0, f1, f2, f3] i z) := by
    funext z; ext i; fin_cases i <;> rfl
  rw [e]
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).symm.hasFDerivAt.comp y h

theorem contDiff_coord (i : Fin 4) : ContDiff ℝ ∞ (fun y : RealFourSpace => y i) := (piLpProj ℝ i : RealFourSpace →L[ℝ] ℝ).contDiff

theorem contDiffAt_arg {z : ℂ} (hz : z ∈ Complex.slitPlane) : ContDiffAt ℝ ∞ Complex.arg z := by
  have h : Complex.arg = fun w => Complex.imCLM (Complex.log w) := funext fun w => (Complex.log_im w).symm
  rw [h]
  exact Complex.imCLM.contDiff.contDiffAt.comp z ((Complex.contDiffAt_log hz).restrict_scalars ℝ)

theorem contDiffAt_argBranch {β : ℝ} {x : RealFourSpace} (hx : x ∈ slitSector β) : ContDiffAt ℝ ∞ (argBranch β) x := by
  have h1 : ContDiffAt ℝ ∞ (fun y : RealFourSpace => evenCoordsToComplex y * Complex.exp (-β * Complex.I)) x := by
    rw [evenCoordsToComplex_eq_coe]; exact (evenCoordsToComplexCLM.contDiff.mul contDiff_const).contDiffAt
  have h2 := ContDiffAt.comp (g := Complex.arg) x
    (contDiffAt_arg (z := evenCoordsToComplex x * Complex.exp (-β * Complex.I)) hx) h1
  exact contDiffAt_const.add h2

section
variable [Fact BranchedCoverMetricProperties]

theorem conformalCoordChange_rotatedBranchCoord (β : ℝ) : PlanarFieldEquations.ConformalCoordChange (rotatedSlitPlane β) PlanarFieldEquations.branchedCoverMetric PlanarFieldEquations.puncturedPlane (PlanarFieldEquations.warpedMetric 0) (rotatedBranchCoord β)
    (fun u => (β + Complex.arg (u * Complex.exp (-β * Complex.I))) / 2) := (Fact.out : BranchedCoverMetricProperties).2.2.2 β

theorem hasDerivAt_rotatedBranchCoord {β : ℝ} {u : ℂ} (hu : u ∈ rotatedSlitPlane β) : HasDerivAt (rotatedBranchCoord β) (deriv (rotatedBranchCoord β) u) u :=
  ((conformalCoordChange_rotatedBranchCoord β).differentiableOn.differentiableAt ((isOpen_rotatedSlitPlane β).mem_nhds hu)).hasDerivAt

theorem contDiffAt_rotatedBranchCoord {β : ℝ} {u : ℂ} (hu : u ∈ rotatedSlitPlane β) : ContDiffAt ℝ ∞ (rotatedBranchCoord β) u :=
  (((conformalCoordChange_rotatedBranchCoord β).differentiableOn.contDiffOn (isOpen_rotatedSlitPlane β)).contDiffAt ((isOpen_rotatedSlitPlane β).mem_nhds hu)).restrict_scalars ℝ

theorem threeHalvesPowBranch_eq_comp (β : ℝ) : threeHalvesPowBranch β = rotatedBranchCoord β ∘ evenCoordsToComplexCLM := by funext y; simp [threeHalvesPowBranch_eq_rotatedBranchCoord, evenCoordsToComplexCLM_apply]

theorem contDiffAt_threeHalvesPowBranch {β : ℝ} {x : RealFourSpace} (hx : x ∈ slitSector β) : ContDiffAt ℝ ∞ (threeHalvesPowBranch β) x := by
  rw [threeHalvesPowBranch_eq_comp]
  exact ContDiffAt.comp x (by rw [evenCoordsToComplexCLM_apply]; exact contDiffAt_rotatedBranchCoord hx) evenCoordsToComplexCLM.contDiff.contDiffAt

theorem hasFDerivAt_threeHalvesPowBranch {β : ℝ} {x : RealFourSpace} (hx : x ∈ slitSector β) : HasFDerivAt (threeHalvesPowBranch β)
    (((ContinuousLinearMap.toSpanSingleton ℂ (deriv (rotatedBranchCoord β) (evenCoordsToComplex x))).restrictScalars ℝ) ∘L evenCoordsToComplexCLM) x := by
  rw [threeHalvesPowBranch_eq_comp]
  have h := (hasDerivAt_rotatedBranchCoord (u := evenCoordsToComplexCLM x) (by rw [evenCoordsToComplexCLM_apply]; exact hx)).hasFDerivAt.restrictScalars ℝ
  have h2 := h.comp x evenCoordsToComplexCLM.hasFDerivAt
  rwa [evenCoordsToComplexCLM_apply] at h2

theorem threeHalvesPowBranch_eq_polar (β : ℝ) {y : RealFourSpace} (hy : evenCoordsToComplex y ≠ 0) : threeHalvesPowBranch β y =
    (Real.exp (3 / 2 * Real.log ‖evenCoordsToComplex y‖) : ℂ) * Complex.exp ((3 / 2 * argBranch β y : ℝ) * Complex.I) := by
  have hE : Complex.exp (-β * Complex.I) ≠ 0 := Complex.exp_ne_zero _
  have hw : evenCoordsToComplex y * Complex.exp (-β * Complex.I) ≠ 0 := mul_ne_zero hy hE
  have h1 : ‖Complex.exp (-β * Complex.I)‖ = 1 := by
    rw [show (-(β : ℂ)) * Complex.I = ((-β : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have hn : ‖evenCoordsToComplex y * Complex.exp (-β * Complex.I)‖ = ‖evenCoordsToComplex y‖ := by rw [norm_mul, h1, mul_one]
  rw [threeHalvesPowBranch, PlanarFieldEquations.threeHalvesPow, Complex.cpow_def_of_ne_zero hw, Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add, argBranch]
  congr 1
  have hl : Complex.log (evenCoordsToComplex y * Complex.exp (-β * Complex.I)) =
      (Real.log ‖evenCoordsToComplex y‖ : ℂ) + (Complex.arg (evenCoordsToComplex y * Complex.exp (-β * Complex.I)) : ℂ) * Complex.I := by
    rw [← hn]; rfl
  rw [hl]; push_cast; ring

theorem arg_threeHalvesPowBranch_div (β : ℝ) {x y : RealFourSpace} (hx : evenCoordsToComplex x ≠ 0) (hy : evenCoordsToComplex y ≠ 0)
    (h : |argBranch β y - argBranch β x| < π / 2) :
    Complex.arg (threeHalvesPowBranch β y / threeHalvesPowBranch β x) = 3 / 2 * (argBranch β y - argBranch β x) := by
  rw [threeHalvesPowBranch_eq_polar β hy, threeHalvesPowBranch_eq_polar β hx, mul_div_mul_comm, ← Complex.exp_sub, ← Complex.ofReal_div]
  rw [show ((3 / 2 * argBranch β y : ℝ) : ℂ) * Complex.I - ((3 / 2 * argBranch β x : ℝ) : ℂ) * Complex.I =
    ((3 / 2 * (argBranch β y - argBranch β x) : ℝ) : ℂ) * Complex.I by push_cast; ring]
  rw [Complex.arg_real_mul _ (div_pos (Real.exp_pos _) (Real.exp_pos _)), Complex.arg_exp_mul_I,
    toIocMod_eq_self]
  have := abs_lt.1 h
  constructor <;> nlinarith [Real.pi_pos]
end

section
variable [Fact ModelDataCompatibility]

theorem modelCoordinateInv_modelCoordinate {w : ℂ} (hw : w ≠ 0) : modelCoordinateInv (modelCoordinate w) = w := ((Fact.out : ModelDataCompatibility).2.2.2.2.2.2.1 w hw).1
theorem modelCoordinate_modelCoordinateInv {w : ℂ} (hw : w ≠ 0) : modelCoordinate (modelCoordinateInv w) = w := ((Fact.out : ModelDataCompatibility).2.2.2.2.2.2.1 w hw).2.1
theorem modelCoordinateInv_ne_zero {w : ℂ} (hw : w ≠ 0) : modelCoordinateInv w ≠ 0 := ((Fact.out : ModelDataCompatibility).2.2.2.2.2.2.1 w hw).2.2.1
theorem contDiffAt_modelCoordinateInv {w : ℂ} (hw : w ≠ 0) : ContDiffAt ℝ ∞ modelCoordinateInv w :=
  ((Fact.out : ModelDataCompatibility).2.2.2.2.2.2.1 w hw).2.2.2.1.self_of_nhds
theorem modelCoordinateInv_neg {w : ℂ} (hw : w ≠ 0) : modelCoordinateInv (-w) = -modelCoordinateInv w := ((Fact.out : ModelDataCompatibility).2.2.2.2.2.2.1 w hw).2.2.2.2.1

theorem exists_pos_modelCoordinateInv_eq_mul [Fact IsRadialChange] {w : ℂ} (hw : w ≠ 0) : ∃ r : ℝ, 0 < r ∧ modelCoordinateInv w = (r : ℂ) * w := by
  have h1 := modelCoordinate_modelCoordinateInv hw
  have hr : 0 < radialFactor (modelCoordinateInv w) := ((Fact.out : IsRadialChange).smooth_of_ne_zero (modelCoordinateInv w) (modelCoordinateInv_ne_zero hw)).2.2.1
  refine ⟨(radialFactor (modelCoordinateInv w))⁻¹, inv_pos.2 hr, ?_⟩
  have : (radialFactor (modelCoordinateInv w) : ℂ) * modelCoordinateInv w = w := by rw [← Complex.real_smul]; exact h1
  have hr' : (radialFactor (modelCoordinateInv w) : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  calc modelCoordinateInv w = ((radialFactor (modelCoordinateInv w) : ℂ))⁻¹ * ((radialFactor (modelCoordinateInv w) : ℂ) * modelCoordinateInv w) := by
        rw [← mul_assoc, inv_mul_cancel₀ hr', one_mul]
    _ = _ := by rw [this, Complex.ofReal_inv]

theorem contDiffAt_adaptedChartLift [Fact BranchedCoverMetricProperties] [Fact ArgumentFormProperties] (k : ℤ) (l ε : ℝ) {β : ℝ} {x : RealFourSpace} (hx : x ∈ slitSector β) :
    ContDiffAt ℝ ∞ (adaptedChartLift k l ε β) x := by
  have hz := contDiffAt_threeHalvesPowBranch hx
  have hne : threeHalvesPowBranch β x ≠ 0 := threeHalvesPowBranch_ne_zero (evenCoordsToComplex_ne_zero_of_mem_slitSector hx)
  have hzi : ContDiffAt ℝ ∞ (fun y => modelCoordinateInv (threeHalvesPowBranch β y)) x := (contDiffAt_modelCoordinateInv hne).comp x hz
  have hG : ContDiff ℝ ∞ cutoffArgSubStep := (Fact.out : ArgumentFormProperties).contDiff.1
  exact contDiffAt_toLp_four (fun y => (modelCoordinateInv (threeHalvesPowBranch β y)).re)
    (fun y => y 1 / l + k * argBranch β y - 2 * k / 3 * cutoffArgSubStep (modelCoordinateInv (threeHalvesPowBranch β y))) (fun y => (modelCoordinateInv (threeHalvesPowBranch β y)).im)
    (fun y => y 3 / ε) (Complex.reCLM.contDiff.contDiffAt.comp x hzi)
    ((((contDiff_coord 1).contDiffAt.div_const l).add (contDiffAt_const.mul (contDiffAt_argBranch hx))).sub
      (contDiffAt_const.mul (hG.contDiffAt.comp x hzi)))
    (Complex.imCLM.contDiff.contDiffAt.comp x hzi) ((contDiff_coord 3).contDiffAt.div_const ε)
end

end BranchedCoverChartLift
end MonopoleEquations
