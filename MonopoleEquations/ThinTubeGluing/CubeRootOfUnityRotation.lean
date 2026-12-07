import MonopoleEquations.ThinTubeGluing.ComplexCoordinatesThreeHalvesRadius
open scoped ContDiff Topology
open Set MeasureTheory
noncomputable section
namespace MonopoleEquations
namespace ModelTubeGeometry
open PlanarFieldEquations DeckPeriodicTubeSolutions

theorem cubeRootOfUnity_pow_three : cubeRootOfUnity ^ 3 = 1 := by
  rw [cubeRootOfUnity, ← Complex.exp_nat_mul]
  have : ((3 : ℕ) : ℂ) * (((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I) = 2 * Real.pi * Complex.I := by
    push_cast; ring
  rw [this, Complex.exp_two_pi_mul_I]

theorem norm_cubeRootOfUnity : ‖cubeRootOfUnity‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem cubeRootOfUnity_ne_zero : cubeRootOfUnity ≠ 0 := Complex.exp_ne_zero _

theorem branchedCoverMetric_volumeDensity_cubeRootOfUnity_mul (hC : ConformalCoordChange univ branchedCoverMetric univ branchedCoverMetric (fun u => cubeRootOfUnity * u) (fun _ => 2 * Real.pi / 3)) (u : ℂ) :
    branchedCoverMetric.volumeDensity (cubeRootOfUnity * u) = branchedCoverMetric.volumeDensity u := by
  have hd := hC.deriv_eq u (mem_univ u)
  have h1 : deriv (fun u : ℂ => cubeRootOfUnity * u) u = cubeRootOfUnity := by simp
  rw [h1] at hd
  have h2 : ((Real.exp (branchedCoverMetric.logConformalFactor u - branchedCoverMetric.logConformalFactor (cubeRootOfUnity * u)) : ℝ) : ℂ) = 1 := by
    have : (1 : ℂ) * cubeRootOfUnity = ((Real.exp (branchedCoverMetric.logConformalFactor u - branchedCoverMetric.logConformalFactor (cubeRootOfUnity * u)) : ℝ) : ℂ) * cubeRootOfUnity := by
      rw [one_mul]; exact hd
    exact (mul_right_cancel₀ cubeRootOfUnity_ne_zero this).symm
  have h3 : branchedCoverMetric.logConformalFactor u - branchedCoverMetric.logConformalFactor (cubeRootOfUnity * u) = 0 := Real.exp_eq_one_iff _ |>.1 (by exact_mod_cast h2)
  have hP := hC.firstFiberWarp_eq u (mem_univ u)
  have hQ := hC.secondFiberWarp_eq u (mem_univ u)
  simp only [WarpedMetric.volumeDensity, WarpedMetric.fiberWarpProduct] at hP hQ ⊢
  rw [← hP, ← hQ, show branchedCoverMetric.logConformalFactor (cubeRootOfUnity * u) = branchedCoverMetric.logConformalFactor u by linarith]

theorem branchedCoverMetric_volumeDensity_cubeRootOfUnity_zpow_mul (hC : ConformalCoordChange univ branchedCoverMetric univ branchedCoverMetric (fun u => cubeRootOfUnity * u) (fun _ => 2 * Real.pi / 3)) (a : ℤ) (u : ℂ) :
    branchedCoverMetric.volumeDensity (cubeRootOfUnity ^ a * u) = branchedCoverMetric.volumeDensity u := by
  induction a using Int.induction_on with
  | zero => simp
  | succ n ih => rw [zpow_add_one₀ cubeRootOfUnity_ne_zero, mul_comm (cubeRootOfUnity ^ (n : ℤ)), mul_assoc, branchedCoverMetric_volumeDensity_cubeRootOfUnity_mul hC, ih]
  | pred n ih =>
    rw [← ih, ← branchedCoverMetric_volumeDensity_cubeRootOfUnity_mul hC, ← mul_assoc, ← zpow_one_add₀ cubeRootOfUnity_ne_zero]
    congr 3; ring

def complexPlaneRotation (w : ℂ) : RealFourSpace →ₗ[ℝ] RealFourSpace where
  toFun x := ofCoords (w * planeComplexCoord x) (x 1) (x 3)
  map_add' x y := by
    ext i; fin_cases i <;> simp [ofCoords, planeComplexCoord, Complex.mul_re, Complex.mul_im] <;> ring
  map_smul' c x := by
    ext i; fin_cases i <;> simp [ofCoords, planeComplexCoord, Complex.mul_re, Complex.mul_im] <;> ring

theorem norm_complexPlaneRotation (w : ℂ) (hw : ‖w‖ = 1) (x : RealFourSpace) : ‖complexPlaneRotation w x‖ = ‖x‖ := by
  have h : ‖complexPlaneRotation w x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [norm_sq_eq_complexCoord_add_sq, norm_sq_eq_complexCoord_add_sq x]
    simp only [complexPlaneRotation, LinearMap.coe_mk, AddHom.coe_mk, complexCoord_ofCoords, ofCoords_apply_one, ofCoords_apply_three, norm_mul, hw, one_mul]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h

def complexPlaneRotationIsometry (w : ℂ) (hw : ‖w‖ = 1) : RealFourSpace ≃ₗᵢ[ℝ] RealFourSpace :=
  LinearIsometry.toLinearIsometryEquiv ⟨complexPlaneRotation w, norm_complexPlaneRotation w hw⟩ rfl

theorem complexPlaneRotationIsometry_apply (w : ℂ) (hw : ‖w‖ = 1) (x : RealFourSpace) : complexPlaneRotationIsometry w hw x = ofCoords (w * planeComplexCoord x) (x 1) (x 3) := rfl

theorem norm_cubeRootOfUnity_zpow (a : ℤ) : ‖cubeRootOfUnity ^ a‖ = 1 := by rw [norm_zpow, norm_cubeRootOfUnity, one_zpow]

theorem deckTransform_eq (L : DeckLattice) (a b : ℤ) : L.deckTransform a b = fun x => complexPlaneRotationIsometry (cubeRootOfUnity ^ a) (norm_cubeRootOfUnity_zpow a) x + ofCoords 0 (a * L.screwShift) (b * L.translationPeriod) := by
  funext x
  ext i; fin_cases i <;> simp [DeckLattice.deckTransform, complexPlaneRotationIsometry_apply, ofCoords]

theorem add_intCast_mem_Ico_iff_eq_neg_floor (r : ℝ) (a : ℤ) : r + a ∈ Ico (0 : ℝ) 1 ↔ a = -⌊r⌋ := by
  rw [← Int.floor_eq_zero_iff, Int.floor_add_intCast]
  omega

end ModelTubeGeometry
end MonopoleEquations
