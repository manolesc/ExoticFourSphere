import MonopoleEquations.ConnectionsAndCurvature.AdjointConnectionCurvature
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace ConnectionCurvatureIdentities
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def twoFormToQuaternionLeft : (Fin 4 → Fin 4 → ℝ) →L[ℝ] ℍ := LinearMap.toContinuousLinearMap
  { toFun := fun w => ∑ k, ∑ l, (w k l / 4) • (quaternionBasis l * star (quaternionBasis k))
    map_add' := fun x y => by
      simp only [Pi.add_apply, add_div, add_smul, Finset.sum_add_distrib]
    map_smul' := fun c x => by
      simp only [Pi.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul, RingHom.id_apply,
        mul_div_assoc] }

def twoFormToQuaternionRight : (Fin 4 → Fin 4 → ℝ) →L[ℝ] ℍ := LinearMap.toContinuousLinearMap
  { toFun := fun w => -∑ k, ∑ l, (w k l / 4) • (star (quaternionBasis k) * quaternionBasis l)
    map_add' := fun x y => by
      simp only [Pi.add_apply, add_div, add_smul, Finset.sum_add_distrib, neg_add]
    map_smul' := fun c x => by
      simp only [Pi.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul, RingHom.id_apply,
        mul_div_assoc, smul_neg] }

theorem twoFormToQuaternionLeft_apply (w : Fin 4 → Fin 4 → ℝ) :
    twoFormToQuaternionLeft w = ∑ k, ∑ l, (w k l / 4) • (quaternionBasis l * star (quaternionBasis k)) := rfl
theorem twoFormToQuaternionRight_apply (w : Fin 4 → Fin 4 → ℝ) :
    twoFormToQuaternionRight w = -∑ k, ∑ l, (w k l / 4) • (star (quaternionBasis k) * quaternionBasis l) := rfl

theorem twoFormToQuaternionLeft_commutator {A B : Fin 4 → Fin 4 → ℝ} (hA : ∀ k l, A l k = -A k l)
    (hB : ∀ k l, B l k = -B k l) :
    twoFormToQuaternionLeft A * twoFormToQuaternionLeft B - twoFormToQuaternionLeft B * twoFormToQuaternionLeft A = twoFormToQuaternionLeft (fun k l => ∑ m, (B k m * A m l - A k m * B m l)) := by
  have A00 : A 0 0 = 0 := by linarith [hA 0 0]
  have A11 : A 1 1 = 0 := by linarith [hA 1 1]
  have A22 : A 2 2 = 0 := by linarith [hA 2 2]
  have A33 : A 3 3 = 0 := by linarith [hA 3 3]
  have A10 := hA 0 1
  have A20 := hA 0 2
  have A30 := hA 0 3
  have A21 := hA 1 2
  have A31 := hA 1 3
  have A32 := hA 2 3
  have B00 : B 0 0 = 0 := by linarith [hB 0 0]
  have B11 : B 1 1 = 0 := by linarith [hB 1 1]
  have B22 : B 2 2 = 0 := by linarith [hB 2 2]
  have B33 : B 3 3 = 0 := by linarith [hB 3 3]
  have B10 := hB 0 1
  have B20 := hB 0 2
  have B30 := hB 0 3
  have B21 := hB 1 2
  have B31 := hB 1 3
  have B32 := hB 2 3
  simp only [twoFormToQuaternionLeft_apply, Fin.sum_univ_four]
  ext <;> simp [quaternionBasis, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
    A00, A11, A22, A33, A10, A20, A30, A21, A31, A32, B00, B11, B22, B33, B10, B20, B30, B21, B31, B32] <;> ring

theorem twoFormToQuaternionRight_commutator {A B : Fin 4 → Fin 4 → ℝ} (hA : ∀ k l, A l k = -A k l)
    (hB : ∀ k l, B l k = -B k l) :
    twoFormToQuaternionRight A * twoFormToQuaternionRight B - twoFormToQuaternionRight B * twoFormToQuaternionRight A = twoFormToQuaternionRight (fun k l => ∑ m, (B k m * A m l - A k m * B m l)) := by
  have A00 : A 0 0 = 0 := by linarith [hA 0 0]
  have A11 : A 1 1 = 0 := by linarith [hA 1 1]
  have A22 : A 2 2 = 0 := by linarith [hA 2 2]
  have A33 : A 3 3 = 0 := by linarith [hA 3 3]
  have A10 := hA 0 1
  have A20 := hA 0 2
  have A30 := hA 0 3
  have A21 := hA 1 2
  have A31 := hA 1 3
  have A32 := hA 2 3
  have B00 : B 0 0 = 0 := by linarith [hB 0 0]
  have B11 : B 1 1 = 0 := by linarith [hB 1 1]
  have B22 : B 2 2 = 0 := by linarith [hB 2 2]
  have B33 : B 3 3 = 0 := by linarith [hB 3 3]
  have B10 := hB 0 1
  have B20 := hB 0 2
  have B30 := hB 0 3
  have B21 := hB 1 2
  have B31 := hB 1 3
  have B32 := hB 2 3
  simp only [twoFormToQuaternionRight_apply, Fin.sum_univ_four]
  ext <;> simp [quaternionBasis, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
    A00, A11, A22, A33, A10, A20, A30, A21, A31, A32, B00, B11, B22, B33, B10, B20, B30, B21, B31, B32] <;> ring

theorem selfDualConnectionForm_eq (e : Frame) (y : RealFourSpace) (i : Fin 4) : e.selfDualConnectionForm y i = twoFormToQuaternionLeft (fun k l => e.connectionCoeff i k l y) := rfl
theorem antiSelfDualConnectionForm_eq (e : Frame) (y : RealFourSpace) (i : Fin 4) : e.antiSelfDualConnectionForm y i = twoFormToQuaternionRight (fun k l => e.connectionCoeff i k l y) := rfl
theorem selfDualCurvatureQuaternion_eq (e : Frame) (x : RealFourSpace) (i j : Fin 4) :
    e.selfDualCurvatureQuaternion x i j = twoFormToQuaternionLeft (fun k l => e.curvatureTensor x i j k l) := rfl
theorem antiSelfDualCurvatureQuaternion_eq (e : Frame) (x : RealFourSpace) (i j : Fin 4) :
    e.antiSelfDualCurvatureQuaternion x i j = twoFormToQuaternionRight (fun k l => e.curvatureTensor x i j k l) := rfl

theorem directionalDeriv_map_connectionCoeff {e : Frame} {U : Set RealFourSpace} (he : e.IsSmoothOn U) {x : RealFourSpace} (hx : x ∈ U)
    (L : (Fin 4 → Fin 4 → ℝ) →L[ℝ] ℍ) (i j : Fin 4) :
    e.directionalDeriv i (fun y => L (fun k l => e.connectionCoeff j k l y)) x = L (fun k l => e.directionalDeriv i (e.connectionCoeff j k l) x) := by
  have hw : DifferentiableAt ℝ (fun y => fun k l => e.connectionCoeff j k l y) x :=
    differentiableAt_pi.2 fun k => differentiableAt_pi.2 fun l => he.differentiableAt (he.contDiffOn_connectionCoeff j k l) hx
  rw [Frame.directionalDeriv_continuousLinearMap L hw]
  congr 1
  funext k l
  rw [Frame.directionalDeriv_pi_apply hw, Frame.directionalDeriv_pi_apply (differentiableAt_pi.1 hw k)]

theorem connectionCoeff_antisymm (e : Frame) (x : RealFourSpace) (i : Fin 4) :
    ∀ k l, (fun k l => e.connectionCoeff i k l x) l k = -(fun k l => e.connectionCoeff i k l x) k l :=
  fun k l => e.connectionCoeff_swap_right i k l x

theorem curvatureTensor_eq_connectionCoeff (hC : CurvatureOfInducedConnections) {e : Frame} {U : Set RealFourSpace} (he : e.IsSmoothOn U) {x : RealFourSpace} (hx : x ∈ U)
    (i j : Fin 4) : (fun k l => e.curvatureTensor x i j k l) = (fun k l => e.directionalDeriv i (e.connectionCoeff j k l) x) -
      (fun k l => e.directionalDeriv j (e.connectionCoeff i k l) x) +
      (fun k l => ∑ m, (e.connectionCoeff j k m x * e.connectionCoeff i m l x - e.connectionCoeff i k m x * e.connectionCoeff j m l x)) -
      ∑ m, e.structureCoeff i j m x • (fun k l => e.connectionCoeff m k l x) := by
  funext k l
  rw [hC.curvatureTensor_eq_connectionCoeff he x hx i j k l]
  simp [Finset.sum_apply]

theorem curvature_selfDualConnectionForm (hC : CurvatureOfInducedConnections) {e : Frame} {U : Set RealFourSpace} (he : e.IsSmoothOn U) {x : RealFourSpace} (hx : x ∈ U)
    (i j : Fin 4) : e.directionalDeriv i (fun y => e.selfDualConnectionForm y j) x - e.directionalDeriv j (fun y => e.selfDualConnectionForm y i) x +
      (e.selfDualConnectionForm x i * e.selfDualConnectionForm x j - e.selfDualConnectionForm x j * e.selfDualConnectionForm x i) - ∑ k, e.structureCoeff i j k x • e.selfDualConnectionForm x k =
      e.selfDualCurvatureQuaternion x i j := by
  simp only [selfDualConnectionForm_eq, selfDualCurvatureQuaternion_eq]
  rw [directionalDeriv_map_connectionCoeff he hx twoFormToQuaternionLeft i j, directionalDeriv_map_connectionCoeff he hx twoFormToQuaternionLeft j i, twoFormToQuaternionLeft_commutator (connectionCoeff_antisymm e x i) (connectionCoeff_antisymm e x j),
    curvatureTensor_eq_connectionCoeff hC he hx i j, map_sub, map_add, map_sub, map_sum]
  simp only [map_smul]

theorem curvature_antiSelfDualConnectionForm (hC : CurvatureOfInducedConnections) {e : Frame} {U : Set RealFourSpace} (he : e.IsSmoothOn U) {x : RealFourSpace} (hx : x ∈ U)
    (i j : Fin 4) : e.directionalDeriv i (fun y => e.antiSelfDualConnectionForm y j) x - e.directionalDeriv j (fun y => e.antiSelfDualConnectionForm y i) x +
      (e.antiSelfDualConnectionForm x i * e.antiSelfDualConnectionForm x j - e.antiSelfDualConnectionForm x j * e.antiSelfDualConnectionForm x i) - ∑ k, e.structureCoeff i j k x • e.antiSelfDualConnectionForm x k =
      e.antiSelfDualCurvatureQuaternion x i j := by
  simp only [antiSelfDualConnectionForm_eq, antiSelfDualCurvatureQuaternion_eq]
  rw [directionalDeriv_map_connectionCoeff he hx twoFormToQuaternionRight i j, directionalDeriv_map_connectionCoeff he hx twoFormToQuaternionRight j i, twoFormToQuaternionRight_commutator (connectionCoeff_antisymm e x i) (connectionCoeff_antisymm e x j),
    curvatureTensor_eq_connectionCoeff hC he hx i j, map_sub, map_add, map_sub, map_sum]
  simp only [map_smul]

theorem antiSelfDual_mul_star_sub_star_mul_selfDual (hF : TwoFormDecomposition) (e : Frame) (x : RealFourSpace) (i j : Fin 4) :
    e.antiSelfDualConnectionForm x i * star (quaternionBasis j) - star (quaternionBasis j) * e.selfDualConnectionForm x i = ∑ k, e.connectionCoeff i j k x • star (quaternionBasis k) := by
  have hs : ∀ (c : ℝ) (q : ℍ), star (c • q) = c • star q := fun c q => by ext <;> simp
  calc e.antiSelfDualConnectionForm x i * star (quaternionBasis j) - star (quaternionBasis j) * e.selfDualConnectionForm x i
      = star (e.selfDualConnectionForm x i * quaternionBasis j - quaternionBasis j * e.antiSelfDualConnectionForm x i) := by
        rw [star_sub, star_mul, star_mul, e.star_selfDualConnectionForm, e.star_antiSelfDualConnectionForm]; noncomm_ring
    _ = star (∑ k, quaternionCoords (e.selfDualConnectionForm x i * quaternionBasis j - quaternionBasis j * e.antiSelfDualConnectionForm x i) k • quaternionBasis k) := by rw [← eq_sum_quaternionCoords_smul_quaternionBasis]
    _ = ∑ k, e.connectionCoeff i j k x • star (quaternionBasis k) := by
        rw [star_sum]; simp only [hs, hF.connectionCoeff_eq_quaternionCoords e x i j]

end ConnectionCurvatureIdentities
end MonopoleEquations
