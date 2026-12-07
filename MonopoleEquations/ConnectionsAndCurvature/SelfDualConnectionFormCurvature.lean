import MonopoleEquations.ConnectionsAndCurvature.QuaternionFormCurvature
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace SelfDualFormCurvature
variable {e : Frame} {U : Set RealFourSpace} {x : RealFourSpace}

theorem soFourToSpOnePlus_linearCombination (A B Cq : Fin 4 → Fin 4 → ℝ) (c : Fin 4 → ℝ) (D : Fin 4 → Fin 4 → Fin 4 → ℝ) :
    soFourToSpOnePlus (fun k l => A k l - B k l + Cq k l - ∑ m, c m * D m k l) =
      soFourToSpOnePlus A - soFourToSpOnePlus B + soFourToSpOnePlus Cq - ∑ m, c m • soFourToSpOnePlus (D m) := by
  ext <;> simp [soFourToSpOnePlus, Fin.sum_univ_four, quaternionBasis, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
    Quaternion.imK_mul] <;> ring

theorem directionalDeriv_selfDualConnectionForm (he : e.IsSmoothOn U) (hx : x ∈ U) (i j : Fin 4) :
    e.directionalDeriv i (fun y => e.selfDualConnectionForm y j) x = soFourToSpOnePlus (fun k l => e.directionalDeriv i (e.connectionCoeff j k l) x) := by
  have dl : ∀ k l, DifferentiableAt ℝ (fun y => e.connectionCoeff j k l y / 4) x := fun k l => by
    have h : DifferentiableAt ℝ (e.connectionCoeff j k l) x := he.differentiableAt (he.contDiffOn_connectionCoeff j k l) hx
    simpa [div_eq_mul_inv] using h.mul_const (4:ℝ)⁻¹
  show e.directionalDeriv i (fun y => ∑ k, ∑ l, (e.connectionCoeff j k l y / 4) • (quaternionBasis l * star (quaternionBasis k))) x = _
  rw [Frame.directionalDeriv_sum _ (fun k _ => DifferentiableAt.fun_sum fun l _ => (dl k l).smul_const _)]
  unfold soFourToSpOnePlus
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Frame.directionalDeriv_sum _ (fun l _ => (dl k l).smul_const _)]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [directionalDeriv_smul_const (dl k l), directionalDeriv_div_four]

theorem quaternionFormCurvature_selfDualConnectionForm [Fact CurvatureOfInducedConnections] (he : e.IsSmoothOn U) (hx : x ∈ U) (i j : Fin 4) :
    quaternionFormCurvature e e.selfDualConnectionForm x i j = e.selfDualCurvatureQuaternion x i j := by
  have hr : e.selfDualCurvatureQuaternion x i j = soFourToSpOnePlus (fun k l => e.curvatureTensor x i j k l) := rfl
  have hre : (fun k l => e.curvatureTensor x i j k l) = fun k l => e.directionalDeriv i (e.connectionCoeff j k l) x - e.directionalDeriv j (e.connectionCoeff i k l) x +
      (∑ m, (e.connectionCoeff j k m x * e.connectionCoeff i m l x - e.connectionCoeff i k m x * e.connectionCoeff j m l x)) -
      ∑ m, e.structureCoeff i j m x * e.connectionCoeff m k l x := by
    funext k l; exact (Fact.out : CurvatureOfInducedConnections).curvatureTensor_eq_connectionCoeff he x hx i j k l
  have key := soFourToSpOnePlus_linearCombination (fun k l => e.directionalDeriv i (e.connectionCoeff j k l) x) (fun k l => e.directionalDeriv j (e.connectionCoeff i k l) x)
    (fun k l => ∑ m, (e.connectionCoeff j k m x * e.connectionCoeff i m l x - e.connectionCoeff i k m x * e.connectionCoeff j m l x))
    (fun m => e.structureCoeff i j m x) (fun m k l => e.connectionCoeff m k l x)
  have br := soFourToSpOnePlus_commutator (fun k l => e.connectionCoeff i k l x) (fun k l => e.connectionCoeff j k l x)
    (fun j k => e.connectionCoeff_swap_right i j k x) (fun k l => e.connectionCoeff_swap_right j k l x)
  beta_reduce at key br
  rw [hr, hre, key, br, quaternionFormCurvature, directionalDeriv_selfDualConnectionForm he hx, directionalDeriv_selfDualConnectionForm he hx]
  rfl

theorem soFourToSpOneMinus_linearCombination (A B Cq : Fin 4 → Fin 4 → ℝ) (c : Fin 4 → ℝ) (D : Fin 4 → Fin 4 → Fin 4 → ℝ) :
    soFourToSpOneMinus (fun k l => A k l - B k l + Cq k l - ∑ m, c m * D m k l) =
      soFourToSpOneMinus A - soFourToSpOneMinus B + soFourToSpOneMinus Cq - ∑ m, c m • soFourToSpOneMinus (D m) := by
  ext <;> simp [soFourToSpOneMinus, Fin.sum_univ_four, quaternionBasis, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
    Quaternion.imK_mul] <;> ring

theorem directionalDeriv_antiSelfDualConnectionForm (he : e.IsSmoothOn U) (hx : x ∈ U) (i j : Fin 4) :
    e.directionalDeriv i (fun y => e.antiSelfDualConnectionForm y j) x = soFourToSpOneMinus (fun k l => e.directionalDeriv i (e.connectionCoeff j k l) x) := by
  have dl : ∀ k l, DifferentiableAt ℝ (fun y => e.connectionCoeff j k l y / 4) x := fun k l => by
    have h : DifferentiableAt ℝ (e.connectionCoeff j k l) x := he.differentiableAt (he.contDiffOn_connectionCoeff j k l) hx
    simpa [div_eq_mul_inv] using h.mul_const (4:ℝ)⁻¹
  show e.directionalDeriv i (fun y => -∑ k, ∑ l, (e.connectionCoeff j k l y / 4) • (star (quaternionBasis k) * quaternionBasis l)) x = _
  rw [Frame.directionalDeriv_neg]
  rw [Frame.directionalDeriv_sum _ (fun k _ => DifferentiableAt.fun_sum fun l _ => (dl k l).smul_const _)]
  unfold soFourToSpOneMinus
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Frame.directionalDeriv_sum _ (fun l _ => (dl k l).smul_const _)]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [directionalDeriv_smul_const (dl k l), directionalDeriv_div_four]

theorem quaternionFormCurvature_antiSelfDualConnectionForm [Fact CurvatureOfInducedConnections] (he : e.IsSmoothOn U) (hx : x ∈ U) (i j : Fin 4) :
    quaternionFormCurvature e e.antiSelfDualConnectionForm x i j = e.antiSelfDualCurvatureQuaternion x i j := by
  have hr : e.antiSelfDualCurvatureQuaternion x i j = soFourToSpOneMinus (fun k l => e.curvatureTensor x i j k l) := rfl
  have hre : (fun k l => e.curvatureTensor x i j k l) = fun k l => e.directionalDeriv i (e.connectionCoeff j k l) x - e.directionalDeriv j (e.connectionCoeff i k l) x +
      (∑ m, (e.connectionCoeff j k m x * e.connectionCoeff i m l x - e.connectionCoeff i k m x * e.connectionCoeff j m l x)) -
      ∑ m, e.structureCoeff i j m x * e.connectionCoeff m k l x := by
    funext k l; exact (Fact.out : CurvatureOfInducedConnections).curvatureTensor_eq_connectionCoeff he x hx i j k l
  have key := soFourToSpOneMinus_linearCombination (fun k l => e.directionalDeriv i (e.connectionCoeff j k l) x) (fun k l => e.directionalDeriv j (e.connectionCoeff i k l) x)
    (fun k l => ∑ m, (e.connectionCoeff j k m x * e.connectionCoeff i m l x - e.connectionCoeff i k m x * e.connectionCoeff j m l x))
    (fun m => e.structureCoeff i j m x) (fun m k l => e.connectionCoeff m k l x)
  have br := soFourToSpOneMinus_commutator (fun k l => e.connectionCoeff i k l x) (fun k l => e.connectionCoeff j k l x)
    (fun j k => e.connectionCoeff_swap_right i j k x) (fun k l => e.connectionCoeff_swap_right j k l x)
  beta_reduce at key br
  rw [hr, hre, key, br, quaternionFormCurvature, directionalDeriv_antiSelfDualConnectionForm he hx, directionalDeriv_antiSelfDualConnectionForm he hx]
  rfl

end SelfDualFormCurvature
end MonopoleEquations
