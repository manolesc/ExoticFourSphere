import MonopoleEquations.ConnectionsAndCurvature.ConformalRescaleFieldStrength
import MonopoleEquations.GaugeRepresentations.QuaternionicUnitaryRepresentation
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace ConformalRescaleEquations

theorem directionalDeriv_rpow {e : Frame} {φ : RealFourSpace → ℝ} {x : RealFourSpace} (hφ : DifferentiableAt ℝ φ x) (h0 : φ x ≠ 0)
    (p : ℝ) (i : Fin 4) : e.directionalDeriv i (fun y => φ y ^ p) x = (p * φ x ^ (p - 1)) * e.directionalDeriv i φ x := by
  unfold Frame.directionalDeriv
  rw [(hφ.hasFDerivAt.rpow_const (p := p) (Or.inl h0)).fderiv]
  rfl

theorem sum_star_quaternionBasis_conformal_eq_zero (c : Fin 4 → ℝ) : ∑ i, (((3 / 2 : ℝ) * c i) • star (quaternionBasis i) +
    star (quaternionBasis i) * ∑ k, (c k / 4) • (quaternionBasis k * star (quaternionBasis i) - quaternionBasis i * star (quaternionBasis k))) = 0 := by
  ext <;> simp [Fin.sum_univ_four, quaternionBasis] <;> ring

theorem sum_quaternionBasis_conformal_eq_zero (c : Fin 4 → ℝ) : ∑ i, (((3 / 2 : ℝ) * c i) • quaternionBasis i -
    quaternionBasis i * ∑ k, (c k / 4) • (star (quaternionBasis i) * quaternionBasis k - star (quaternionBasis k) * quaternionBasis i)) = 0 := by
  ext <;> simp [Fin.sum_univ_four, quaternionBasis] <;> ring

section
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem sum_quaternionMul_star_conformal_eq_zero {P : QuaternionicRepresentation r s V} (hP : P.IsQuaternionicUnitary) (c : Fin 4 → ℝ) (v : V) :
    ∑ i, (((3 / 2 : ℝ) * c i) • P.quaternionMul (star (quaternionBasis i)) v + P.quaternionMul (star (quaternionBasis i))
      (P.quaternionMul (∑ k, (c k / 4) • (quaternionBasis k * star (quaternionBasis i) - quaternionBasis i * star (quaternionBasis k))) v)) = 0 := by
  have h : ∀ i, ((3 / 2 : ℝ) * c i) • P.quaternionMul (star (quaternionBasis i)) v + P.quaternionMul (star (quaternionBasis i))
      (P.quaternionMul (∑ k, (c k / 4) • (quaternionBasis k * star (quaternionBasis i) - quaternionBasis i * star (quaternionBasis k))) v) =
      P.quaternionMul (((3 / 2 : ℝ) * c i) • star (quaternionBasis i) +
        star (quaternionBasis i) * ∑ k, (c k / 4) • (quaternionBasis k * star (quaternionBasis i) - quaternionBasis i * star (quaternionBasis k))) v := by
    intro i
    simp only [map_add, map_smul, hP.quaternionMul_mul, add_apply, smul_apply]
    rfl
  rw [Finset.sum_congr rfl fun i _ => h i, ← sum_apply, ← map_sum, sum_star_quaternionBasis_conformal_eq_zero,
    map_zero, zero_apply]

theorem sum_quaternionMul_conformal_eq_zero {P : QuaternionicRepresentation r s V} (hP : P.IsQuaternionicUnitary) (c : Fin 4 → ℝ) (v : V) :
    ∑ i, (((3 / 2 : ℝ) * c i) • P.quaternionMul (quaternionBasis i) v - P.quaternionMul (quaternionBasis i)
      (P.quaternionMul (∑ k, (c k / 4) • (star (quaternionBasis i) * quaternionBasis k - star (quaternionBasis k) * quaternionBasis i)) v)) = 0 := by
  have h : ∀ i, ((3 / 2 : ℝ) * c i) • P.quaternionMul (quaternionBasis i) v - P.quaternionMul (quaternionBasis i)
      (P.quaternionMul (∑ k, (c k / 4) • (star (quaternionBasis i) * quaternionBasis k - star (quaternionBasis k) * quaternionBasis i)) v) =
      P.quaternionMul (((3 / 2 : ℝ) * c i) • quaternionBasis i -
        quaternionBasis i * ∑ k, (c k / 4) • (star (quaternionBasis i) * quaternionBasis k - star (quaternionBasis k) * quaternionBasis i)) v := by
    intro i
    simp only [map_sub, map_smul, hP.quaternionMul_mul, sub_apply, smul_apply]
    rfl
  rw [Finset.sum_congr rfl fun i _ => h i, ← sum_apply, ← map_sum, sum_quaternionBasis_conformal_eq_zero,
    map_zero, zero_apply]

variable [Fact MetricConformalChange] {P : QuaternionicRepresentation r s V} {e : Frame} {U : Set RealFourSpace} {φ : RealFourSpace → ℝ} {A : GaugePotential r s}
  {Φ : RealFourSpace → V}

theorem exists_rpow_half_eq_pow {φx : ℝ} (h : 0 < φx) : ∃ a : ℝ, φx = a ^ 2 ∧ φx ^ ((3 / 2 : ℝ) - 1) = a ∧
    φx ^ (3 / 2 : ℝ) = a ^ 3 ∧ φx ^ (5 / 2 : ℝ) = a ^ 5 := by
  refine ⟨φx ^ (1 / 2 : ℝ), ?_, ?_, ?_, ?_⟩
  · rw [← Real.rpow_natCast, ← Real.rpow_mul h.le]; norm_num
  · norm_num
  · rw [← Real.rpow_natCast, ← Real.rpow_mul h.le]; norm_num
  · rw [← Real.rpow_natCast, ← Real.rpow_mul h.le]; norm_num

theorem covariantDerivAlong_positiveSpinorConnection_conformalRescale (he : e.IsSmoothOn U) (hφ : ContDiffOn ℝ ∞ φ U) (hpos : ∀ x ∈ U, 0 < φ x) {x : RealFourSpace}
    (hx : x ∈ U) (hΦ : DifferentiableAt ℝ Φ x) {a : ℝ} (h2 : φ x = a ^ 2)
    (h1 : φ x ^ ((3 / 2 : ℝ) - 1) = a) (h3 : φ x ^ (3 / 2 : ℝ) = a ^ 3) (i : Fin 4) :
    covariantDerivAlong (e.conformalRescale φ) (P.positiveSpinorConnection (e.conformalRescale φ) fun y => φ y • A y) i (fun y => φ y ^ (3 / 2 : ℝ) • Φ y) x =
      a ^ 5 • covariantDerivAlong e (P.positiveSpinorConnection e A) i Φ x + a ^ 3 • (((3 / 2 : ℝ) * e.directionalDeriv i φ x) • Φ x +
        P.quaternionMul (∑ k, (e.directionalDeriv k φ x / 4) • (quaternionBasis k * star (quaternionBasis i) - quaternionBasis i * star (quaternionBasis k))) (Φ x)) := by
  have hφx : DifferentiableAt ℝ φ x := he.differentiableAt hφ hx
  have hp : DifferentiableAt ℝ (fun y => φ y ^ (3 / 2 : ℝ)) x :=
    hφx.rpow_const (Or.inl (hpos x hx).ne')
  simp only [covariantDerivAlong, QuaternionicRepresentation.positiveSpinorConnection]
  rw [directionalDeriv_conformalRescale, Frame.directionalDeriv_smul hp hΦ, directionalDeriv_rpow hφx (hpos x hx).ne', selfDualConnectionForm_conformalRescale he hφ hpos hx]
  simp only [add_apply, map_add, map_smul, PiLp.smul_apply, smul_apply]
  rw [h1, h3, h2]
  module

theorem covariantDerivAlong_negativeSpinorConnection_conformalRescale (he : e.IsSmoothOn U) (hφ : ContDiffOn ℝ ∞ φ U) (hpos : ∀ x ∈ U, 0 < φ x) {x : RealFourSpace}
    (hx : x ∈ U) (hΦ : DifferentiableAt ℝ Φ x) {a : ℝ} (h2 : φ x = a ^ 2)
    (h1 : φ x ^ ((3 / 2 : ℝ) - 1) = a) (h3 : φ x ^ (3 / 2 : ℝ) = a ^ 3) (i : Fin 4) :
    covariantDerivAlong (e.conformalRescale φ) (P.negativeSpinorConnection (e.conformalRescale φ) fun y => φ y • A y) i (fun y => φ y ^ (3 / 2 : ℝ) • Φ y) x =
      a ^ 5 • covariantDerivAlong e (P.negativeSpinorConnection e A) i Φ x + a ^ 3 • (((3 / 2 : ℝ) * e.directionalDeriv i φ x) • Φ x -
        P.quaternionMul (∑ k, (e.directionalDeriv k φ x / 4) • (star (quaternionBasis i) * quaternionBasis k - star (quaternionBasis k) * quaternionBasis i)) (Φ x)) := by
  have hφx : DifferentiableAt ℝ φ x := he.differentiableAt hφ hx
  have hp : DifferentiableAt ℝ (fun y => φ y ^ (3 / 2 : ℝ)) x :=
    hφx.rpow_const (Or.inl (hpos x hx).ne')
  simp only [covariantDerivAlong, QuaternionicRepresentation.negativeSpinorConnection]
  rw [directionalDeriv_conformalRescale, Frame.directionalDeriv_smul hp hΦ, directionalDeriv_rpow hφx (hpos x hx).ne', antiSelfDualConnectionForm_conformalRescale he hφ hpos hx]
  simp only [add_apply, sub_apply, map_add, map_sub,
    map_smul, PiLp.smul_apply, smul_apply]
  rw [h1, h3, h2]
  module

theorem chiralOperator_conformalRescale (hP : P.IsQuaternionicUnitary) (he : e.IsSmoothOn U) (hφ : ContDiffOn ℝ ∞ φ U)
    (hpos : ∀ x ∈ U, 0 < φ x) {x : RealFourSpace} (hx : x ∈ U) (hΦ : DifferentiableAt ℝ Φ x) :
    P.chiralOperator (e.conformalRescale φ) (fun y => φ y • A y) (fun y => φ y ^ (3 / 2 : ℝ) • Φ y) x =
      φ x ^ (5 / 2 : ℝ) • P.chiralOperator e A Φ x ∧
    P.chiralOperatorAdjoint (e.conformalRescale φ) (fun y => φ y • A y) (fun y => φ y ^ (3 / 2 : ℝ) • Φ y) x =
      φ x ^ (5 / 2 : ℝ) • P.chiralOperatorAdjoint e A Φ x := by
  obtain ⟨a, h2, h1, h3, h5⟩ := exists_rpow_half_eq_pow (hpos x hx)
  rw [h5]
  constructor
  · simp only [QuaternionicRepresentation.chiralOperator, covariantFirstOrderOperator, QuaternionicRepresentation.symbol]
    rw [Finset.sum_congr rfl fun i _ => by rw [covariantDerivAlong_positiveSpinorConnection_conformalRescale (A := A) he hφ hpos hx hΦ h2 h1 h3 i]]
    simp only [map_add, map_smul]
    rw [Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.smul_sum, sum_quaternionMul_star_conformal_eq_zero hP, smul_zero, add_zero]
  · simp only [QuaternionicRepresentation.chiralOperatorAdjoint, covariantFirstOrderOperator, QuaternionicRepresentation.adjointSymbol, Pi.neg_apply]
    rw [Finset.sum_congr rfl fun i _ => by rw [covariantDerivAlong_negativeSpinorConnection_conformalRescale (A := A) he hφ hpos hx hΦ h2 h1 h3 i]]
    simp only [map_add, map_sub, map_smul]
    rw [Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.smul_sum, sum_quaternionMul_conformal_eq_zero hP, smul_zero, add_zero,
      smul_neg]
end

end ConformalRescaleEquations
end MonopoleEquations
