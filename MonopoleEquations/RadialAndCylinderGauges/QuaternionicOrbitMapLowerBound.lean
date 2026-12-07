import MonopoleEquations.RadialAndCylinderGauges.DeformationCrossTerm
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter
noncomputable section
namespace MonopoleEquations
namespace LinearizedOperatorCoercivity
open PlanarFieldEquations

def quaternionBasisStarSign (i : Fin 4) : ℝ := if i = 0 then 1 else -1

theorem star_quaternionBasis (i : Fin 4) : star (quaternionBasis i) = quaternionBasisStarSign i • quaternionBasis i := by
  fin_cases i <;> ext <;> simp only [Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star,
    Quaternion.imK_star, Quaternion.re_smul, Quaternion.imI_smul, Quaternion.imJ_smul, Quaternion.imK_smul] <;>
    simp [quaternionBasis, quaternionMk, quaternionBasisStarSign]

theorem abs_quaternionBasisStarSign (i : Fin 4) : |quaternionBasisStarSign i| = 1 := by
  unfold quaternionBasisStarSign; split_ifs <;> simp

theorem sum_symbol_gaugeAction_eq_quaternionicOrbitMap (a : Fin 4 → GaugeAlgebra) (Φ : MatterSpace) :
    ∑ i, bifundamentalDoubletFirstRep.symbol i (infinitesimalRepresentation (a i) Φ) = bifundamentalDoubletFirstRep.quaternionicOrbitMap Φ (fun m => quaternionBasisStarSign m • a m) := by
  simp only [QuaternionicRepresentation.quaternionicOrbitMap, ContinuousLinearMap.coe_sum', Finset.sum_apply, ContinuousLinearMap.coe_comp',
    Function.comp_apply, ContinuousLinearMap.proj_apply, ContinuousLinearMap.flip_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [QuaternionicRepresentation.symbol, star_quaternionBasis, map_smul, ContinuousLinearMap.smul_apply]

theorem exists_pos_lower_bound_quaternionicOrbitMap : ∃ c > 0, ∀ ξ : Fin 4 → GaugeAlgebra, c * ∑ m, ‖ξ m‖ ^ 2 ≤ ‖bifundamentalDoubletFirstRep.quaternionicOrbitMap basePointSpinor ξ‖ ^ 2 := by
  have hb := (Fact.out : FirstRepBasePointOrbitMapBijective) 1 (Or.inl rfl)
  let E := (LinearEquiv.ofBijective (bifundamentalDoubletFirstRep.quaternionicOrbitMap basePointSpinor).toLinearMap hb).toContinuousLinearEquiv
  set K := ‖(E.symm : MatterSpace →L[ℝ] (Fin 4 → GaugeAlgebra))‖
  refine ⟨1 / (4 * (K ^ 2 + 1)), by positivity, fun ξ => ?_⟩
  have h1 : ‖ξ‖ ≤ K * ‖bifundamentalDoubletFirstRep.quaternionicOrbitMap basePointSpinor ξ‖ := by
    have : ξ = E.symm (bifundamentalDoubletFirstRep.quaternionicOrbitMap basePointSpinor ξ) := (E.symm_apply_apply ξ).symm
    calc ‖ξ‖ = ‖E.symm (bifundamentalDoubletFirstRep.quaternionicOrbitMap basePointSpinor ξ)‖ := congrArg norm this
      _ ≤ K * ‖bifundamentalDoubletFirstRep.quaternionicOrbitMap basePointSpinor ξ‖ := (E.symm : MatterSpace →L[ℝ] (Fin 4 → GaugeAlgebra)).le_opNorm _
  have h2 : ∑ m, ‖ξ m‖ ^ 2 ≤ 4 * ‖ξ‖ ^ 2 := by
    have : ∀ m, ‖ξ m‖ ^ 2 ≤ ‖ξ‖ ^ 2 := fun m => by gcongr; exact norm_le_pi_norm ξ m
    calc ∑ m, ‖ξ m‖ ^ 2 ≤ ∑ _m : Fin 4, ‖ξ‖ ^ 2 := Finset.sum_le_sum fun m _ => this m
      _ = 4 * ‖ξ‖ ^ 2 := by simp
  have hK : 0 ≤ K := norm_nonneg _
  have h3 : ‖ξ‖ ^ 2 ≤ K ^ 2 * ‖bifundamentalDoubletFirstRep.quaternionicOrbitMap basePointSpinor ξ‖ ^ 2 := by
    calc ‖ξ‖ ^ 2 ≤ (K * ‖bifundamentalDoubletFirstRep.quaternionicOrbitMap basePointSpinor ξ‖) ^ 2 := by gcongr
      _ = _ := by ring
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
  nlinarith [norm_nonneg (bifundamentalDoubletFirstRep.quaternionicOrbitMap basePointSpinor ξ), sq_nonneg ‖bifundamentalDoubletFirstRep.quaternionicOrbitMap basePointSpinor ξ‖]

theorem sum_sq_norm_le_sq_norm_sum_symbol_gaugeAction {c : ℝ} (hlow : ∀ ξ : Fin 4 → GaugeAlgebra, c * ∑ m, ‖ξ m‖ ^ 2 ≤ ‖bifundamentalDoubletFirstRep.quaternionicOrbitMap basePointSpinor ξ‖ ^ 2)
    (a : Fin 4 → GaugeAlgebra) : c * ∑ i, ‖a i‖ ^ 2 ≤ ‖∑ i, bifundamentalDoubletFirstRep.symbol i (infinitesimalRepresentation (a i) basePointSpinor)‖ ^ 2 := by
  rw [sum_symbol_gaugeAction_eq_quaternionicOrbitMap]
  refine le_trans (le_of_eq ?_) (hlow _)
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [norm_smul, Real.norm_eq_abs, abs_quaternionBasisStarSign, one_mul]

def momentMapComponents (Φ φ : MatterSpace) : Fin 4 → GaugeAlgebra := ![bifundamentalDoubletFirstRep.infinitesimalActionDual Φ φ, bifundamentalDoubletFirstRep.polarizedMomentMap 0 Φ φ, bifundamentalDoubletFirstRep.polarizedMomentMap 1 Φ φ, bifundamentalDoubletFirstRep.polarizedMomentMap 2 Φ φ]

theorem inner_quaternionicOrbitMap (ξ : Fin 4 → GaugeAlgebra) (Φ φ : MatterSpace) :
    ⟪φ, bifundamentalDoubletFirstRep.quaternionicOrbitMap Φ ξ⟫ = ∑ m, ⟪ξ m, momentMapComponents Φ φ m⟫ := by
  simp only [QuaternionicRepresentation.quaternionicOrbitMap, ContinuousLinearMap.coe_sum', Finset.sum_apply, ContinuousLinearMap.coe_comp',
    Function.comp_apply, ContinuousLinearMap.proj_apply, ContinuousLinearMap.flip_apply, inner_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  fin_cases m
  · simp only [momentMapComponents]
    have : quaternionBasis 0 = 1 := by ext <;> simp [quaternionBasis, quaternionMk]
    simp only [Fin.zero_eta, Fin.isValue, this, bifundamentalDoubletFirstRep_isQuaternionicUnitary.quaternionMul_one, ContinuousLinearMap.one_apply,
      Matrix.cons_val_zero]
    exact inner_gaugeAction _ _ _
  · exact inner_imaginaryUnitAction_gaugeAction 0 _ _ _
  · exact inner_imaginaryUnitAction_gaugeAction 1 _ _ _
  · exact inner_imaginaryUnitAction_gaugeAction 2 _ _ _

theorem mul_le_of_sq_le_mul_of_mul_le {x S M c : ℝ} (hc : 0 < c) (hM : 0 ≤ M) (hS : 0 ≤ S) (h1 : x ^ 2 ≤ S * M)
    (h2 : c * S ≤ x) (hx : 0 ≤ x) : c * x ≤ M := by
  rcases hx.lt_or_eq with hx | hx
  · have : c * x ^ 2 ≤ x * M := by nlinarith
    nlinarith
  · rw [← hx]; simpa using hM

theorem sq_norm_le_sum_sq_norm_momentMapComponents {c : ℝ} (hc : 0 < c)
    (hlow : ∀ ξ : Fin 4 → GaugeAlgebra, c * ∑ m, ‖ξ m‖ ^ 2 ≤ ‖bifundamentalDoubletFirstRep.quaternionicOrbitMap basePointSpinor ξ‖ ^ 2) (φ : MatterSpace) :
    c * ‖φ‖ ^ 2 ≤ ∑ m, ‖momentMapComponents basePointSpinor φ m‖ ^ 2 := by
  obtain ⟨ξ, hξ⟩ := ((Fact.out : FirstRepBasePointOrbitMapBijective) 1 (Or.inl rfl)).2 φ
  have hl := hlow ξ
  have hΦ0 : firstRepBasePoint 1 = basePointSpinor := rfl
  rw [← hΦ0, hξ] at hl
  have hi : ‖φ‖ ^ 2 = ∑ m, ⟪ξ m, momentMapComponents basePointSpinor φ m⟫ := by
    rw [← inner_quaternionicOrbitMap, ← hΦ0, hξ, real_inner_self_eq_norm_sq]
  have hcs : (∑ m, ⟪ξ m, momentMapComponents basePointSpinor φ m⟫) ^ 2 ≤ (∑ m, ‖ξ m‖ ^ 2) * ∑ m, ‖momentMapComponents basePointSpinor φ m‖ ^ 2 := by
    have h1 : ∑ m, ⟪ξ m, momentMapComponents basePointSpinor φ m⟫ ≤ ∑ m, ‖ξ m‖ * ‖momentMapComponents basePointSpinor φ m‖ :=
      Finset.sum_le_sum fun m _ => real_inner_le_norm _ _
    have h0 : 0 ≤ ∑ m, ⟪ξ m, momentMapComponents basePointSpinor φ m⟫ := by rw [← hi]; positivity
    calc (∑ m, ⟪ξ m, momentMapComponents basePointSpinor φ m⟫) ^ 2 ≤ (∑ m, ‖ξ m‖ * ‖momentMapComponents basePointSpinor φ m‖) ^ 2 := by gcongr
      _ ≤ _ := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  rw [← hi] at hcs
  have hM : 0 ≤ ∑ m, ‖momentMapComponents basePointSpinor φ m‖ ^ 2 := Finset.sum_nonneg fun m _ => sq_nonneg _
  have hs : 0 ≤ ∑ m, ‖ξ m‖ ^ 2 := Finset.sum_nonneg fun m _ => sq_nonneg _
  exact mul_le_of_sq_le_mul_of_mul_le hc hM hs hcs hl (sq_nonneg _)

end LinearizedOperatorCoercivity
end MonopoleEquations
