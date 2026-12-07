import MonopoleEquations.RadialAndCylinderGauges.QuaternionicOrbitMapLowerBound
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter
noncomputable section
namespace MonopoleEquations
namespace LinearizedOperatorCoercivity
open PlanarFieldEquations

def linearizedSpinorPart (Φ : MatterSpace) (v : FieldSpace) : MatterSpace := ∑ i, bifundamentalDoubletFirstRep.symbol i (infinitesimalRepresentation (v.fst i) Φ)

def linearizedComponentNormSum (Φ : MatterSpace) (v : FieldSpace) : ℝ := ∑ m, ‖momentMapComponents Φ v.snd m‖ + ‖linearizedSpinorPart Φ v‖

def sumSqNorm (Φ : MatterSpace) (v : FieldSpace) : ℝ := ∑ m, ‖momentMapComponents Φ v.snd m‖ ^ 2 + ‖linearizedSpinorPart Φ v‖ ^ 2

theorem sum_sq_le_sq_sum_and_sq_sum_le_five_mul {a b c d e : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e) :
    a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 + e ^ 2 ≤ (a + b + c + d + e) ^ 2 ∧
      (a + b + c + d + e) ^ 2 ≤ 5 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 + e ^ 2) := by
  constructor <;> nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (a - d), sq_nonneg (a - e),
    sq_nonneg (b - c), sq_nonneg (b - d), sq_nonneg (b - e), sq_nonneg (c - d), sq_nonneg (c - e),
    sq_nonneg (d - e), mul_nonneg ha hb, mul_nonneg ha hc, mul_nonneg ha hd, mul_nonneg ha he,
    mul_nonneg hb hc, mul_nonneg hb hd, mul_nonneg hb he, mul_nonneg hc hd, mul_nonneg hc he, mul_nonneg hd he]

theorem linearizedComponentNormSum_nonneg (Φ : MatterSpace) (v : FieldSpace) : 0 ≤ linearizedComponentNormSum Φ v :=
  add_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _) (norm_nonneg _)

theorem sumSqNorm_le_sq_linearizedComponentNormSum_le_five_mul (Φ : MatterSpace) (v : FieldSpace) : sumSqNorm Φ v ≤ linearizedComponentNormSum Φ v ^ 2 ∧ linearizedComponentNormSum Φ v ^ 2 ≤ 5 * sumSqNorm Φ v := by
  have h := sum_sq_le_sq_sum_and_sq_sum_le_five_mul (norm_nonneg (momentMapComponents Φ v.snd 0)) (norm_nonneg (momentMapComponents Φ v.snd 1)) (norm_nonneg (momentMapComponents Φ v.snd 2))
    (norm_nonneg (momentMapComponents Φ v.snd 3)) (norm_nonneg (linearizedSpinorPart Φ v))
  simp only [sumSqNorm, linearizedComponentNormSum, Fin.sum_univ_four]
  exact h

theorem norm_sq_fieldSpace_eq_sum (v : FieldSpace) : ‖v‖ ^ 2 = ∑ i, ‖v.fst i‖ ^ 2 + ‖v.snd‖ ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]

theorem mul_norm_sq_le_sumSqNorm_groupAction_of_unitary {c : ℝ} (hc : 0 < c)
    (hlow : ∀ ξ : Fin 4 → GaugeAlgebra, c * ∑ m, ‖ξ m‖ ^ 2 ≤ ‖bifundamentalDoubletFirstRep.quaternionicOrbitMap basePointSpinor ξ‖ ^ 2)
    {g : GaugeAmbientAlgebra 2 2} (hg : g ∈ unitary (GaugeAmbientAlgebra 2 2)) (v : FieldSpace) : c * ‖v‖ ^ 2 ≤ sumSqNorm (bifundamentalDoubletFirstRep.groupAction g basePointSpinor) v := by
  have hg' : star g ∈ unitary (GaugeAmbientAlgebra 2 2) := Unitary.star_mem hg
  set φ' := bifundamentalDoubletFirstRep.groupAction (star g) v.snd with hφ'
  set a' : Fin 4 → GaugeAlgebra := fun i => InfinitesimalGaugeAlgebra.adjointAction (star g) (v.fst i) with ha'
  have hAd : ∀ ξ, InfinitesimalGaugeAlgebra.adjointAction g (InfinitesimalGaugeAlgebra.adjointAction (star g) ξ) = ξ := by
    intro ξ
    rw [← ContinuousLinearMap.mul_apply, ← InfinitesimalGaugeAlgebra.adjointAction_mul, Unitary.mul_star_self_of_mem hg, InfinitesimalGaugeAlgebra.adjointAction_one]; rfl
  have hact : bifundamentalDoubletFirstRep.groupAction g φ' = v.snd := by
    rw [hφ', ← ContinuousLinearMap.mul_apply, bifundamentalDoubletFirstRep_isQuaternionicUnitary.groupAction_mul_star_self hg]; rfl
  have hM : ∀ m, momentMapComponents (bifundamentalDoubletFirstRep.groupAction g basePointSpinor) v.snd m = InfinitesimalGaugeAlgebra.adjointAction g (momentMapComponents basePointSpinor φ' m) := by
    rw [← hact]
    intro m
    fin_cases m
    · have := SymbolEquivarianceCoefficients.infinitesimalActionDual_quaternionMul_groupAction bifundamentalDoubletFirstRep_isQuaternionicUnitary hg (p := 1) (by simp) basePointSpinor φ'
      simpa [bifundamentalDoubletFirstRep_isQuaternionicUnitary.quaternionMul_one, momentMapComponents] using this
    · exact bifundamentalDoubletFirstRep_isQuaternionicUnitary.polarizedMomentMap_groupAction hg _ _ _
    · exact bifundamentalDoubletFirstRep_isQuaternionicUnitary.polarizedMomentMap_groupAction hg _ _ _
    · exact bifundamentalDoubletFirstRep_isQuaternionicUnitary.polarizedMomentMap_groupAction hg _ _ _
  have hX : linearizedSpinorPart (bifundamentalDoubletFirstRep.groupAction g basePointSpinor) v = bifundamentalDoubletFirstRep.groupAction g (∑ i, bifundamentalDoubletFirstRep.symbol i (infinitesimalRepresentation (a' i) basePointSpinor)) := by
    unfold linearizedSpinorPart
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have e1 : v.fst i = InfinitesimalGaugeAlgebra.adjointAction g (a' i) := (hAd _).symm
    rw [e1, SymbolEquivarianceCoefficients.infinitesimalAction_adjointAction_groupAction bifundamentalDoubletFirstRep_isQuaternionicUnitary hg]
    exact (congrArg (fun L => L (infinitesimalRepresentation (a' i) basePointSpinor)) (bifundamentalDoubletFirstRep_isQuaternionicUnitary.groupAction_commute_quaternionMul g (star (quaternionBasis i)))).symm
  have hS : sumSqNorm (bifundamentalDoubletFirstRep.groupAction g basePointSpinor) v = ∑ m, ‖momentMapComponents basePointSpinor φ' m‖ ^ 2 + ‖∑ i, bifundamentalDoubletFirstRep.symbol i (infinitesimalRepresentation (a' i) basePointSpinor)‖ ^ 2 := by
    simp only [sumSqNorm, hM, InfinitesimalGaugeAlgebra.norm_adjointAction_of_mem_unitary hg, hX, bifundamentalDoubletFirstRep_isQuaternionicUnitary.norm_groupAction hg]
  have h1 := sq_norm_le_sum_sq_norm_momentMapComponents hc hlow φ'
  have h2 := sum_sq_norm_le_sq_norm_sum_symbol_gaugeAction hlow a'
  have e1 : ‖φ'‖ = ‖v.snd‖ := bifundamentalDoubletFirstRep_isQuaternionicUnitary.norm_groupAction hg' _
  have e2 : ∀ i, ‖a' i‖ = ‖v.fst i‖ := fun i => InfinitesimalGaugeAlgebra.norm_adjointAction_of_mem_unitary hg' _
  simp only [e1, e2] at h1 h2
  rw [hS, norm_sq_fieldSpace_eq_sum]
  linarith

end LinearizedOperatorCoercivity
end MonopoleEquations
