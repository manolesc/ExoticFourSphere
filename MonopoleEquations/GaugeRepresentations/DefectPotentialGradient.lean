import MonopoleEquations.GaugeRepresentations.DefectPotentialExpansion
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open Metric Set Filter
noncomputable section
namespace MonopoleEquations.DefectPotentialExpansion
open MonopoleEquations

def quarterPotentialGradient (v : RepresentationSpace) : RepresentationSpace := ∑ k, bifundamentalDoubletFirstRep.quaternionMul (imaginaryUnits k) (bifundamentalDoubletFirstRep.infinitesimalAction (InfinitesimalGaugeAlgebra.couplingScale firstRepCouplings (bifundamentalDoubletFirstRep.momentMap v k)) v) - v

theorem inner_polarizedMomentMap (ξ : InfinitesimalGaugeAlgebra 2 2) (k : Fin 3) (v w : RepresentationSpace) :
    ⟪ξ, bifundamentalDoubletFirstRep.polarizedMomentMap k v w⟫ = ⟪bifundamentalDoubletFirstRep.quaternionMul (imaginaryUnits k) (bifundamentalDoubletFirstRep.infinitesimalAction ξ v), w⟫ := by
  rw [real_inner_comm, QuaternionicRepresentation.inner_polarizedMomentMap]

theorem defectPotentialLinearTerm_eq_inner (v w : RepresentationSpace) : defectPotentialLinearTerm v w = 4 * ⟪quarterPotentialGradient v, w⟫ := by
  simp only [defectPotentialLinearTerm, quarterPotentialGradient, inner_sub_left, sum_inner, inner_polarizedMomentMap, mul_sub, Finset.mul_sum]

theorem defectPotentialLinearTerm_eq_zero_of_defectPotential_eq_zero {v : RepresentationSpace} (h : defectPotential v = 0) (w : RepresentationSpace) : defectPotentialLinearTerm v w = 0 :=
  coeff_linear_eq_zero_of_forall_nonneg (a2 := defectPotentialQuadraticTerm v w) (a3 := defectPotentialCubicTerm v w) (a4 := defectPotentialQuarticTerm w) fun t => by
    have := defectPotential_nonneg (v + t • w); rw [defectPotential_add_smul, h] at this; linarith

theorem quarterPotentialGradient_eq_zero_of_defectPotential_eq_zero {v : RepresentationSpace} (h : defectPotential v = 0) : quarterPotentialGradient v = 0 := by
  have := defectPotentialLinearTerm_eq_zero_of_defectPotential_eq_zero h (quarterPotentialGradient v)
  rw [defectPotentialLinearTerm_eq_inner] at this
  have : ⟪quarterPotentialGradient v, quarterPotentialGradient v⟫ = 0 := by linarith
  exact inner_self_eq_zero.mp this

theorem imaginaryUnits_zero_mul_self : imaginaryUnits 0 * imaginaryUnits 0 = -1 := by ext <;> simp [imaginaryUnits]

theorem quaternionMul_imaginaryUnits_zero_quaternionMul (x : RepresentationSpace) : bifundamentalDoubletFirstRep.quaternionMul (imaginaryUnits 0) (bifundamentalDoubletFirstRep.quaternionMul (imaginaryUnits 0) x) = -x := by
  rw [← ContinuousLinearMap.mul_apply, ← isQuaternionicUnitary_bifundamentalDoubletFirstRep.quaternionMul_mul, imaginaryUnits_zero_mul_self, map_neg, isQuaternionicUnitary_bifundamentalDoubletFirstRep.quaternionMul_one]; rfl

theorem momentMap_eq_zero_of_seedOrbitPolynomial_eq_zero {v : RepresentationSpace} (h : seedOrbitPolynomial v = 0) : doubletFirstDefect 1 3 v = 0 ∧ ‖v‖ ^ 2 = 3 ∧ bifundamentalDoubletFirstRep.momentMap v 1 = 0 ∧
    bifundamentalDoubletFirstRep.momentMap v 2 = 0 ∧ bifundamentalDoubletFirstRep.quaternionMul (imaginaryUnits 0) v + bifundamentalDoubletFirstRep.infinitesimalAction (InfinitesimalGaugeAlgebra.couplingScale firstRepCouplings (bifundamentalDoubletFirstRep.momentMap v 0)) v = 0 := by
  have hq := doubletFirstDefect_nonneg v
  rw [seedOrbitPolynomial] at h
  have h1 : doubletFirstDefect 1 3 v = 0 := by nlinarith [sq_nonneg (‖v‖ ^ 2 - 3), sq_nonneg ‖bifundamentalDoubletFirstRep.momentMap v 1‖, sq_nonneg ‖bifundamentalDoubletFirstRep.momentMap v 2‖]
  have h2 : (‖v‖ ^ 2 - 3) ^ 2 = 0 := by nlinarith [sq_nonneg (‖v‖ ^ 2 - 3), sq_nonneg ‖bifundamentalDoubletFirstRep.momentMap v 1‖, sq_nonneg ‖bifundamentalDoubletFirstRep.momentMap v 2‖]
  have h3 : ‖bifundamentalDoubletFirstRep.momentMap v 1‖ ^ 2 = 0 := by nlinarith [sq_nonneg (‖v‖ ^ 2 - 3), sq_nonneg ‖bifundamentalDoubletFirstRep.momentMap v 1‖, sq_nonneg ‖bifundamentalDoubletFirstRep.momentMap v 2‖]
  have h4 : ‖bifundamentalDoubletFirstRep.momentMap v 2‖ ^ 2 = 0 := by nlinarith [sq_nonneg (‖v‖ ^ 2 - 3), sq_nonneg ‖bifundamentalDoubletFirstRep.momentMap v 1‖, sq_nonneg ‖bifundamentalDoubletFirstRep.momentMap v 2‖]
  have hn : ‖v‖ ^ 2 = 3 := by nlinarith
  have m1 : bifundamentalDoubletFirstRep.momentMap v 1 = 0 := by simpa using h3
  have m2 : bifundamentalDoubletFirstRep.momentMap v 2 = 0 := by simpa using h4
  refine ⟨h1, hn, m1, m2, ?_⟩
  have hdef : defectPotential v = 0 := by rw [defectPotential_eq_doubletFirstDefect_add, h1, hn]; ring
  have hE := quarterPotentialGradient_eq_zero_of_defectPotential_eq_zero hdef
  simp only [quarterPotentialGradient, Fin.sum_univ_three, m1, m2, map_zero, ContinuousLinearMap.zero_apply,
    add_zero, sub_eq_zero] at hE
  have := congrArg (bifundamentalDoubletFirstRep.quaternionMul (imaginaryUnits 0)) hE
  rw [quaternionMul_imaginaryUnits_zero_quaternionMul] at this
  rw [← this]; abel

theorem unitSelfDualI_apply (k : Fin 3) : unitSelfDualI k = if k = 0 then 1 else 0 := by
  fin_cases k <;> simp [unitSelfDualI]

theorem distSeedOrbit_nonneg (v : RepresentationSpace) : 0 ≤ distSeedOrbit v := infDist_nonneg

theorem distSeedOrbit_eq_zero_of_seedOrbitPolynomial_eq_zero [Fact NearSeedOrbitOfAlmostParallel] {v : RepresentationSpace} (h : seedOrbitPolynomial v = 0) : distSeedOrbit v = 0 := by
  obtain ⟨hq, hn, m1, m2, h0⟩ := momentMap_eq_zero_of_seedOrbitPolynomial_eq_zero h
  refine le_antisymm (le_of_forall_pos_lt_add fun δ hδ => ?_) (distSeedOrbit_nonneg v)
  obtain ⟨η, hη, hP⟩ := (Fact.out : NearSeedOrbitOfAlmostParallel) δ hδ
  rw [zero_add]
  refine hP v (by rw [hq]; exact hη.le) (by rw [hn]; simpa using hη.le) fun k => ?_
  fin_cases k
  · simp only [unitSelfDualI_apply]; simp only [Fin.zero_eta, if_true, one_smul]
    change ‖bifundamentalDoubletFirstRep.quaternionMul (imaginaryUnits 0) v + bifundamentalDoubletFirstRep.infinitesimalAction (InfinitesimalGaugeAlgebra.couplingScale firstRepCouplings (bifundamentalDoubletFirstRep.momentMap v 0)) v‖ ≤ η
    rw [h0, norm_zero]; exact hη.le
  · simp [unitSelfDualI_apply, m1, hη.le]
  · simp [unitSelfDualI_apply, m2, hη.le]

theorem firstRepCouplings_ne_zero (i : GaugeFactor 2 2) : firstRepCouplings i ≠ 0 := by
  rcases i with a | b
  · fin_cases a <;> simp [firstRepCouplings, doubletCouplings]
  · fin_cases b <;> simp [firstRepCouplings, doubletCouplings]

theorem couplingScale_inv_couplingScale (x : InfinitesimalGaugeAlgebra 2 2) : InfinitesimalGaugeAlgebra.couplingScale firstRepCouplings⁻¹ (InfinitesimalGaugeAlgebra.couplingScale firstRepCouplings x) = x := by
  rw [InfinitesimalGaugeAlgebra.couplingScale_couplingScale]
  have : firstRepCouplings⁻¹ * firstRepCouplings = 1 := funext fun i => inv_mul_cancel₀ (firstRepCouplings_ne_zero i)
  rw [this, InfinitesimalGaugeAlgebra.couplingScale_one]

theorem norm_firstRepBasePointAtOne_sq : ‖firstRepBasePointAtOne‖ ^ 2 = 3 := (MonopoleEquations.QuaternionicRepresentationFacts.firstRepBasePointMomentProperties 1 (Or.inl rfl)).1

theorem couplingScale_momentMap_firstRepBasePointAtOne (k : Fin 3) : InfinitesimalGaugeAlgebra.couplingScale firstRepCouplings (bifundamentalDoubletFirstRep.momentMap firstRepBasePointAtOne k) = if k = 0 then diagonalImagUnit else 0 :=
  (MonopoleEquations.QuaternionicRepresentationFacts.firstRepBasePointMomentProperties 1 (Or.inl rfl)).2.1 1 3 k

theorem doubletFirstDefect_firstRepBasePointAtOne : doubletFirstDefect 1 3 firstRepBasePointAtOne = 0 := (MonopoleEquations.QuaternionicRepresentationFacts.firstRepBasePointMomentProperties 1 (Or.inl rfl)).2.2.1 1 3

theorem momentMap_firstRepBasePointAtOne_one_two_eq_zero : bifundamentalDoubletFirstRep.momentMap firstRepBasePointAtOne 1 = 0 ∧ bifundamentalDoubletFirstRep.momentMap firstRepBasePointAtOne 2 = 0 := by
  constructor
  · have := congrArg (InfinitesimalGaugeAlgebra.couplingScale firstRepCouplings⁻¹) (couplingScale_momentMap_firstRepBasePointAtOne 1); rw [couplingScale_inv_couplingScale] at this; simpa using this
  · have := congrArg (InfinitesimalGaugeAlgebra.couplingScale firstRepCouplings⁻¹) (couplingScale_momentMap_firstRepBasePointAtOne 2); rw [couplingScale_inv_couplingScale] at this; simpa using this

theorem defectPotential_firstRepBasePointAtOne : defectPotential firstRepBasePointAtOne = 0 := by rw [defectPotential_eq_doubletFirstDefect_add, doubletFirstDefect_firstRepBasePointAtOne, norm_firstRepBasePointAtOne_sq]; ring

end MonopoleEquations.DefectPotentialExpansion
