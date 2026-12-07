import MonopoleEquations.BubblingCompactness.FieldStrengthCurvatureWeights
open scoped ContDiff Topology RealInnerProductSpace Quaternion
open Set
noncomputable section
namespace MonopoleEquations
namespace SpinorFieldWeight

theorem quaternionBasis_mul_star_self (i : Fin 4) : quaternionBasis i * star (quaternionBasis i) = 1 := by
  fin_cases i <;> ext <;> simp [quaternionBasis]

theorem quaternionBasis_mul_star_antisymm (i j : Fin 4) (h : i ≠ j) : quaternionBasis j * star (quaternionBasis i) = -(quaternionBasis i * star (quaternionBasis j)) := by
  fin_cases i <;> fin_cases j <;> (try simp at h) <;> ext <;> simp [quaternionBasis]

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def basisMulStarBasis (P : QuaternionicRepresentation r s V) (j i : Fin 4) : V →L[ℝ] V := P.quaternionMul (quaternionBasis j * star (quaternionBasis i))

theorem basisMulStarBasis_self {P : QuaternionicRepresentation r s V} (hP : P.IsQuaternionicUnitary) (i : Fin 4) : basisMulStarBasis P i i = 1 := by
  simp [basisMulStarBasis, quaternionBasis_mul_star_self, hP.quaternionMul_one]

theorem basisMulStarBasis_antisymm (P : QuaternionicRepresentation r s V) {i j : Fin 4} (h : i ≠ j) : basisMulStarBasis P j i = -basisMulStarBasis P i j := by
  simp [basisMulStarBasis, quaternionBasis_mul_star_antisymm i j h]

theorem adjointSymbol_symbol {P : QuaternionicRepresentation r s V} (hP : P.IsQuaternionicUnitary) (j i : Fin 4) (v : V) :
    P.adjointSymbol j (P.symbol i v) = basisMulStarBasis P j i v := by
  rw [basisMulStarBasis, hP.quaternionMul_mul]; rfl

theorem sum_basisMulStarBasis_eq {P : QuaternionicRepresentation r s V} (hP : P.IsQuaternionicUnitary) (M : Fin 4 → Fin 4 → V) :
    ∑ j, ∑ i, basisMulStarBasis P j i (M j i) =
      ∑ i, M i i + (1 / 2 : ℝ) • ∑ j, ∑ i, basisMulStarBasis P j i (M j i - M i j) := by
  have h1 : ∑ j, ∑ i, basisMulStarBasis P j i (M j i - M i j) =
      ∑ j, ∑ i, basisMulStarBasis P j i (M j i) - ∑ j, ∑ i, basisMulStarBasis P i j (M j i) := by
    simp only [map_sub, Finset.sum_sub_distrib]
    congr 1
    exact Finset.sum_comm
  have h2 : ∀ j i, basisMulStarBasis P i j (M j i) = -basisMulStarBasis P j i (M j i) + if i = j then (2 : ℝ) • M j i else 0 := by
    intro j i
    by_cases h : i = j
    · subst h; simp [basisMulStarBasis_self hP]; module
    · simp [h, basisMulStarBasis_antisymm P (Ne.symm h)]
  simp only [h2, Finset.sum_add_distrib, Finset.sum_neg_distrib] at h1
  rw [h1]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true, ← Finset.smul_sum]
  module

section
variable (P : QuaternionicRepresentation r s V) (e : Frame) (A : GaugePotential r s) (Φ : RealFourSpace → V)

def gaugeCovariantDeriv (i : Fin 4) : RealFourSpace → V := covariantDerivAlong e (P.gaugeConnection A) i Φ
def spinConnectionTerm (i : Fin 4) : RealFourSpace → V := fun y => P.quaternionMul (e.selfDualConnectionForm y i) (Φ y)
def covariantDerivCommutator (j i : Fin 4) (x : RealFourSpace) : V :=
  P.infinitesimalAction (fieldStrength e A x j i) (Φ x) + ∑ k, e.structureCoeff j i k x • gaugeCovariantDeriv P e A Φ k x

theorem covariantDerivAlong_positiveSpinorConnection (i : Fin 4) (y : RealFourSpace) :
    covariantDerivAlong e (P.positiveSpinorConnection e A) i Φ y = gaugeCovariantDeriv P e A Φ i y + spinConnectionTerm P e Φ i y := by
  simp only [covariantDerivAlong, gaugeCovariantDeriv, spinConnectionTerm, QuaternionicRepresentation.positiveSpinorConnection, QuaternionicRepresentation.gaugeConnection, ContinuousLinearMap.add_apply]; abel

theorem chiralOperator_eq_sum : P.chiralOperator e A Φ = fun y => ∑ i, P.symbol i (gaugeCovariantDeriv P e A Φ i y + spinConnectionTerm P e Φ i y) := by
  funext y; simp only [QuaternionicRepresentation.chiralOperator, covariantFirstOrderOperator, covariantDerivAlong_positiveSpinorConnection]

theorem chiralOperatorAdjoint_apply (Ψ : RealFourSpace → V) (x : RealFourSpace) : P.chiralOperatorAdjoint e A Ψ x =
    -∑ j, P.adjointSymbol j (covariantDerivAlong e (P.gaugeConnection A) j Ψ x + P.quaternionMul (e.antiSelfDualConnectionForm x j) (Ψ x)) := by
  simp only [QuaternionicRepresentation.chiralOperatorAdjoint, covariantFirstOrderOperator, Pi.neg_apply, covariantDerivAlong, QuaternionicRepresentation.negativeSpinorConnection, QuaternionicRepresentation.gaugeConnection,
    ContinuousLinearMap.add_apply]
  congr 1; refine Finset.sum_congr rfl fun j _ => ?_; congr 1; abel

variable {P e A Φ}

theorem contDiffOn_gaugeCovariantDeriv {U : Set RealFourSpace} (he : e.IsSmoothOn U) (hA : ContDiffOn ℝ ∞ A U)
    (hΦ : ContDiffOn ℝ ∞ Φ U) (i : Fin 4) : ContDiffOn ℝ ∞ (gaugeCovariantDeriv P e A Φ i) U :=
  contDiffOn_covariantDerivAlong_of_contDiffOn he (contDiffOn_gaugeConnection_of_contDiffOn P hA) i hΦ

theorem contDiffOn_spinConnectionTerm {U : Set RealFourSpace} (he : e.IsSmoothOn U) (hΦ : ContDiffOn ℝ ∞ Φ U) (i : Fin 4) :
    ContDiffOn ℝ ∞ (spinConnectionTerm P e Φ i) U :=
  (P.quaternionMul.contDiff.comp_contDiffOn (contDiffOn_selfDualConnectionForm he i)).clm_apply hΦ

theorem sumCovariantDerivSq_eq (hP : P.IsQuaternionicUnitary) (hL : P.BracketIdentities) (hcommId : CovariantDerivCommutatorIdentities) {U : Set RealFourSpace} (he : e.IsSmoothOn U)
    (hA : ContDiffOn ℝ ∞ A U) (hΦ : ContDiffOn ℝ ∞ Φ U) {x : RealFourSpace} (hx : x ∈ U) :
    sumCovariantDerivSq e (P.gaugeConnection A) Φ x = -P.chiralOperatorAdjoint e A (P.chiralOperator e A Φ) x -
      ∑ j, ∑ i, basisMulStarBasis P j i (covariantDerivAlong e (P.gaugeConnection A) j (spinConnectionTerm P e Φ i) x) -
      ∑ j, P.adjointSymbol j (P.quaternionMul (e.antiSelfDualConnectionForm x j) (P.chiralOperator e A Φ x)) -
      (1 / 2 : ℝ) • ∑ j, ∑ i, basisMulStarBasis P j i (covariantDerivCommutator P e A Φ j i x) := by
  have dN : ∀ i, DifferentiableAt ℝ (gaugeCovariantDeriv P e A Φ i) x :=
    fun i => differentiableAt_of_contDiffOn he.isOpen (contDiffOn_gaugeCovariantDeriv he hA hΦ i) hx
  have dX : ∀ i, DifferentiableAt ℝ (spinConnectionTerm P e Φ i) x :=
    fun i => differentiableAt_of_contDiffOn he.isOpen (contDiffOn_spinConnectionTerm he hΦ i) hx
  have hcomm : ∀ i j, P.symbol i ∘L P.gaugeConnection A x j = P.gaugeConnection A x j ∘L P.symbol i :=
    fun i j => (hL.infinitesimalAction_commute_quaternionMul _ _).symm
  have s4 : ∀ j, covariantDerivAlong e (P.gaugeConnection A) j (P.chiralOperator e A Φ) x = ∑ i, P.symbol i
      (covariantDerivAlong e (P.gaugeConnection A) j (gaugeCovariantDeriv P e A Φ i) x + covariantDerivAlong e (P.gaugeConnection A) j (spinConnectionTerm P e Φ i) x) := by
    intro j
    rw [chiralOperator_eq_sum, covariantDerivAlong_sum_of_differentiableAt (f := fun i y => P.symbol i (gaugeCovariantDeriv P e A Φ i y + spinConnectionTerm P e Φ i y)) Finset.univ j
      (fun i _ => (P.symbol i).differentiableAt.comp x ((dN i).add (dX i)))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [covariantDerivAlong_map_of_comm (f := fun y => gaugeCovariantDeriv P e A Φ i y + spinConnectionTerm P e Φ i y) j (P.symbol i) (hcomm i j)
      ((dN i).add (dX i)), covariantDerivAlong_add j (dN i) (dX i)]
  have s5 : ∀ j i, covariantDerivAlong e (P.gaugeConnection A) j (gaugeCovariantDeriv P e A Φ i) x - covariantDerivAlong e (P.gaugeConnection A) i (gaugeCovariantDeriv P e A Φ j) x
      = covariantDerivCommutator P e A Φ j i x := by
    intro j i
    have h := (hcommId V e U (P.gaugeConnection A) Φ he (contDiffOn_gaugeConnection_of_contDiffOn P hA) hΦ).2.1 x hx j i
    rw [curvature_gaugeConnection P hL he hA hx] at h
    exact h
  have key : P.chiralOperatorAdjoint e A (P.chiralOperator e A Φ) x =
      -(∑ j, ∑ i, basisMulStarBasis P j i (covariantDerivAlong e (P.gaugeConnection A) j (gaugeCovariantDeriv P e A Φ i) x) +
        ∑ j, ∑ i, basisMulStarBasis P j i (covariantDerivAlong e (P.gaugeConnection A) j (spinConnectionTerm P e Φ i) x) +
        ∑ j, P.adjointSymbol j (P.quaternionMul (e.antiSelfDualConnectionForm x j) (P.chiralOperator e A Φ x))) := by
    rw [chiralOperatorAdjoint_apply]
    simp only [s4, map_sum, map_add, adjointSymbol_symbol hP, Finset.sum_add_distrib]
  have q := sum_basisMulStarBasis_eq hP (fun j i => covariantDerivAlong e (P.gaugeConnection A) j (gaugeCovariantDeriv P e A Φ i) x)
  simp only [s5] at q
  have hlap : sumCovariantDerivSq e (P.gaugeConnection A) Φ x = ∑ i, covariantDerivAlong e (P.gaugeConnection A) i (gaugeCovariantDeriv P e A Φ i) x := rfl
  rw [hlap, key, q]
  abel
end

end SpinorFieldWeight
end MonopoleEquations
