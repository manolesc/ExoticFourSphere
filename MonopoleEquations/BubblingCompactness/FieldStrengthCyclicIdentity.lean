import MonopoleEquations.BubblingCompactness.StructureCoefficientDerivatives
import MonopoleEquations.BubblingCompactness.FieldStrengthJet
open scoped ContDiff Topology RealInnerProductSpace
noncomputable section
namespace MonopoleEquations
namespace FieldStrengthJetIdentity

theorem eq_of_finrank_zero_space (v w : EuclideanSpace ℝ (Fin 0)) : v = w := by ext i; exact i.elim0

def zeroRepresentation (r s : ℕ) : QuaternionicRepresentation r s (EuclideanSpace ℝ (Fin 0)) := ⟨0, fun _ => 0⟩

theorem zeroRepresentation_isQuaternionicUnitary (r s : ℕ) : (zeroRepresentation r s).IsQuaternionicUnitary where
  quaternionMul_one := ContinuousLinearMap.ext fun _ => eq_of_finrank_zero_space _ _
  quaternionMul_mul := fun _ _ => ContinuousLinearMap.ext fun _ => eq_of_finrank_zero_space _ _
  inner_quaternionMul_left := fun _ _ _ => by simp [zeroRepresentation]
  contDiff_groupAction := contDiff_const
  groupAction_one := ContinuousLinearMap.ext fun _ => eq_of_finrank_zero_space _ _
  groupAction_mul := fun _ _ => ContinuousLinearMap.ext fun _ => eq_of_finrank_zero_space _ _
  inner_groupAction_left := fun _ _ _ => by simp [zeroRepresentation]
  groupAction_commute_quaternionMul := fun _ _ => ContinuousLinearMap.ext fun _ => eq_of_finrank_zero_space _ _

theorem bracket_eq_neg_bracket [Fact RepresentationBracketIdentities] {r s : ℕ} (ξ η : InfinitesimalGaugeAlgebra r s) : InfinitesimalGaugeAlgebra.bracket ξ η = -InfinitesimalGaugeAlgebra.bracket η ξ :=
  ((Fact.out : RepresentationBracketIdentities) r s _ (zeroRepresentation r s) (zeroRepresentation_isQuaternionicUnitary r s)).bracket_anticomm ξ η

theorem bracket_cyclic_sum_eq_zero [Fact RepresentationBracketIdentities] {r s : ℕ} (ξ η ζ : InfinitesimalGaugeAlgebra r s) :
    InfinitesimalGaugeAlgebra.bracket ξ (InfinitesimalGaugeAlgebra.bracket η ζ) + InfinitesimalGaugeAlgebra.bracket η (InfinitesimalGaugeAlgebra.bracket ζ ξ) + InfinitesimalGaugeAlgebra.bracket ζ (InfinitesimalGaugeAlgebra.bracket ξ η) = 0 := by
  have h := congrArg (fun f => f ζ)
    (((Fact.out : RepresentationBracketIdentities) r s _ (zeroRepresentation r s) (zeroRepresentation_isQuaternionicUnitary r s)).bracket_bracket ξ η)
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.mul_apply] at h
  rw [bracket_eq_neg_bracket (InfinitesimalGaugeAlgebra.bracket ξ η) ζ, bracket_eq_neg_bracket ξ ζ, map_neg] at h
  calc _ = (InfinitesimalGaugeAlgebra.bracket ξ (InfinitesimalGaugeAlgebra.bracket η ζ) - -InfinitesimalGaugeAlgebra.bracket η (InfinitesimalGaugeAlgebra.bracket ζ ξ)) + InfinitesimalGaugeAlgebra.bracket ζ (InfinitesimalGaugeAlgebra.bracket ξ η) := by abel
    _ = 0 := by rw [← h]; abel

variable {r s : ℕ} {e : Frame} {U : Set RealFourSpace} {A : GaugePotential r s} {x : RealFourSpace}

theorem directionalDeriv_fieldStrength_eq_derivFieldStrengthOfJet (he : e.IsSmoothOn U) (hA : ContDiffOn ℝ ∞ A U) (hx : x ∈ U) (p q r' : Fin 4) :
    e.directionalDeriv p (fun y => fieldStrength e A y q r') x =
      derivFieldStrengthOfJet InfinitesimalGaugeAlgebra.bracket (fun m => A x m) (fun p q => e.directionalDeriv p (fun y => A y q) x)
        (fun p q r' => e.directionalDeriv p (e.directionalDeriv q (fun y => A y r')) x) (fun p q m => e.structureCoeff p q m x)
        (fun p q r' m => e.directionalDeriv p (e.structureCoeff q r' m) x) p q r' := by
  have hU := he.isOpen
  have hAk : ∀ q, ContDiffOn ℝ ∞ (fun y => A y q) U := fun q =>
    (piLpProj (InfinitesimalGaugeAlgebra r s) q).contDiff.comp_contDiffOn hA
  have Dd : ∀ q r', DifferentiableAt ℝ (e.directionalDeriv q (fun z => A z r')) x := fun q r' =>
    differentiableAt_of_contDiffOn_of_isOpen hU (contDiffOn_directionalDeriv he q (hAk r')) hx
  have DA : ∀ q, DifferentiableAt ℝ (fun z => A z q) x := fun q => differentiableAt_of_contDiffOn_of_isOpen hU (hAk q) hx
  have Dc : ∀ q r' m, DifferentiableAt ℝ (e.structureCoeff q r' m) x := fun q r' m => differentiableAt_of_contDiffOn_of_isOpen hU (contDiffOn_structureCoeff he q r' m) hx
  have Dbr : DifferentiableAt ℝ (fun y => InfinitesimalGaugeAlgebra.bracket (A y q) (A y r')) x :=
    differentiableAt_of_contDiffOn_of_isOpen hU ((InfinitesimalGaugeAlgebra.bracket.contDiff.comp_contDiffOn (hAk q)).clm_apply (hAk r')) hx
  have Dsum : DifferentiableAt ℝ (fun y => ∑ m, e.structureCoeff q r' m y • A y m) x :=
    differentiableAt_of_contDiffOn_of_isOpen hU (ContDiffOn.sum (f := fun m y => e.structureCoeff q r' m y • A y m)
      fun m _ => (contDiffOn_structureCoeff he q r' m).smul (hAk m)) hx
  have hfun : (fun y => fieldStrength e A y q r') = fun y =>
      (e.directionalDeriv q (fun z => A z r') y - e.directionalDeriv r' (fun z => A z q) y + InfinitesimalGaugeAlgebra.bracket (A y q) (A y r')) -
        ∑ m, e.structureCoeff q r' m y • A y m := rfl
  have D1 : DifferentiableAt ℝ
      (fun y => e.directionalDeriv q (fun z => A z r') y - e.directionalDeriv r' (fun z => A z q) y) x := (Dd q r').sub (Dd r' q)
  have D2 : DifferentiableAt ℝ (fun y => e.directionalDeriv q (fun z => A z r') y - e.directionalDeriv r' (fun z => A z q) y +
      InfinitesimalGaugeAlgebra.bracket (A y q) (A y r')) x := D1.add Dbr
  rw [hfun, directionalDeriv_sub p D2 Dsum, directionalDeriv_add p D1 Dbr, directionalDeriv_sub p (Dd q r') (Dd r' q), directionalDeriv_bilinear InfinitesimalGaugeAlgebra.bracket p (DA q) (DA r'),
    directionalDeriv_sum (f := fun m y => e.structureCoeff q r' m y • A y m) p (fun m => (Dc q r' m).smul (DA m)),
    Finset.sum_congr rfl fun m _ => directionalDeriv_smul p (Dc q r' m) (DA m)]
  simp only [derivFieldStrengthOfJet, Finset.sum_add_distrib]
  abel

theorem cyclic_covariantDerivAlong_fieldStrength_eq_sum [Fact CovariantDerivCommutatorIdentities] [Fact RepresentationBracketIdentities] (he : e.IsSmoothOn U) (hA : ContDiffOn ℝ ∞ A U)
    (hx : x ∈ U) (i j k : Fin 4) :
    covariantDerivAlong e (adjointConnection A) i (fun y => fieldStrength e A y j k) x + covariantDerivAlong e (adjointConnection A) j (fun y => fieldStrength e A y k i) x +
      covariantDerivAlong e (adjointConnection A) k (fun y => fieldStrength e A y i j) x =
    ∑ m, (e.structureCoeff i j m x • fieldStrength e A x m k + e.structureCoeff j k m x • fieldStrength e A x m i +
      e.structureCoeff k i m x • fieldStrength e A x m j) := by
  have hAk : ∀ q, ContDiffOn ℝ ∞ (fun y => A y q) U := fun q =>
    (piLpProj (InfinitesimalGaugeAlgebra r s) q).contDiff.comp_contDiffOn hA
  have key := cyclic_derivFieldStrengthOfJet_eq_sum_of_bracket InfinitesimalGaugeAlgebra.bracket bracket_eq_neg_bracket bracket_cyclic_sum_eq_zero (fun m => A x m) (fun p q => e.directionalDeriv p (fun y => A y q) x)
    (fun p q r' => e.directionalDeriv p (e.directionalDeriv q (fun y => A y r')) x) (fun p q m => e.structureCoeff p q m x)
    (fun p q r' m => e.directionalDeriv p (e.structureCoeff q r' m) x) i j k
    (fun p q r' => directionalDeriv_sub_directionalDeriv_eq_sum he (hAk r') hx p q) (fun l => cyclic_directionalDeriv_structureCoeff_eq_sum he hx i j k l)
  simp only [covariantDerivAlong, adjointConnection, directionalDeriv_fieldStrength_eq_derivFieldStrengthOfJet he hA hx]
  exact key

end FieldStrengthJetIdentity

theorem fieldStrengthCyclicIdentity_holds [Fact CovariantDerivCommutatorIdentities] [Fact RepresentationBracketIdentities] : FieldStrengthCyclicIdentity :=
  fun _ _ _ _ _ he hA _ hx i j k => FieldStrengthJetIdentity.cyclic_covariantDerivAlong_fieldStrength_eq_sum he hA hx i j k

instance instFactFieldStrengthCyclicIdentity [Fact CovariantDerivCommutatorIdentities] [Fact RepresentationBracketIdentities] : Fact FieldStrengthCyclicIdentity :=
  ⟨fieldStrengthCyclicIdentity_holds⟩

end MonopoleEquations
