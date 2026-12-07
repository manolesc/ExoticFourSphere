import MonopoleEquations.GaugeRepresentations.FactorConjugationAutomorphism
import MonopoleEquations.GaugeRepresentations.WeightedMomentMapNormSq
open scoped Quaternion RealInnerProductSpace ContDiff
noncomputable section
namespace MonopoleEquations.ConjugateFactorLift
variable {r s : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem infinitesimalAction_comm_of_groupAction_comm (P : QuaternionicRepresentation r s V) (hP : P.IsQuaternionicUnitary) (b : Fin s) (c : V →L[ℝ] V)
    (hact : ∀ g, c * P.groupAction g = P.groupAction (GaugeAmbientAlgebra.conjFactor b g) * c) (ξ : InfinitesimalGaugeAlgebra r s) :
    c * P.infinitesimalAction ξ = P.infinitesimalAction (InfinitesimalGaugeAlgebra.conjFactorDifferential b ξ) * c := by
  have hd : DifferentiableAt ℝ P.groupAction 1 := (hP.contDiff_groupAction.differentiable (by simp)).differentiableAt
  have hD : HasFDerivAt P.groupAction (fderiv ℝ P.groupAction 1) 1 := hd.hasFDerivAt
  let Lc : (V →L[ℝ] V) →L[ℝ] (V →L[ℝ] V) := ContinuousLinearMap.mul ℝ (V →L[ℝ] V) c
  let Rc : (V →L[ℝ] V) →L[ℝ] (V →L[ℝ] V) := (ContinuousLinearMap.mul ℝ (V →L[ℝ] V)).flip c
  have h1 : HasFDerivAt (fun g => c * P.groupAction g) (Lc ∘L fderiv ℝ P.groupAction 1) 1 := Lc.hasFDerivAt.comp 1 hD
  have hD' : HasFDerivAt P.groupAction (fderiv ℝ P.groupAction 1) (conjFactorCLM b 1) := by rw [conjFactorCLM_apply, conjFactor_one]; exact hD
  have h2 : HasFDerivAt (fun g => P.groupAction (GaugeAmbientAlgebra.conjFactor b g) * c) (Rc ∘L (fderiv ℝ P.groupAction 1 ∘L conjFactorCLM b)) 1 :=
    Rc.hasFDerivAt.comp 1 (hD'.comp 1 (conjFactorCLM b).hasFDerivAt)
  have heq : (fun g => c * P.groupAction g) = fun g => P.groupAction (GaugeAmbientAlgebra.conjFactor b g) * c := funext hact
  rw [heq] at h1
  have := congrArg (fun L => L (InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ)) (h1.unique h2)
  simp only [ContinuousLinearMap.comp_apply, conjFactorCLM_apply] at this
  simpa [QuaternionicRepresentation.infinitesimalAction, toGaugeAlgebra_conjFactorDifferential, Lc, Rc] using this

theorem polarizedMomentMap_conj_of_comm (P : QuaternionicRepresentation r s V) (b : Fin s) (c : V →L[ℝ] V)
    (hinv : c * c = 1) (hsymm : ∀ v w, ⟪c v, w⟫ = ⟪v, c w⟫) (hq : ∀ a, c * P.quaternionMul a = P.quaternionMul a * c)
    (hrho : ∀ ξ, c * P.infinitesimalAction ξ = P.infinitesimalAction (InfinitesimalGaugeAlgebra.conjFactorDifferential b ξ) * c) (a : Fin 3) (v w : V) :
    P.polarizedMomentMap a (c v) (c w) = InfinitesimalGaugeAlgebra.conjFactorDifferential b (P.polarizedMomentMap a v w) := by
  refine ext_inner_right ℝ fun ξ => ?_
  have h1 : P.infinitesimalAction ξ (c v) = c (P.infinitesimalAction (InfinitesimalGaugeAlgebra.conjFactorDifferential b ξ) v) := by
    have := congrArg (fun L => L v) (hrho (InfinitesimalGaugeAlgebra.conjFactorDifferential b ξ))
    simp only [conjFactorDifferential_conjFactorDifferential] at this
    exact this.symm
  have h2 : P.quaternionMul (imaginaryUnits a) (c (P.infinitesimalAction (InfinitesimalGaugeAlgebra.conjFactorDifferential b ξ) v)) = c (P.quaternionMul (imaginaryUnits a) (P.infinitesimalAction (InfinitesimalGaugeAlgebra.conjFactorDifferential b ξ) v)) := by
    exact (ContinuousLinearMap.ext_iff.1 (hq (imaginaryUnits a)) _).symm
  have hcc : ∀ x, c (c x) = x := fun x => by
    simpa using congrArg (fun L => L x) hinv
  rw [QuaternionicRepresentation.inner_polarizedMomentMap, h1, h2, hsymm, hcc, ← QuaternionicRepresentation.inner_polarizedMomentMap]
  rw [← inner_conjFactorDifferential b (InfinitesimalGaugeAlgebra.conjFactorDifferential b (P.polarizedMomentMap a v w)) ξ, conjFactorDifferential_conjFactorDifferential]

theorem isConjFactorLift_of (P : QuaternionicRepresentation r s V) (hP : P.IsQuaternionicUnitary) (b : Fin s) (c : V →L[ℝ] V)
    (hinv : c * c = 1) (hsymm : ∀ v w, ⟪c v, w⟫ = ⟪v, c w⟫) (hq : ∀ a, c * P.quaternionMul a = P.quaternionMul a * c)
    (hact : ∀ g, c * P.groupAction g = P.groupAction (GaugeAmbientAlgebra.conjFactor b g) * c) : P.IsConjFactorLift b c :=
  have hrho := infinitesimalAction_comm_of_groupAction_comm P hP b c hact
  ⟨hinv, hsymm, hq, hact, hrho, polarizedMomentMap_conj_of_comm P b c hinv hsymm hq hrho⟩

section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def realDiagonalMatrix (σ : ι → ℝ) : ι → ι → ℍ := fun i j => if i = j then ((σ i : ℝ) : ℍ) else 0

theorem rightMatrixAction_apply (M : ι → ι → ℍ) (v : QuaternionInnerProductSpace ι) (i : ι) : QuaternionInnerProductSpace.rightMatrixAction M v i = ∑ j, v j * M i j := rfl
theorem leftMul_apply (a : ℍ) (v : QuaternionInnerProductSpace ι) (i : ι) : QuaternionInnerProductSpace.leftMul a v i = a * v i := rfl

theorem rightMatrixAction_realDiagonalMatrix_apply (σ : ι → ℝ) (v : QuaternionInnerProductSpace ι) (i : ι) : QuaternionInnerProductSpace.rightMatrixAction (realDiagonalMatrix σ) v i = σ i • v i := by
  rw [rightMatrixAction_apply]
  simp only [realDiagonalMatrix, mul_ite, mul_zero]
  rw [Finset.sum_ite_eq]
  simp [Quaternion.mul_coe_eq_smul]

theorem isConjFactorLift_ofMatrix (M : GaugeAmbientAlgebra r s → ι → ι → ℍ) (b : Fin s) (σ : ι → ℝ) (hσ : ∀ i, σ i * σ i = 1)
    (hP : (QuaternionicRepresentation.ofMatrix M).IsQuaternionicUnitary) (hM : ∀ g i j, M (GaugeAmbientAlgebra.conjFactor b g) i j = (σ i * σ j) • M g i j) :
    (QuaternionicRepresentation.ofMatrix M).IsConjFactorLift b (QuaternionInnerProductSpace.rightMatrixAction (realDiagonalMatrix σ)) := by
  refine isConjFactorLift_of _ hP b _ ?_ ?_ ?_ ?_
  · ext1 v; ext1 i
    show QuaternionInnerProductSpace.rightMatrixAction (realDiagonalMatrix σ) (QuaternionInnerProductSpace.rightMatrixAction (realDiagonalMatrix σ) v) i = v i
    rw [rightMatrixAction_realDiagonalMatrix_apply, rightMatrixAction_realDiagonalMatrix_apply, smul_smul, hσ, one_smul]
  · intro v w
    simp only [PiLp.inner_apply, rightMatrixAction_realDiagonalMatrix_apply, real_inner_smul_left, real_inner_smul_right]
  · intro a; ext1 v; ext1 i
    show QuaternionInnerProductSpace.rightMatrixAction (realDiagonalMatrix σ) (QuaternionInnerProductSpace.leftMul a v) i = QuaternionInnerProductSpace.leftMul a (QuaternionInnerProductSpace.rightMatrixAction (realDiagonalMatrix σ) v) i
    rw [rightMatrixAction_realDiagonalMatrix_apply, leftMul_apply, leftMul_apply, rightMatrixAction_realDiagonalMatrix_apply, mul_smul_comm]
  · intro g; ext1 v; ext1 i
    show QuaternionInnerProductSpace.rightMatrixAction (realDiagonalMatrix σ) (QuaternionInnerProductSpace.rightMatrixAction (M g) v) i = QuaternionInnerProductSpace.rightMatrixAction (M (GaugeAmbientAlgebra.conjFactor b g)) (QuaternionInnerProductSpace.rightMatrixAction (realDiagonalMatrix σ) v) i
    rw [rightMatrixAction_realDiagonalMatrix_apply, rightMatrixAction_apply, rightMatrixAction_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [rightMatrixAction_realDiagonalMatrix_apply, hM, smul_mul_assoc, mul_smul_comm, smul_smul]
    congr 1
    linear_combination (-σ i) * hσ j

end

def finTwoSign (a : Fin 2) : ℝ := if a = 0 then 1 else -1
def bifundamentalIndexSign (i : BifundamentalIndex) : ℝ := finTwoSign i.1
def sumBifundamentalIndexSign {κ : Type} : BifundamentalIndex ⊕ κ → ℝ := Sum.elim bifundamentalIndexSign fun _ => 1

theorem finTwoSign_mul_self (a : Fin 2) : finTwoSign a * finTwoSign a = 1 := by unfold finTwoSign; split_ifs <;> norm_num
theorem sumBifundamentalIndexSign_mul_self {κ : Type} (i : BifundamentalIndex ⊕ κ) : sumBifundamentalIndexSign i * sumBifundamentalIndexSign i = 1 := by
  rcases i with i | i
  · exact finTwoSign_mul_self i.1
  · simp [sumBifundamentalIndexSign]

theorem bifundamentalConjSign_eq_realDiagonalMatrix : bifundamentalConjSign = realDiagonalMatrix bifundamentalIndexSign := by
  funext i j; unfold bifundamentalConjSign realDiagonalMatrix bifundamentalIndexSign finTwoSign; split_ifs <;> simp

theorem blockDiagonal_bifundamentalConjSign_one_eq {κ : Type} [Fintype κ] [DecidableEq κ] :
    blockDiagonal bifundamentalConjSign (fun a b : κ => if a = b then (1 : ℍ) else 0) = realDiagonalMatrix sumBifundamentalIndexSign := by
  funext i j
  rcases i with i | i <;> rcases j with j | j
  · show bifundamentalConjSign i j = _; rw [bifundamentalConjSign_eq_realDiagonalMatrix]; simp [realDiagonalMatrix, sumBifundamentalIndexSign]
  · simp [blockDiagonal, realDiagonalMatrix]
  · simp [blockDiagonal, realDiagonalMatrix]
  · show (if i = j then (1 : ℍ) else 0) = _; simp [realDiagonalMatrix, sumBifundamentalIndexSign]

theorem complexMulMatrix_star (z : ℂ) (a c : Fin 2) : complexMulMatrix (star z) a c = (finTwoSign a * finTwoSign c) * complexMulMatrix z a c := by
  fin_cases a <;> fin_cases c <;> simp [complexMulMatrix, finTwoSign]

theorem bifundamentalMatrix_star (g₁ g₂ : ℍ) (z : ℂ) (i j : BifundamentalIndex) :
    bifundamentalMatrix g₁ g₂ (star z) i j = (bifundamentalIndexSign i * bifundamentalIndexSign j) • bifundamentalMatrix g₁ g₂ z i j := by
  unfold bifundamentalMatrix; rw [complexMulMatrix_star, smul_smul]; unfold bifundamentalIndexSign; congr 1; ring

theorem conjFactor_zero_snd_zero {r s : ℕ} (g : GaugeAmbientAlgebra r (s + 1)) : (GaugeAmbientAlgebra.conjFactor 0 g).2 0 = star (g.2 0) := by
  rw [conjFactor_snd, if_pos rfl]
theorem conjFactor_zero_snd_one {r : ℕ} (g : GaugeAmbientAlgebra r 2) : (GaugeAmbientAlgebra.conjFactor 0 g).2 1 = g.2 1 := by
  rw [conjFactor_snd, if_neg (by decide)]

theorem blockDiagonal_bifundamentalMatrix_conjFactor_zero {κ : Type} (N : GaugeAmbientAlgebra r 2 → κ → κ → ℍ) (hN : ∀ g, N (GaugeAmbientAlgebra.conjFactor 0 g) = N g) (g : GaugeAmbientAlgebra r 2)
    (i j : BifundamentalIndex ⊕ κ) (f₁ f₂ : GaugeAmbientAlgebra r 2 → ℍ) (hf₁ : ∀ g, f₁ (GaugeAmbientAlgebra.conjFactor 0 g) = f₁ g)
    (hf₂ : ∀ g, f₂ (GaugeAmbientAlgebra.conjFactor 0 g) = f₂ g) :
    blockDiagonal (bifundamentalMatrix (f₁ (GaugeAmbientAlgebra.conjFactor 0 g)) (f₂ (GaugeAmbientAlgebra.conjFactor 0 g)) ((GaugeAmbientAlgebra.conjFactor 0 g).2 0)) (N (GaugeAmbientAlgebra.conjFactor 0 g)) i j =
      (sumBifundamentalIndexSign i * sumBifundamentalIndexSign j) • blockDiagonal (bifundamentalMatrix (f₁ g) (f₂ g) (g.2 0)) (N g) i j := by
  rw [hf₁, hf₂, hN, conjFactor_zero_snd_zero]
  rcases i with i | i <;> rcases j with j | j
  · exact bifundamentalMatrix_star _ _ _ i j
  · simp [blockDiagonal]
  · simp [blockDiagonal]
  · simp [blockDiagonal, sumBifundamentalIndexSign]

end MonopoleEquations.ConjugateFactorLift

namespace MonopoleEquations
open ConjugateFactorLift

theorem repsHaveConjFactorLift [Fact BifundamentalRepIsQuaternionicUnitary] [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary] [Fact BifundamentalDoubletSecondRepIsQuaternionicUnitary] [Fact BifundamentalTrifundamentalRepIsQuaternionicUnitary] : RepsHaveConjFactorLift := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold bifundamentalConj; rw [bifundamentalConjSign_eq_realDiagonalMatrix]
    refine isConjFactorLift_ofMatrix _ 0 bifundamentalIndexSign (fun i => finTwoSign_mul_self i.1) (Fact.out : BifundamentalRepIsQuaternionicUnitary) fun g i j => ?_
    rw [conjFactor_zero_snd_zero]; exact bifundamentalMatrix_star _ _ _ i j
  · unfold bifundamentalSumConj; rw [blockDiagonal_bifundamentalConjSign_one_eq]
    exact isConjFactorLift_ofMatrix _ 0 sumBifundamentalIndexSign sumBifundamentalIndexSign_mul_self (Fact.out : BifundamentalDoubletFirstRepIsQuaternionicUnitary) fun g i j =>
      blockDiagonal_bifundamentalMatrix_conjFactor_zero (fun g => doubletMatrix (g.1 0) (g.2 1)) (fun g => by rw [conjFactor_zero_snd_one]; rfl) g i j
        (fun g => g.1 0) (fun g => g.1 1) (fun _ => rfl) (fun _ => rfl)
  · unfold bifundamentalSumConj; rw [blockDiagonal_bifundamentalConjSign_one_eq]
    exact isConjFactorLift_ofMatrix _ 0 sumBifundamentalIndexSign sumBifundamentalIndexSign_mul_self (Fact.out : BifundamentalDoubletSecondRepIsQuaternionicUnitary) fun g i j =>
      blockDiagonal_bifundamentalMatrix_conjFactor_zero (fun g => doubletMatrix (g.1 1) (g.2 1)) (fun g => by rw [conjFactor_zero_snd_one]; rfl) g i j
        (fun g => g.1 0) (fun g => g.1 1) (fun _ => rfl) (fun _ => rfl)
  · unfold bifundamentalSumConj; rw [blockDiagonal_bifundamentalConjSign_one_eq]
    refine isConjFactorLift_ofMatrix _ 0 sumBifundamentalIndexSign sumBifundamentalIndexSign_mul_self (Fact.out : BifundamentalTrifundamentalRepIsQuaternionicUnitary) fun g i j => ?_
    show blockDiagonal (bifundamentalMatrix (g.1 0) (g.1 1) ((GaugeAmbientAlgebra.conjFactor 0 g).2 0)) (trifundamentalHalfMatrix (g.1 0) (g.1 1) (g.1 2)) i j = _
    rw [conjFactor_zero_snd_zero]
    rcases i with i | i <;> rcases j with j | j
    · exact bifundamentalMatrix_star _ _ _ i j
    · simp [blockDiagonal]
    · simp [blockDiagonal]
    · simp [blockDiagonal, sumBifundamentalIndexSign]

instance instFactRepsHaveConjFactorLift
    [Fact BifundamentalRepIsQuaternionicUnitary] [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary] [Fact BifundamentalDoubletSecondRepIsQuaternionicUnitary] [Fact BifundamentalTrifundamentalRepIsQuaternionicUnitary] : Fact RepsHaveConjFactorLift := ⟨repsHaveConjFactorLift⟩

end MonopoleEquations
