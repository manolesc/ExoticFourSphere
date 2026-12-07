import MonopoleEquations.ProductDecompositionDegree.ThreeSummandQuaternionicUnitary
open scoped Quaternion RealInnerProductSpace ContDiff
noncomputable section
namespace MonopoleEquations
namespace ThreeSummandRepresentation
open MomentMapComponents

theorem doubletTrifundamentalRep_momentMap_eq_sum (v : QuaternionInnerProductSpace (Fin 2 ⊕ Fin 4)) (k : Fin 3) (α : GaugeAlgebraBasisIndex 3 1) :
    doubletTrifundamentalRep.momentMap v k α = ∑ i, ⟪imaginaryUnits k * doubletTrifundamentalRep.infinitesimalAction (InfinitesimalGaugeAlgebra.basisVector α) v i, v i⟫ := momentMap_ofMatrix _ v k α

theorem doubletTrifundamentalRep_momentMap_components (v : QuaternionInnerProductSpace (Fin 2 ⊕ Fin 4)) (k : Fin 3) :
    (∀ j, doubletTrifundamentalRep.momentMap v k (.inl (0, j)) = doubletMomentSp (fun b => v (.inl b)) k j + trifundamentalMomentFirst (fun m => v (.inr m)) k j) ∧
    (∀ j, doubletTrifundamentalRep.momentMap v k (.inl (1, j)) = trifundamentalMomentSecond (fun m => v (.inr m)) k j) ∧
    (∀ j, doubletTrifundamentalRep.momentMap v k (.inl (2, j)) = trifundamentalMomentThird (fun m => v (.inr m)) k j) ∧
    doubletTrifundamentalRep.momentMap v k (.inr 0) = doubletMomentCircle (fun b => v (.inl b)) k := by
  have h1 := fun ξ v => (doubletTrifundamentalRep_infinitesimalAction_apply ξ v).1
  have h2 := fun ξ v => (doubletTrifundamentalRep_infinitesimalAction_apply ξ v).2
  refine ⟨fun j => ?_, fun j => ?_, fun j => ?_, ?_⟩ <;> rw [doubletTrifundamentalRep_momentMap_eq_sum, Fintype.sum_sum_type] <;>
    simp [h1, h2, spComponent_basisVector_inl, spComponent_basisVector_inr, basisVector_apply, inner_doubletAction_sp, inner_doubletAction_circle, sum_inner_trifundamentalAction_first, sum_inner_trifundamentalAction_second, sum_inner_trifundamentalAction_third]

def bifundamentalSingle (φ : ℍ) : BifundamentalIndex → ℍ := fun i => if i = (0, 0) then φ else 0

theorem bifundamentalMomentFirst_bifundamentalSingle (φ : ℍ) : bifundamentalMomentFirst (bifundamentalSingle φ) = quaternionMomentMatrix φ := by
  funext k j
  simp [bifundamentalMomentFirst, bifundamentalSingle, Fintype.sum_prod_type, Fin.sum_univ_succ, quaternionMomentMatrix]

theorem bifundamentalMomentSecond_bifundamentalSingle (φ : ℍ) : bifundamentalMomentSecond (bifundamentalSingle φ) = 0 := by
  funext k m
  simp [bifundamentalMomentSecond, bifundamentalSingle, Fin.sum_univ_succ]
  fin_cases m <;> simp [alternatingSymbolThree]

theorem bifundamentalMomentCircle_bifundamentalSingle (φ : ℍ) : bifundamentalMomentCircle (bifundamentalSingle φ) = 0 := by
  funext k
  simp [bifundamentalMomentCircle, bifundamentalSingle]

theorem normSqSum_bifundamentalSingle (φ : ℍ) : normSqSum (bifundamentalSingle φ) = ‖φ‖ ^ 2 := by
  simp [normSqSum, bifundamentalSingle, Fintype.sum_prod_type, Fin.sum_univ_succ]

theorem eq_zero_of_doubletTrifundamentalMoments_eq_zero (x : Fin 2 → ℍ) (A : Fin 4 → ℍ) (h1 : doubletMomentSp x + trifundamentalMomentFirst A = 0) (h2 : trifundamentalMomentSecond A = 0)
    (h3 : trifundamentalMomentThird A = 0) (h0 : doubletMomentCircle x = 0) : x = 0 ∧ A = 0 := by
  obtain ⟨φ, e, -, -, hm1, hn⟩ := QuaternionicRepresentationFacts.trifundamentalRankOneOfMomentZero A h2 h3
  have key := QuaternionicRepresentationFacts.bifundamentalDoubletFirstSumOfSquares (bifundamentalSingle φ) x
  have e1 : bifundamentalMomentFirst (bifundamentalSingle φ) + doubletMomentSp x = 0 := by rw [bifundamentalMomentFirst_bifundamentalSingle, ← hm1, add_comm]; exact h1
  rw [e1, bifundamentalMomentSecond_bifundamentalSingle, bifundamentalMomentCircle_bifundamentalSingle, h0] at key
  have hp := TrifundamentalRankOneReduction.doubletFirstSumOfSquares_nonneg (bifundamentalSingle φ) x
  simp only [TrifundamentalRankOneReduction.matrixEntriesSqSum_zero, TrifundamentalRankOneReduction.vectorEntriesSqSum_zero] at key
  obtain ⟨hR, hx⟩ := TrifundamentalRankOneReduction.normSqSum_eq_zero_of_sq_add_nonpos (R := bifundamentalSingle φ) (x := x) (by nlinarith)
  rw [normSqSum_bifundamentalSingle, ← hn] at hR
  exact ⟨TrifundamentalRankOneReduction.eq_zero_of_normSqSum_eq_zero x hx, TrifundamentalRankOneReduction.eq_zero_of_normSqSum_eq_zero A hR⟩

theorem doubletTrifundamentalRep_isProper : doubletTrifundamentalRep.IsProper := by
  intro v hv
  have e1 : doubletMomentSp (fun b => v (.inl b)) + trifundamentalMomentFirst (fun m => v (.inr m)) = 0 := by
    funext k j; have := (doubletTrifundamentalRep_momentMap_components v k).1 j; rw [hv k] at this; simpa using this.symm
  have e2 : trifundamentalMomentSecond (fun m => v (.inr m)) = 0 := by
    funext k j; have := (doubletTrifundamentalRep_momentMap_components v k).2.1 j; rw [hv k] at this; simpa using this.symm
  have e3 : trifundamentalMomentThird (fun m => v (.inr m)) = 0 := by
    funext k j; have := (doubletTrifundamentalRep_momentMap_components v k).2.2.1 j; rw [hv k] at this; simpa using this.symm
  have e0 : doubletMomentCircle (fun b => v (.inl b)) = 0 := by
    funext k; have := (doubletTrifundamentalRep_momentMap_components v k).2.2.2; rw [hv k] at this; simpa using this.symm
  obtain ⟨hx, hA⟩ := eq_zero_of_doubletTrifundamentalMoments_eq_zero _ _ e1 e2 e3 e0
  refine PiLp.ext fun i => ?_
  rcases i with i | m
  · simpa using congrFun hx i
  · simpa using congrFun hA m

end ThreeSummandRepresentation
end MonopoleEquations
