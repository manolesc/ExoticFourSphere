import Mathlib
import MonopoleEquations.ThickenedFiniteIndexSystems.FiniteIndexRelativeSign
import MonopoleEquations.ThickenedFiniteIndexSystems.BlockOperator
open scoped Topology
noncomputable section
namespace MonopoleEquations
namespace OrientationActionSignComplex

variable {E F X Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

theorem conjugate_sub (a : X ≃L[ℝ] X) (b : Y ≃L[ℝ] Y) (S T : X →L[ℝ] Y) :
    conjugate a b (S - T) = conjugate a b S - conjugate a b T := by
  refine ContinuousLinearMap.ext fun x => ?_
  simp [conjugate]

theorem isFiniteRankLimit_conjugate [Fact ApproximableIsClosedIdeal] (a : X ≃L[ℝ] X) (b : Y ≃L[ℝ] Y) {K : X →L[ℝ] Y} (h : IsFiniteRankLimit K) :
    IsFiniteRankLimit (conjugate a b K) :=
  isFiniteRankLimit_comp_left _ (isFiniteRankLimit_comp_right _ h)

theorem isFiniteRankLimit_conjugate_prodCongr_sub [Fact ApproximableIsClosedIdeal] {m n : ℕ} (B : E →L[ℝ] F) (a : E ≃L[ℝ] E) (b : F ≃L[ℝ] F)
    (hab : IsFiniteRankLimit (conjugate a b B - B)) (T : (E × RealCoordinateSpace m) →L[ℝ] (F × RealCoordinateSpace n)) (hT : IsFiniteRankLimit (T - stabilization B m n)) :
    IsFiniteRankLimit (conjugate (a.prodCongr (.refl ℝ _)) (b.prodCongr (.refl ℝ _)) T - T) := by
  have e1 : conjugate (a.prodCongr (.refl ℝ _)) (b.prodCongr (.refl ℝ _)) T - T =
      (conjugate (a.prodCongr (.refl ℝ _)) (b.prodCongr (.refl ℝ _)) (T - stabilization B m n) - (T - stabilization B m n)) +
      (conjugate (a.prodCongr (.refl ℝ _)) (b.prodCongr (.refl ℝ _)) (stabilization B m n) - stabilization B m n) := by
    rw [conjugate_sub]; abel
  have e2 : conjugate (a.prodCongr (.refl ℝ (RealCoordinateSpace m))) (b.prodCongr (.refl ℝ (RealCoordinateSpace n))) (stabilization B m n) -
      stabilization B m n = ContinuousLinearMap.inl ℝ F (RealCoordinateSpace n) ∘L (conjugate a b B - B) ∘L
        ContinuousLinearMap.fst ℝ E (RealCoordinateSpace m) := by
    refine ContinuousLinearMap.ext fun ⟨x, v⟩ => ?_
    simp [conjugate, stabilization]
  rw [e1, e2]
  exact isFiniteRankLimit_add (isFiniteRankLimit_sub (isFiniteRankLimit_conjugate _ _ hT) hT) (isFiniteRankLimit_comp_left _ (isFiniteRankLimit_comp_right _ hab))

theorem relativeSign_conjugate_eq_one_of_complexLinear [Fact ApproximableIsClosedIdeal] [Fact SignEqOneOfComplexLinear] (T : X →L[ℝ] Y) (hT : T.IsInvertible)
    (a : X ≃L[ℝ] X) (b : Y ≃L[ℝ] Y) (J : X →L[ℝ] X) (J' : Y →L[ℝ] Y) (hJ : J ∘L J = -1)
    (hTJ : ∀ x, T (J x) = J' (T x)) (ha : ∀ x, a (J x) = J (a x)) (hb : ∀ y, b (J' y) = J' (b y))
    (hcpt : IsFiniteRankLimit (conjugate a b T - T)) : relativeSign T (conjugate a b T) = 1 := by
  obtain ⟨eT, rfl⟩ := hT
  have hTJ' : ∀ x, eT (J x) = J' (eT x) := hTJ
  have hTs : ∀ y, eT.symm (J' y) = J (eT.symm y) := fun y => by
    rw [ContinuousLinearEquiv.symm_apply_eq]
    have := hTJ (eT.symm y)
    simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply] at this
    exact this.symm
  have has : ∀ x, a.symm (J x) = J (a.symm x) := fun x => by
    rw [ContinuousLinearEquiv.symm_apply_eq, ha, ContinuousLinearEquiv.apply_symm_apply]
  unfold relativeSign
  rw [ContinuousLinearMap.inverse_equiv]
  set U := (eT.symm : Y →L[ℝ] X) ∘L conjugate a b (eT : X →L[ℝ] Y) with hU
  have hUinv : U.IsInvertible := ⟨a.symm.trans (eT.trans (b.trans eT.symm)), by
    refine ContinuousLinearMap.ext fun x => ?_
    simp [hU, conjugate]⟩
  have hU1 : U - 1 = (eT.symm : Y →L[ℝ] X) ∘L (conjugate a b (eT : X →L[ℝ] Y) - (eT : X →L[ℝ] Y)) := by
    refine ContinuousLinearMap.ext fun x => ?_
    simp [hU]
  have hUJ : U ∘L J = J ∘L U := by
    refine ContinuousLinearMap.ext fun x => ?_
    simp [hU, conjugate, has, hTJ', hb, hTs]
  exact (Fact.out : SignEqOneOfComplexLinear) X J hJ U ⟨hUinv, by rw [hU1]; exact isFiniteRankLimit_comp_left _ hcpt⟩ hUJ

end OrientationActionSignComplex
end MonopoleEquations
