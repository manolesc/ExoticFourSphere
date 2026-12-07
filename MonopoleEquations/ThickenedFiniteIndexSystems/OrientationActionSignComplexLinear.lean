import Mathlib
import MonopoleEquations.ThickenedFiniteIndexSystems.FiniteIndexRelativeSign
import MonopoleEquations.ThickenedFiniteIndexSystems.BlockOperator
import MonopoleEquations.ThickenedFiniteIndexSystems.EquivariantComplement
import MonopoleEquations.ThickenedFiniteIndexSystems.ComplexLinearConjugateRelativeSign
open scoped Topology
noncomputable section
namespace MonopoleEquations
namespace OrientationActionSignComplex

open Module

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

theorem finiteDimensional_compl_range_of_isFiniteIndex (B : E →L[ℝ] F) (hB : IsFiniteIndex B) (C : Submodule ℝ F)
    (hC : IsCompl (LinearMap.range (B : E →ₗ[ℝ] F)) C) : FiniteDimensional ℝ C := by
  have : FiniteDimensional ℝ (F ⧸ LinearMap.range (B : E →ₗ[ℝ] F)) := hB.finiteDimensional_cokernel
  exact (Submodule.quotientEquivOfIsCompl _ C hC).finiteDimensional

theorem finiteDimensional_ker_of_isFiniteIndex (B : E →L[ℝ] F) (hB : IsFiniteIndex B) :
    FiniteDimensional ℝ (LinearMap.ker (B : E →ₗ[ℝ] F)) := hB.finiteDimensional_ker

theorem orientationActionSign_eq_one_of_complexLinear [Fact ApproximableIsClosedIdeal] [Fact SignEqOneOfComplexLinear] [Fact OrientationActionSignEqRelativeSign] (B : E →L[ℝ] F) (hB : IsFiniteIndex B)
    (a : E ≃L[ℝ] E) (b : F ≃L[ℝ] F) (hab : IsFiniteRankLimit (conjugate a b B - B)) (J : E →L[ℝ] E) (J' : F →L[ℝ] F)
    (hJ : J ∘L J = -1) (hJ' : J' ∘L J' = -1) (hBJ : B ∘L J = J' ∘L B)
    (haJ : (a : E →L[ℝ] E) ∘L J = J ∘L a) (hbJ : (b : F →L[ℝ] F) ∘L J' = J' ∘L b) :
    orientationActionSign B a b = 1 := by
  have hJx : ∀ x, J (J x) = -x := fun x => by
    have := DFunLike.congr_fun hJ x; simpa using this
  have hJ'x : ∀ y, J' (J' y) = -y := fun y => by
    have := DFunLike.congr_fun hJ' y; simpa using this
  have hBJx : ∀ x, B (J x) = J' (B x) := fun x => DFunLike.congr_fun hBJ x
  have haJx : ∀ x, a (J x) = J (a x) := fun x => DFunLike.congr_fun haJ x
  have hbJx : ∀ y, b (J' y) = J' (b y) := fun y => DFunLike.congr_fun hbJ y
  set R := LinearMap.range (B : E →ₗ[ℝ] F) with hRdef
  set N := LinearMap.ker (B : E →ₗ[ℝ] F) with hNdef
  have hR : ∀ y ∈ R, (J' : F →ₗ[ℝ] F) y ∈ R := by
    rintro _ ⟨x, rfl⟩
    exact ⟨J x, hBJx x⟩
  obtain ⟨C, hC, hCJ⟩ := exists_invariant_isCompl R (J' : F →ₗ[ℝ] F) hJ'x hR
  have hN : ∀ x ∈ N, J x ∈ N := fun x hx => by
    have hx' : B x = 0 := hx
    show B (J x) = 0
    rw [hBJx, hx', map_zero]
  have : FiniteDimensional ℝ N := finiteDimensional_ker_of_isFiniteIndex B hB
  have : FiniteDimensional ℝ C := finiteDimensional_compl_range_of_isFiniteIndex B hB C hC
  obtain ⟨p, hp, hpJ⟩ := exists_equivariant_projection N J hJx hN
  set m := finrank ℝ C
  set n := finrank ℝ N
  let eC : RealCoordinateSpace m ≃L[ℝ] C := ContinuousLinearEquiv.ofFinrankEq (by simp [m])
  let eN : N ≃L[ℝ] RealCoordinateSpace n := ContinuousLinearEquiv.ofFinrankEq (by simp [n])
  set T := blockOperator B (C.subtypeL ∘L (eC : RealCoordinateSpace m →L[ℝ] C)) ((eN : N →L[ℝ] RealCoordinateSpace n) ∘L p) with hT
  have hTinv : T.IsInvertible := blockOperator_isInvertible_of_isCompl B C hC eC p hp eN
  have hTc : IsFiniteRankLimit (T - stabilization B m n) := isFiniteRankLimit_blockOperator_sub_stabilization B _ _
  rw [(((Fact.out : OrientationActionSignEqRelativeSign) E F B hB).2 a b hab).1 m n T hTinv hTc]
  let JC : C →L[ℝ] C := (J' ∘L C.subtypeL).codRestrict C (fun x => hCJ _ x.2)
  let JN : N →L[ℝ] N := (J ∘L N.subtypeL).codRestrict N (fun x => hN _ x.2)
  have hJC : ∀ w : C, (JC w : F) = J' w := fun _ => rfl
  have hJN : ∀ w : N, (JN w : E) = J w := fun _ => rfl
  have hpJ' : ∀ x, p (J x) = JN (p x) := fun x => Subtype.ext (by rw [hJN]; exact hpJ x)
  let Jm : RealCoordinateSpace m →L[ℝ] RealCoordinateSpace m := (eC.symm : C →L[ℝ] RealCoordinateSpace m) ∘L JC ∘L (eC : RealCoordinateSpace m →L[ℝ] C)
  let Jn : RealCoordinateSpace n →L[ℝ] RealCoordinateSpace n := (eN : N →L[ℝ] RealCoordinateSpace n) ∘L JN ∘L (eN.symm : RealCoordinateSpace n →L[ℝ] N)
  have hJCC : ∀ w : C, JC (JC w) = -w := fun w => Subtype.ext (by simp only [hJC, hJ'x]; rfl)
  apply relativeSign_conjugate_eq_one_of_complexLinear T hTinv _ _ (J.prodMap Jm) (J'.prodMap Jn)
  · refine ContinuousLinearMap.ext fun ⟨x, v⟩ => ?_
    simp [Jm, hJx, hJCC]
  · rintro ⟨x, v⟩
    simp [hT, Jm, Jn, hBJx, hJC, hpJ']
  · rintro ⟨x, v⟩
    simp [haJx]
  · rintro ⟨y, w⟩
    simp [hbJx]
  · exact isFiniteRankLimit_conjugate_prodCongr_sub B a b hab T hTc

end OrientationActionSignComplex
end MonopoleEquations
