import Mathlib
import MonopoleEquations.ThickenedFiniteIndexSystems.FiniteIndexRelativeSign
open scoped Topology
noncomputable section
namespace MonopoleEquations
namespace OrientationActionSignAlgebra

def coordinateSplit (m m' : ℕ) : RealCoordinateSpace (m + m') ≃L[ℝ] (RealCoordinateSpace m × RealCoordinateSpace m') :=
  (LinearEquiv.ofFinrankEq _ _ (by simp [Module.finrank_prod])).toContinuousLinearEquiv

variable {E F E' F' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup F'] [NormedSpace ℝ F']

def prodSplitShuffle (E E' : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] (m m' : ℕ) :
    ((E × E') × RealCoordinateSpace (m + m')) ≃L[ℝ] ((E × RealCoordinateSpace m) × (E' × RealCoordinateSpace m')) :=
  ((ContinuousLinearEquiv.refl ℝ (E × E')).prodCongr (coordinateSplit m m')).trans
    (ContinuousLinearEquiv.prodProdProdComm ℝ E E' (RealCoordinateSpace m) (RealCoordinateSpace m'))

theorem conjugate_prodSplitShuffle_prodMap_stabilization (B : E →L[ℝ] F) (B' : E' →L[ℝ] F') (m n m' n' : ℕ) :
    conjugate (prodSplitShuffle E E' m m').symm (prodSplitShuffle F F' n n').symm ((stabilization B m n).prodMap (stabilization B' m' n')) =
      stabilization (B.prodMap B') (m + m') (n + n') := by
  have h0 : (coordinateSplit n n').symm (0, 0) = 0 := by rw [Prod.mk_zero_zero, map_zero]
  ext x <;> simp [conjugate, stabilization, prodSplitShuffle, ContinuousLinearEquiv.prodProdProdComm_symm, h0]

theorem conjugate_prodCongr_prodSplitShuffle_prodMap (a : E ≃L[ℝ] E) (b : F ≃L[ℝ] F) (a' : E' ≃L[ℝ] E') (b' : F' ≃L[ℝ] F')
    (m n m' n' : ℕ) (X : (E × RealCoordinateSpace m) →L[ℝ] (F × RealCoordinateSpace n)) (X' : (E' × RealCoordinateSpace m') →L[ℝ] (F' × RealCoordinateSpace n')) :
    conjugate ((a.prodCongr a').prodCongr (.refl ℝ (RealCoordinateSpace (m + m'))))
        ((b.prodCongr b').prodCongr (.refl ℝ (RealCoordinateSpace (n + n'))))
        (conjugate (prodSplitShuffle E E' m m').symm (prodSplitShuffle F F' n n').symm (X.prodMap X')) =
      conjugate (prodSplitShuffle E E' m m').symm (prodSplitShuffle F F' n n').symm
        ((conjugate (a.prodCongr (.refl ℝ (RealCoordinateSpace m))) (b.prodCongr (.refl ℝ (RealCoordinateSpace n))) X).prodMap
          (conjugate (a'.prodCongr (.refl ℝ (RealCoordinateSpace m'))) (b'.prodCongr (.refl ℝ (RealCoordinateSpace n'))) X')) := by
  ext x <;> simp [conjugate, prodSplitShuffle, ContinuousLinearEquiv.prodProdProdComm_symm]

end OrientationActionSignAlgebra
end MonopoleEquations
