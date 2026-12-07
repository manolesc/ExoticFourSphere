import ClassicalDifferentialTopology.ClassicalTopology.ManifoldCobordisms.HandleDecompositionChains.FrameOrientationSigns
import ClassicalDifferentialTopology.ClassicalTopology.ManifoldCobordisms.HandleDecompositionChains.CellularBoundaryDuality
set_option backward.isDefEq.respectTransparency false

open scoped Manifold Topology ContDiff
open Set Function
open ClassicalDifferentialTopology.ClassicalTopology.ManifoldBoundaryCollar ClassicalDifferentialTopology.ClassicalTopology.CriticalPointTheory ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement ClassicalDifferentialTopology.ClassicalTopology.DifferentialTopology

noncomputable section

namespace ClassicalDifferentialTopology.ClassicalTopology.ManifoldTriad

variable {n : ℕ} {C : ManifoldTriad.{0} n}

open NondegenerateHeightFunction

namespace HandleDecompositionData

variable {T : C.NondegenerateHeightFunction} {ξ : C.GradientLikeInteriorVectorField T.toFun} {oW : ContinuousTangentOrientation (n + 1) (ManifoldInterior n C.total)}
  (D : HandleDecompositionData T ξ oW)

theorem unnormalizedDifferentialMatrix_eq_sign_mul (k : ℕ) (p : T.CriticalPointOfIndex k) (q : T.CriticalPointOfIndex (k + 1)) : D.unnormalizedDifferentialMatrix k p q = (D.differentialMatrixSign k : ℤ) * D.boundaryMatrix k p q := by
  rcases k with _ | l
  · have : Nonempty (T.CriticalPointOfIndex 0) := ⟨p⟩
    rw [IndexZeroBoundaryCoefficient.unnormalizedDifferentialMatrix_zero_eq_unit_mul D 1 D.mapOrientationSign_unstableSphere_index_zero p q, mul_one]
    rfl
  · have hln : l + 1 ≤ n := by have := T.index_le q.1 q.mem_criticalSet; rw [q.index_eq] at this; omega
    have hne : Nonempty (T.CriticalPointOfIndex (l + 1)) := ⟨p⟩
    have hne' : Nonempty (T.CriticalPointOfIndex (l + 1 + 1)) := ⟨q⟩
    have := D.isRegularValue_regularLevel_succ hln
    have hrow : ∀ u, (D.indexWindowData (l + 1) hln).unstableSphereSign p (D.bandWidths (l + 1) (by omega) p) u =
        (-1 : ℤ) ^ ((l + 1) * ((D.indexWindowData (l + 1) hln).unstableSphereDim + 1)) * ((D.adaptedChart p).orientationSign oW : ℤ) := fun u =>
      (D.indexWindowData (l + 1) hln).unstableSphereSign_eq_orientationSign p (D.bandWidths (l + 1) (by omega) p) (D.regularLevel_mem_Icc (l + 1 + 1) (by omega))
        (fun _ => rfl) rfl u
    rw [D.unnormalizedDifferentialMatrix_succ_eq_of_const l hln (D.sphereBasePoint l hln) p q (D.neg_basePoint_notMem_stableSphereIntersection l hln p q)
      (fun u => by rw [hrow, IndexWindowData.unstableSphereSignAtBasePoint, hrow]), IndexWindowData.unstableSphereSignAtBasePoint, hrow]
    have hsign : (D.differentialMatrixSign (l + 1) : ℤ) = (D.indexWindowData (l + 1) hln).stableSphereSign q (D.sphereBasePoint l hln) := by
      rw [differentialMatrixSign, dif_pos ⟨hln, hne, hne'⟩, coe_unitOf ((D.indexWindowData (l + 1) hln).columnUnit_mul_self _ _)]
      rfl
    have hbd : D.boundaryMatrix (l + 1) p q = (degreeSign n (l + 1) : ℤ) * ((D.adaptedChart p).orientationSign oW : ℤ) * D.intersectionMatrix (l + 1) hln p q := by
      simp only [boundaryMatrix, dif_pos hln]
    have heta : (degreeSign n (l + 1) : ℤ) = (-1 : ℤ) ^ ((l + 1) * ((D.indexWindowData (l + 1) hln).unstableSphereDim + 1)) := by
      rw [degreeSign, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]
      congr 1
      have := D.rightSphereDim_add_index (l + 1) hln
      show (l + 1) * (n + 1 - (l + 1)) = (l + 1) * (D.rightSphereDim (l + 1) + 1)
      congr 1; omega
    rw [hsign, hbd, heta]
    ring

theorem handleChainComplex_boundaryMatrix_eq_signedIntersection : D.CellularBoundaryEq := by
  intro k
  ext p q
  rw [D.handleChainComplex_boundaryMatrix_eq_sign_mul_unnormalized, D.unnormalizedDifferentialMatrix_eq_sign_mul, ← mul_assoc, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_mul]

end HandleDecompositionData

theorem forall_handleChainComplex_boundaryMatrix_eq_signedIntersection (n : ℕ) : AllHandleDataCellularBoundaryEq n := fun _ _ _ _ D => D.handleChainComplex_boundaryMatrix_eq_signedIntersection

end ClassicalDifferentialTopology.ClassicalTopology.ManifoldTriad

end
