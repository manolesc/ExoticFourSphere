import ClassicalDifferentialTopology.ClassicalTopology.ManifoldCobordisms.HandleDecompositionChains.HandleChainComplex
import ClassicalDifferentialTopology.ClassicalTopology.ManifoldCobordisms.HandleDecompositionChains.ReversedHeightFunction
import ClassicalDifferentialTopology.ClassicalTopology.ManifoldCobordisms.HandleDecompositionChains.HandleDecompositionExistence
import ClassicalDifferentialTopology.ClassicalTopology.ManifoldCobordisms.HandleDecompositionChains.CellularFiltrationInduction
import ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement.IndexOrderedField
import ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement.GradientLikeFieldExistence
import ClassicalDifferentialTopology.ClassicalTopology.ManifoldCobordisms.NondegenerateHeightFunction
import ClassicalDifferentialTopology.ClassicalTopology.DifferentialTopology.TransverseIntersections.TransversalityByIsotopy

open scoped Manifold Topology ContDiff
open Set Function CategoryTheory CategoryTheory.Limits
open ClassicalDifferentialTopology.ClassicalTopology.ManifoldBoundaryCollar ClassicalDifferentialTopology.ClassicalTopology.CriticalPointTheory ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement ClassicalDifferentialTopology.ClassicalTopology.DifferentialTopology ClassicalDifferentialTopology.ClassicalTopology.SingularHomology

noncomputable section

namespace ClassicalDifferentialTopology.ClassicalTopology.ManifoldTriad

open NondegenerateHeightFunction

variable {n : ℕ} {C : ManifoldTriad.{0} n}

namespace HandleDecompositionData

variable {T : C.NondegenerateHeightFunction} {ξ : C.GradientLikeInteriorVectorField T.toFun} {oW : ContinuousTangentOrientation (n + 1) (ManifoldInterior n C.total)}

def CellularBoundaryEq (D : HandleDecompositionData T ξ oW) : Prop := ∀ k, D.handleChainComplex.boundaryMatrix k = D.boundaryMatrix k

end HandleDecompositionData

def AllHandleDataCellularBoundaryEq (n : ℕ) : Prop :=
  ∀ (C : ManifoldTriad.{0} n) (T : C.NondegenerateHeightFunction) (ξ : C.GradientLikeInteriorVectorField T.toFun) (oW : ContinuousTangentOrientation (n + 1) (ManifoldInterior n C.total))
    (D : HandleDecompositionData T ξ oW), D.CellularBoundaryEq

namespace HandleDecompositionData

variable {T : C.NondegenerateHeightFunction} {ξ : C.GradientLikeInteriorVectorField T.toFun} {oW : ContinuousTangentOrientation (n + 1) (ManifoldInterior n C.total)}
  (D : HandleDecompositionData T ξ oW)

def handleChainComplexReversal (h : D.CellularBoundaryEq) (h' : D.symm.CellularBoundaryEq) : HandleChainComplex.BasedChainComplex.Duality D.handleChainComplex D.symm.handleChainComplex where
  cellEquiv k l hkl := T.symmCriticalPointOfIndexEquiv k l hkl
  cellSign k i := (D.adaptedChart (T.ofSymmCriticalPoint i)).orientationSign oW
  degreeSign k := (-1) ^ (n + 1 - k)
  bd_eq_signed_transpose k l hkl i j := by
    have e : ((-1 : ℤˣ) ^ (n + 1 - k) : ℤˣ) = (-1) ^ (l + 1) := by rw [show n + 1 - k = l + 1 by omega]
    change D.symm.handleChainComplex.boundaryMatrix k i j = ((((-1 : ℤˣ) ^ (n + 1 - k) : ℤˣ) * (D.adaptedChart (T.ofSymmCriticalPoint i)).orientationSign oW : ℤˣ) : ℤ)
      * D.handleChainComplex.boundaryMatrix l (T.symmCriticalPointOfIndexEquiv (k + 1) l hkl j) (T.symmCriticalPointOfIndexEquiv k (l + 1) (by omega) i)
      * (((D.adaptedChart (T.ofSymmCriticalPoint j)).orientationSign oW : ℤˣ) : ℤ)
    rw [e, h' k, h l, Units.val_mul]
    exact D.boundaryMatrix_symm_of_add_eq k l hkl i j

end HandleDecompositionData

namespace NondegenerateHeightFunction

theorem isZero_relativeSingularHomology_of_criticalSet_eq_empty (T : C.NondegenerateHeightFunction) (he : T.criticalSet = ∅) (k : ℕ) :
    IsZero (relativeSingularHomology (ModuleCat.{0} ℤ) DescendingDiscData.integerCoefficients (TopCat.ofHom C.incomingInclusionContinuousMap) k) := by
  have hno : ∀ x, x ∉ T.criticalSet := fun x hx => by rw [he] at hx; exact hx
  obtain ⟨L⟩ := C.nonempty_sublevelProductFlow T.contMDiff T.preimage_zero T.preimage_one T.mem_Icc (a := 1 / 2) (a' := 1) (by norm_num)
    (by norm_num) le_rfl fun x _ hcrit => hno x hcrit
  have h0 : IsZero (relativeSingularHomology (ModuleCat.{0} ℤ) DescendingDiscData.integerCoefficients (subspaceInclusion (TopCat.of C.total) (T.toFun ⁻¹' Iic (1 / 2 : ℝ))) k) :=
    T.isZero_relativeSingularHomology_total_of_le_index (ModuleCat.{0} ℤ) DescendingDiscData.integerCoefficients (b' := 1 / 2) (by norm_num) (by norm_num)
      (fun x hx => absurd hx (hno x)) (k + 1) (fun x hx => absurd hx (hno x)) k (Nat.lt_succ_self k)
  exact h0.of_iso (L.relativeSingularHomologyBottomIsoSublevel T.contMDiff.continuous (fun w => (T.mem_Icc w).1) (by norm_num) (ModuleCat.{0} ℤ) DescendingDiscData.integerCoefficients k)

end NondegenerateHeightFunction

lemma transversalityTheorem_of_add_le (n : ℕ) : ∀ r s : ℕ, r + s ≤ n → TransversePositionByIsotopy.{0, 0, 0} r s n :=
  fun _ _ h => transversePositionByIsotopy_of_add_le h

theorem exists_handleDecompositionData_or_criticalSet_empty (C : ManifoldTriad.{0} n) (oW : ContinuousTangentOrientation (n + 1) (ManifoldInterior n C.total)) :
    (∃ T : C.NondegenerateHeightFunction, T.criticalSet = ∅) ∨
      ∃ (T : C.NondegenerateHeightFunction) (ξ : C.GradientLikeInteriorVectorField T.toFun), Nonempty (HandleDecompositionData T ξ oW) := by
  obtain ⟨T⟩ := C.nonempty_nondegenerateHeightFunction
  obtain ⟨ξ⟩ := T.nonempty_gradientLikeField
  by_cases hne : T.criticalSet.Nonempty
  · obtain ⟨T₁, ξ₁, hcrit, hidx, hord, hgen⟩ := T.exists_indexOrdered_field_noConnectingTrajectory ξ (transversalityTheorem_of_add_le n)
    have hne₁ : T₁.criticalSet.Nonempty := by rw [hcrit]; exact hne
    have hord₁ : ∀ z (hz : z ∈ T₁.criticalSet) z' (hz' : z' ∈ T₁.criticalSet), T₁.index z hz < T₁.index z' hz' → T₁.toFun z < T₁.toFun z' :=
      fun z hz z' hz' hlt => hord z (hcrit ▸ hz) z' (hcrit ▸ hz') (by rw [← hidx, ← hidx]; exact hlt)
    have hgen₁ : ∀ z (hz : z ∈ T₁.criticalSet) z' (hz' : z' ∈ T₁.criticalSet), T₁.index z hz = T₁.index z' hz' → z ≠ z' →
        NoConnectingTrajectory ξ₁.vectorField ⟨z, T₁.criticalSet_subset_interior hz⟩ ⟨z', T₁.criticalSet_subset_interior hz'⟩ :=
      fun z hz z' hz' heq hne' => hgen z (hcrit ▸ hz) z' (hcrit ▸ hz') (by rw [← hidx, ← hidx]; exact heq) hne'
    obtain ⟨ξ₂, hD⟩ := exists_handleDecompositionData (transversalityTheorem_of_add_le n) T₁ ξ₁ oW hord₁ hgen₁ hne₁
    exact Or.inr ⟨T₁, ξ₂, hD⟩
  · exact Or.inl ⟨T, Set.not_nonempty_iff_eq_empty.mp hne⟩

end ClassicalDifferentialTopology.ClassicalTopology.ManifoldTriad

end
