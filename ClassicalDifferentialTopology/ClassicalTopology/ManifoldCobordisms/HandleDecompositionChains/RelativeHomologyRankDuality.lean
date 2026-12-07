import ClassicalDifferentialTopology.ClassicalTopology.ManifoldCobordisms.HandleDecompositionChains.CellularBoundaryDuality
import ClassicalDifferentialTopology.ClassicalTopology.ManifoldCobordisms.HandleDecompositionChains.BasedChainComplexRationalRank

open scoped Manifold Topology ContDiff
open Set Function CategoryTheory CategoryTheory.Limits
open ClassicalDifferentialTopology.ClassicalTopology.ManifoldBoundaryCollar ClassicalDifferentialTopology.ClassicalTopology.CriticalPointTheory ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement ClassicalDifferentialTopology.ClassicalTopology.DifferentialTopology ClassicalDifferentialTopology.ClassicalTopology.SingularHomology

noncomputable section

namespace ClassicalDifferentialTopology.ClassicalTopology.ManifoldTriad

open NondegenerateHeightFunction

variable {n : ℕ} {C : ManifoldTriad.{0} n}

namespace HandleDecompositionData

variable {T : C.NondegenerateHeightFunction} {ξ : C.GradientLikeInteriorVectorField T.toFun} {oW : ContinuousTangentOrientation (n + 1) (ManifoldInterior n C.total)}
  (D : HandleDecompositionData T ξ oW)

lemma finrank_eq_of_iso {X Y : ModuleCat.{0} ℤ} (e : X ≅ Y) : Module.finrank ℤ X = Module.finrank ℤ Y :=
  LinearEquiv.finrank_eq e.toLinearEquiv

theorem finrank_relativeSingularHomology_symm_eq (h : D.CellularBoundaryEq) (h' : D.symm.CellularBoundaryEq) (k l : ℕ) (hkl : k + l = n + 1) :
    Module.finrank ℤ (relativeSingularHomology (ModuleCat.{0} ℤ) DescendingDiscData.integerCoefficients (TopCat.ofHom C.symm.incomingInclusionContinuousMap) k)
      = Module.finrank ℤ (relativeSingularHomology (ModuleCat.{0} ℤ) DescendingDiscData.integerCoefficients (TopCat.ofHom C.incomingInclusionContinuousMap) l) := by
  rw [← finrank_eq_of_iso (D.symm.homologyIsoRelativeHomologyBottom k), ← finrank_eq_of_iso (D.homologyIsoRelativeHomologyBottom l)]
  exact (D.handleChainComplexReversal h h').finrank_int_homology_eq k l hkl

end HandleDecompositionData

theorem relativeSingularHomology_finrank_duality (C : ManifoldTriad.{0} n) (hcell : AllHandleDataCellularBoundaryEq n) (oW : ContinuousTangentOrientation (n + 1) (ManifoldInterior n C.total))
    (k l : ℕ) (hkl : k + l = n + 1) :
    Module.finrank ℤ (relativeSingularHomology (ModuleCat.{0} ℤ) DescendingDiscData.integerCoefficients (TopCat.ofHom C.symm.incomingInclusionContinuousMap) k)
      = Module.finrank ℤ (relativeSingularHomology (ModuleCat.{0} ℤ) DescendingDiscData.integerCoefficients (TopCat.ofHom C.incomingInclusionContinuousMap) l) := by
  rcases C.exists_handleDecompositionData_or_criticalSet_empty oW with ⟨T, he⟩ | ⟨T, ξ, ⟨D⟩⟩
  · have h0 : IsZero (relativeSingularHomology (ModuleCat.{0} ℤ) DescendingDiscData.integerCoefficients (TopCat.ofHom C.incomingInclusionContinuousMap) l) :=
      T.isZero_relativeSingularHomology_of_criticalSet_eq_empty he l
    have h1 : IsZero (relativeSingularHomology (ModuleCat.{0} ℤ) DescendingDiscData.integerCoefficients (TopCat.ofHom C.symm.incomingInclusionContinuousMap) k) :=
      T.symm.isZero_relativeSingularHomology_of_criticalSet_eq_empty (by rw [NondegenerateHeightFunction.symm_criticalSet]; exact he) k
    have := ModuleCat.isZero_iff_subsingleton.mp h0
    have := ModuleCat.isZero_iff_subsingleton.mp h1
    rw [Module.finrank_zero_of_subsingleton, Module.finrank_zero_of_subsingleton]
  · exact D.finrank_relativeSingularHomology_symm_eq (hcell C T ξ oW D) (hcell C.symm _ _ oW D.symm) k l hkl

end ClassicalDifferentialTopology.ClassicalTopology.ManifoldTriad

end
