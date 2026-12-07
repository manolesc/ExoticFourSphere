import ClassicalDifferentialTopology.ClassicalTopology.CriticalPointTheory.FiniteCWHomotopyType
import ClassicalDifferentialTopology.ClassicalTopology.HomotopyTheory.CellAttachmentHomology
import ClassicalDifferentialTopology.ClassicalTopology.SingularHomology.RelativeHomologyFunctoriality

open scoped Topology Manifold ContDiff
open Set Function CategoryTheory CategoryTheory.Limits
open ClassicalDifferentialTopology.ClassicalTopology.SingularHomology ClassicalDifferentialTopology.ClassicalTopology.VectorFieldFlow

noncomputable section

namespace ClassicalDifferentialTopology.ClassicalTopology.CriticalPointTheory

universe v u

variable (C : Type u) [Category.{v} C] [Abelian C] [HasCoproducts.{0} C] (R : C)
  {M : Type} [TopologicalSpace M]

section

lemma homotopyEquiv_mapsTo_preimage_val_of_coe_eq {A₀ S T : Set M} (G : ContinuousMap.HomotopyEquiv ↥S ↥T)
    (hG : ∀ x : ↥S, (G.toFun x : M) = x) :
    MapsTo G.toFun (Subtype.val ⁻¹' A₀ : Set ↥S) (Subtype.val ⁻¹' A₀ : Set ↥T) :=
  fun x hx => by show (G.toFun x : M) ∈ A₀; rw [hG x]; exact hx

def relativeSingularHomologyIsoOfInclusionHomotopyEquiv {A₀ S T : Set M} (hS : A₀ ⊆ S) (hT : A₀ ⊆ T)
    (G : ContinuousMap.HomotopyEquiv ↥S ↥T) (hG : ∀ x : ↥S, (G.toFun x : M) = x) (k : ℕ) :
    relativeSingularHomology C R (subspaceInclusion (TopCat.of ↥S) (Subtype.val ⁻¹' A₀)) k ≅
      relativeSingularHomology C R (subspaceInclusion (TopCat.of ↥T) (Subtype.val ⁻¹' A₀)) k := by
  classical
  let fX : TopCat.of ↥S ⟶ TopCat.of ↥T := TopCat.ofHom G.toFun
  let fA := restrictMapsToHom G.toFun (homotopyEquiv_mapsTo_preimage_val_of_coe_eq (A₀ := A₀) G hG)
  let φ : ↥(Subtype.val ⁻¹' A₀ : Set ↥S) ≃ₜ ↥(Subtype.val ⁻¹' A₀ : Set ↥T) :=
    (CWComplex.Homeomorph.preimageValOfSubset hS).trans (CWComplex.Homeomorph.preimageValOfSubset hT).symm
  have hfA : fA = (TopCat.isoOfHomeo φ).hom := by
    apply TopCat.ext
    intro a
    apply Subtype.ext
    apply Subtype.ext
    show (G.toFun a.1 : M) = a.1.1
    exact hG a.1
  haveI : IsIso fA := by rw [hfA]; infer_instance
  have hX : ∀ j, IsIso (inclusionHomologyMap C R fX j) := fun j => by
    change IsIso (singularHomologyMap C R (TopCat.ofHom G.toFun) j)
    rw [← singularHomologyIsoOfHomotopyEquiv_hom]
    infer_instance
  exact relativeSingularHomologyIsoOfHomologyIso C R _ _ fA fX (subspaceInclusion_comp_ofHom G.toFun (homotopyEquiv_mapsTo_preimage_val_of_coe_eq (A₀ := A₀) G hG))
    Subtype.val_injective Subtype.val_injective (isIso_singularHomologyMap_of_isIso C R fA) hX k

end

end ClassicalDifferentialTopology.ClassicalTopology.CriticalPointTheory
