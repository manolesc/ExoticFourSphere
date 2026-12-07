import ClassicalDifferentialTopology.ClassicalTopology.HomotopyTheory.CubeBoundaryLocalization

universe v u

noncomputable section

open CategoryTheory CategoryTheory.Limits Set
open scoped unitInterval Topology Topology.Homotopy
open ClassicalDifferentialTopology.ClassicalTopology.SingularHomology

namespace ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy

variable (C : Type u) [Category.{v} C] [Abelian C] [HasCoproducts.{0} C] (R : C)

def cubeConnectingIso (m k : ℕ) : relativeSingularHomologyCube C R (m + 1) (k + 2) ≅ singularHomology C R (cubeBoundaryTopCat m) (k + 1) :=
  pairRelativeHomologyIsoOfContractible C R (I^ Fin (m + 1)) (Cube.boundary (Fin (m + 1))) k

lemma cubeConnectingIso_hom (m k : ℕ) : (cubeConnectingIso C R m k).hom =
    pairConnectingHom C R (cubeBoundaryInclusion (m + 1)) (subspaceInclusion_injective _ _) (k + 2) (k + 1) rfl := rfl

def boundaryIsoRelativeTopAndSideFaces (m k : ℕ) (hk : 1 ≤ k) : singularHomology C R (cubeBoundaryTopCat m) k ≅ relativeSingularHomology C R (subspaceInclusion (cubeBoundaryTopCat m) (topAndSideFaces m)) k :=
  singularHomologyIsoRelativeOfContractible C R (cubeBoundaryTopCat m) (topAndSideFaces m) k hk

lemma boundaryIsoRelativeTopAndSideFaces_hom (m k : ℕ) (hk : 1 ≤ k) :
    (boundaryIsoRelativeTopAndSideFaces C R m k hk).hom = toRelativeSingularHomology C R (subspaceInclusion (cubeBoundaryTopCat m) (topAndSideFaces m)) k := rfl

noncomputable def cubeFundamentalClass : (n : ℕ) → (R ⟶ relativeSingularHomologyCube C R n n)
  | 0 => (relativeSingularHomologyCubeSelfIso C R 0).inv
  | 1 => (relativeSingularHomologyCubeSelfIso C R 1).inv
  | m + 2 => cubeFundamentalClass (m + 1) ≫ bottomFaceRelativeHomologyMap (m + 1) C R (m + 1) ≫
      (boundaryIsoRelativeTopAndSideFaces C R (m + 1) (m + 1) (Nat.succ_pos m)).inv ≫ (cubeConnectingIso C R (m + 1) m).inv

lemma cubeFundamentalClass_succ_succ (m : ℕ) : cubeFundamentalClass C R (m + 2) =
    cubeFundamentalClass C R (m + 1) ≫ bottomFaceRelativeHomologyMap (m + 1) C R (m + 1) ≫
      (boundaryIsoRelativeTopAndSideFaces C R (m + 1) (m + 1) (Nat.succ_pos m)).inv ≫ (cubeConnectingIso C R (m + 1) m).inv := rfl

noncomputable instance instIsIsoCubeFundamentalClass : (n : ℕ) → IsIso (cubeFundamentalClass C R n)
  | 0 => by unfold cubeFundamentalClass; infer_instance
  | 1 => by unfold cubeFundamentalClass; infer_instance
  | m + 2 => by
    haveI := instIsIsoCubeFundamentalClass (m + 1)
    haveI := isIso_bottomFaceRelativeHomologyMap (m + 1) C R (m + 1)
    rw [cubeFundamentalClass_succ_succ]
    infer_instance

def relativeSingularHomologyCubeIso (n : ℕ) : relativeSingularHomologyCube C R n n ≅ R := (asIso (cubeFundamentalClass C R n)).symm

@[simp] lemma relativeSingularHomologyCubeIso_inv (n : ℕ) : (relativeSingularHomologyCubeIso C R n).inv = cubeFundamentalClass C R n := rfl

@[simp] lemma cubeFundamentalClass_comp_relativeSingularHomologyCubeIso_hom (n : ℕ) : cubeFundamentalClass C R n ≫ (relativeSingularHomologyCubeIso C R n).hom = 𝟙 R :=
  (relativeSingularHomologyCubeIso C R n).inv_hom_id

@[reassoc]
theorem cubeFundamentalClass_pairConnectingHom_toRelative (m : ℕ) :
    cubeFundamentalClass C R (m + 2) ≫ pairConnectingHom C R (cubeBoundaryInclusion (m + 2)) (subspaceInclusion_injective _ _) (m + 2) (m + 1) rfl ≫
        toRelativeSingularHomology C R (subspaceInclusion (cubeBoundaryTopCat (m + 1)) (topAndSideFaces (m + 1))) (m + 1) =
      cubeFundamentalClass C R (m + 1) ≫ bottomFaceRelativeHomologyMap (m + 1) C R (m + 1) := by
  rw [cubeFundamentalClass_succ_succ, ← cubeConnectingIso_hom, ← boundaryIsoRelativeTopAndSideFaces_hom C R (m + 1) (m + 1) (Nat.succ_pos m)]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]

end ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy
