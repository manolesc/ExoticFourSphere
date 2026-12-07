import ClassicalDifferentialTopology.ClassicalTopology.SingularHomology.SmallChainDeformation
import ClassicalDifferentialTopology.ClassicalTopology.SingularHomology.SmallChainsDeformationRetract

universe w v u

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicTopology

namespace ClassicalDifferentialTopology.ClassicalTopology.SingularHomology

open SingularSimplex
open scoped Simplicial

section

variable {X : TopCat.{w}} {ι : Type*} (U : ι → Set X) (hU : ∀ j, IsOpen (U j))
  (hcov : ⋃ j, U j = Set.univ)

def smallChainsDeformationRetract : SmallChainsDeformationRetract X U :=
  ⟨deformToSmallChain U hU hcov, finenessSubdivisionHomotopy U hU hcov, simplicialBoundary_comp_deformToSmallChain U hU hcov, deformToSmallChain_comp_smallChainInclusion U hU hcov, id_sub_smallChainInclusion_comp_deformToSmallChain_zero U hU hcov,
    id_sub_smallChainInclusion_comp_deformToSmallChain_succ U hU hcov⟩

variable (C : Type u) [Category.{v} C] [Preadditive C] [HasCoproducts.{w} C] (R : C)

include hU hcov

variable [CategoryWithHomology C]

theorem quasiIso_smallChainsInclusion : QuasiIso (smallChainsInclusion C R X U) :=
  (smallChainsDeformationRetract U hU hcov).quasiIso_smallChainsInclusion C R

end

section

variable {X : TopCat.{w}} (U V : Set X)
  (C : Type u) [Category.{v} C] [Preadditive C] [HasCoproducts.{w} C] (R : C) [CategoryWithHomology C]

lemma isOpen_pairCover (hU : IsOpen U) (hV : IsOpen V) : ∀ j, IsOpen (pairCover U V j) := by
  intro j; fin_cases j
  · simpa [pairCover] using hU
  · simpa [pairCover] using hV

lemma iUnion_pairCover (hUV : U ∪ V = Set.univ) : ⋃ j, pairCover U V j = Set.univ := by
  rw [← hUV]
  ext x
  simp only [Set.mem_iUnion, Set.mem_union]
  constructor
  · rintro ⟨j, hj⟩; fin_cases j
    · exact Or.inl (by simpa [pairCover] using hj)
    · exact Or.inr (by simpa [pairCover] using hj)
  · rintro (hx | hx)
    · exact ⟨0, by simpa [pairCover] using hx⟩
    · exact ⟨1, by simpa [pairCover] using hx⟩

theorem quasiIso_smallChainsInclusion_pairCover (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ) :
    QuasiIso (smallChainsInclusion C R X (pairCover U V)) :=
  quasiIso_smallChainsInclusion (pairCover U V) (isOpen_pairCover U V hU hV) (iUnion_pairCover U V hUV) C R

end

end ClassicalDifferentialTopology.ClassicalTopology.SingularHomology
