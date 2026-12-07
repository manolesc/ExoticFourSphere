import ClassicalDifferentialTopology.ClassicalTopology.SingularHomology.SmallChainsQuasiIso
import ClassicalDifferentialTopology.ClassicalTopology.SingularHomology.SphereHomologyIsos
import ClassicalDifferentialTopology.ClassicalTopology.SingularHomology.TorusCoverIntersectionHomology

universe w v u

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology

namespace ClassicalDifferentialTopology.ClassicalTopology.SingularHomology

theorem smallChainsInclusionQuasiIso (C : Type u) [Category.{v} C] [Preadditive C] [HasCoproducts.{w} C]
    [CategoryWithHomology C] (R : C) : SmallChainsInclusionQuasiIso.{w} C R :=
  fun _ U V hU hV hUV => quasiIso_smallChainsInclusion_pairCover U V C R hU hV hUV

section

variable (C : Type u) [Category.{v} C] [Abelian C] [HasCoproducts.{0} C] (R : C)

theorem isZero_singularHomology_sphere {n k : ℕ} (hk : k ≠ 0) (hkn : k ≠ n) :
    IsZero (singularHomology C R (TopCat.of (unitSphere n)) k) :=
  isZero_singularHomology_unitSphere C R (smallChainsInclusionQuasiIso C R) hk hkn

def singularHomologySphereSelfIso (n : ℕ) (hn : n ≠ 0) : singularHomology C R (TopCat.of (unitSphere n)) n ≅ R :=
  singularHomologyUnitSphereSelfIso C R (smallChainsInclusionQuasiIso C R) n hn

end

end ClassicalDifferentialTopology.ClassicalTopology.SingularHomology
