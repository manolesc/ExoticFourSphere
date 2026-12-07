import FourManifoldQuotient.CellHolonomy.ChamberDirections
import FourManifoldQuotient.CellHolonomy.VertexSubgroupPresentation

open Set

namespace FourManifoldQuotient

structure FiveTuple (G : Type) where
  first : G
  second : G
  third : G
  fourth : G
  fifth : G

variable {G : Type} [Group G]

def FiveTuple.letterValue (v : FiveTuple G) (n : ℤ) : G :=
  if n = 1 then v.first else if n = 2 then v.second else if n = 3 then v.third else if n = 4 then v.fourth
  else if n = 5 then v.fifth else if n = -1 then v.first⁻¹ else if n = -2 then v.second⁻¹
  else if n = -3 then v.third⁻¹ else if n = -4 then v.fourth⁻¹ else if n = -5 then v.fifth⁻¹ else 1

def FiveTuple.evalWord (v : FiveTuple G) (w : List ℤ) : G := (w.map v.letterValue).prod

def FiveTuple.vertexSubgroup (v : FiveTuple G) : Subgroup G := FaceGroupPresentation.vertexSubgroup v.first v.second v.third v.fourth v.fifth

structure FiveTuple.SatisfiesPureMappingClassRelations (v : FiveTuple G) : Prop where
  conj_a_x1 : v.first * v.third * v.first⁻¹ = v.fourth⁻¹ * v.third * v.fourth
  conj_a_x2 : v.first * v.fourth * v.first⁻¹ = v.fourth⁻¹ * v.third⁻¹ * v.fourth * v.third * v.fourth
  conj_a_x3 : v.first * v.fifth * v.first⁻¹ = v.fifth
  conj_b_x1 : v.second * v.third * v.second⁻¹ = v.third
  conj_b_x2 : v.second * v.fourth * v.second⁻¹ = v.fifth⁻¹ * v.fourth * v.fifth
  conj_b_x3 : v.second * v.fifth * v.second⁻¹ = v.fifth⁻¹ * v.fourth⁻¹ * v.fifth * v.fourth * v.fifth

def chamberDirectionWord : Fin 12 → Fin 6 → List ℤ :=
  ![![[], [], [], [], [], []],
    ![[-1, -4, -2], [], [], [], [-1, -4, -2], [-1, -4, -2]],
    ![[-1, -4, -2], [], [], [-1, -4, 2, 4, 1], [-1, -4], [-1, -4]],
    ![[5, -1], [], [], [], [5, -1], [5, -1]],
    ![[5, -1], [], [], [-1, -4, 2, 4, 1], [5, -1, 2], [5, -1, 2]],
    ![[5, -1], [], [], [-3, -1, -4, -5], [-3, -1, -4, -1], [-3, -1, -4, -1]],
    ![[], [], [4, 1, 3], [4, 1, 3], [4, 1, 3], []],
    ![[], [], [4, 1, 3], [2, 4, 1, 3], [2, 4, 1, 3], [2]],
    ![[-1, -4, -2], [], [3, 4, 1], [3, 2, 4, 1], [3], [-1, -4]],
    ![[], [], [4, 1, 3], [-5], [-5], [-5, -3, -1, -4]],
    ![[-1, -4, -2], [], [4, 1, 3], [-5], [-5, -1, -4, -2], [-5, -1, -4, -2, -3, -1, -4]],
    ![[5, -1], [], [4, 1, 3], [-5], [-1], [-3, -1, -4, -1]]]

def ChamberRelationSolutionsEvalWords : Prop :=
  ∀ (G : Type) [Group G] (k : Fin 12 → Fin 6 → G), SatisfiesChamberDirectionRelations k → (∀ D, k 0 D = 1) →
    (∀ C, k C 1 = 1) → ∃ v : FiveTuple G, v.SatisfiesPureMappingClassRelations ∧ ∀ C D, k C D = v.evalWord (chamberDirectionWord C D)

structure IsStandardGauge (H : Holonomy ↥arrangementComplement G) (v : FiveTuple G) : Prop where
  satisfiesPureMappingClassRelations : v.SatisfiesPureMappingClassRelations
  toFun_eq_of_mem_chamberSlitSet : ∀ C D D' ⦃p q : ↥arrangementComplement⦄ (γ : Path p q), p ∈ imaginaryDirectionTube D → q ∈ imaginaryDirectionTube D' → (∀ t, γ t ∈ chamberSlitSet C) →
    H.toFun γ = (v.evalWord (chamberDirectionWord C D))⁻¹ * v.evalWord (chamberDirectionWord C D')
  toFun_mem_vertexSubgroup : ∀ ⦃p q : ↥arrangementComplement⦄ (γ : Path p q), H.toFun γ ∈ v.vertexSubgroup

def HolonomyHasStandardGauge : Prop :=
  ∀ (G : Type) [Group G] (H : Holonomy ↥arrangementComplement G), ∃ (g : ↥arrangementComplement → G) (v : FiveTuple G), IsStandardGauge (H.gaugeTransform g) v

end FourManifoldQuotient
