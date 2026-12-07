import FourManifoldQuotient.CellHolonomy.FundamentalPieces

open Set Metric unitInterval FaceGroupPresentation

namespace FourManifoldQuotient

structure IsStandardHolonomy {G : Type} [Group G] (K : Holonomy ↥genericLocus G) (v : FiveTuple G) : Prop where
  isStandardGauge_comap : ∀ f : C(↥arrangementComplement, ↥genericLocus), (∀ p, (f p).1 = coordChange p.1) → IsStandardGauge (K.comap f) v
  first_mul_twist_eq_one : v.first * twistThreeFour v.first v.third v.fourth = 1
  mem_vertexSubgroup : ∀ ⦃p q : ↥genericLocus⦄ (γ : Path p q), K.toFun γ ∈ v.vertexSubgroup

def HolonomyAdmitsStandardGauge : Prop :=
  (∃ f : C(↥arrangementComplement, ↥genericLocus), ∀ p, (f p).1 = coordChange p.1) ∧ PathConnectedSpace ↥genericLocus ∧
  ∀ (G : Type) [Group G] (K : Holonomy ↥genericLocus G), ∃ (g : ↥genericLocus → G) (v : FiveTuple G), IsStandardHolonomy (K.gaugeTransform g) v

def HolonomyEqWindingPow : Prop :=
  ∀ (G : Type) [Group G] (K : Holonomy ↥genericLocus G) (v : FiveTuple G), IsStandardHolonomy K v →
    v.first = v.third⁻¹ → v.second = 1 → v.fourth = v.third → v.fifth = v.third⁻¹ →
    ∃ n : ↥genericLocus → ℤ, ∀ ⦃p q : ↥genericLocus⦄ (γ : Path p q) (θ : C(I, ℝ)),
      (∀ t, Circle.exp (θ t) = phase (γ t).1.1) → K.toFun γ = v.third ^ (angleTurns θ - n p + n q)

structure StandardHolonomyWithJump (Y : Set ComplexTwoSpace) (R : ComplexTwoSpace → ComplexTwoSpace → Prop) (G : Type) [Group G] where
  holonomy : Holonomy ↥genericLocus G
  tuple : FiveTuple G
  gaugeFn : ComplexTwoSpace → G
  isStandardHolonomy : IsStandardHolonomy holonomy tuple
  toFun_eq_conj_jump : ∀ ⦃p q p' q' : ↥genericLocus⦄ (γ : Path p q) (γ' : Path p' q'),
    (∀ t, (γ t).1 ∈ Y ∧ (γ' t).1 ∈ Y ∧ R (γ t).1 (γ' t).1) →
    holonomy.toFun γ' = (gaugeFn p * (gaugeFn p')⁻¹)⁻¹ * holonomy.toFun γ * (gaugeFn q * (gaugeFn q')⁻¹)

variable {Y : Set ComplexTwoSpace} {R : ComplexTwoSpace → ComplexTwoSpace → Prop} {G : Type} [Group G]

def StandardHolonomyWithJump.jump (D : StandardHolonomyWithJump Y R G) (p p' : ComplexTwoSpace) : G := D.gaugeFn p * (D.gaugeFn p')⁻¹

def StandardHolonomyWithJump.JumpsInDoubleCoset (D : StandardHolonomyWithJump Y R G) (f : RelatedPairFamily Y R) (x : G) : Prop :=
  ∀ p p' d, f.HasPair p p' d → ∃ g ∈ D.tuple.vertexSubgroup, ∃ g' ∈ D.tuple.vertexSubgroup, D.jump p p' = g * x * g'

def StandardHolonomyWithJump.IsFlatOn (D : StandardHolonomyWithJump Y R G) (S : Set ComplexTwoSpace) : Prop :=
  ∃ lam : ComplexTwoSpace → G, (∀ p ∈ S, ∀ p' ∈ S, R p p' → lam p = lam p') ∧
    ∀ ⦃p q : ↥genericLocus⦄ (γ : Path p q), (∀ t, (γ t).1 ∈ Y ∧ (γ t).1 ∈ S) →
      D.holonomy.toFun γ = D.gaugeFn p * (lam p)⁻¹ * (D.gaugeFn q * (lam q)⁻¹)⁻¹

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {c : TubularInvolution X}
abbrev FundamentalPiece.JumpHolonomy (S : FundamentalPiece c) (G : Type) [Group G] := StandardHolonomyWithJump (offFixedLocus c S.piece S.map) (SameQuotientImage c S.map) G
end

def JumpRelationsOneFour : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [ChartedSpace RealFourSpace X] (c : TubularInvolution X) (S : FundamentalPiece c)
    (G : Type) [Group G] (D : S.JumpHolonomy G), ∃ s : G, D.JumpsInDoubleCoset S.faceGluingOneFour s ∧
    IsConjBy D.tuple.vertexSubgroup (s⁻¹ * twistOneFour D.tuple.second D.tuple.fourth D.tuple.fifth * s) (twistTwoFour D.tuple.first D.tuple.second D.tuple.third D.tuple.fourth) ∧
    IsConjBy D.tuple.vertexSubgroup (s⁻¹ * D.tuple.fourth * s) D.tuple.fifth⁻¹ ∧
    IsConjBy D.tuple.vertexSubgroup (s⁻¹ * (D.tuple.fifth * (twistOneFour D.tuple.second D.tuple.fourth D.tuple.fifth)⁻¹ * (twistOneFour D.tuple.second D.tuple.fourth D.tuple.fifth)⁻¹) * s)
      D.tuple.third⁻¹

def JumpRelationsFourFive : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [ChartedSpace RealFourSpace X] (c : TubularInvolution X) (S : FundamentalPiece c)
    (G : Type) [Group G] (D : S.JumpHolonomy G), ∃ t : G, D.JumpsInDoubleCoset S.faceGluingFourFive t⁻¹ ∧
    t⁻¹ * D.tuple.third * t = (twistFourFive D.tuple.third D.tuple.fourth D.tuple.fifth)⁻¹ ∧ t⁻¹ * D.tuple.second * t = D.tuple.second ∧
    t⁻¹ * (twistThreeFour D.tuple.first D.tuple.third D.tuple.fourth * D.tuple.third⁻¹) * t = twistOneThreeInFaceFourFive D.tuple.first D.tuple.second D.tuple.third D.tuple.fourth D.tuple.fifth

def FoldRelations {G : Type} [Group G] (j α β μ : G) : Prop :=
  j⁻¹ * α * j = α * β ∧ j⁻¹ * β * j = β⁻¹ ∧ j⁻¹ * μ * j = μ ∧ j * j = μ⁻¹

def FoldJumpRelations : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [ChartedSpace RealFourSpace X] (c : TubularInvolution X) (S : FundamentalPiece c)
    (G : Type) [Group G] (D : S.JumpHolonomy G) (s : G), D.JumpsInDoubleCoset S.faceGluingOneFour s → ∃ j j' : G,
    D.JumpsInDoubleCoset S.faceGluingTwoFive j ∧ D.JumpsInDoubleCoset S.faceGluingThreeFive j' ∧
    FoldRelations j (D.tuple.evalWord [4, 5, 2, 4, -2, -5, -4, -1, -4, -3, -2, -5, -4]) (D.tuple.evalWord [4, 5, 2])
      (D.tuple.evalWord [4]) ∧
    FoldRelations j' (D.tuple.evalWord [4, 5, 2]) (D.tuple.evalWord [-2, -5, -4, 5, -1]) (D.tuple.evalWord [-5]) ∧
    ∃ g1 ∈ D.tuple.vertexSubgroup, ∃ g2 ∈ D.tuple.vertexSubgroup, j' = g1 * s⁻¹ * g2 * j * g2⁻¹ * s * g1⁻¹

def CyclicOfJumpsGenerate : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [ChartedSpace RealFourSpace X] (c : TubularInvolution X) (S : FundamentalPiece c)
    (G : Type) [Group G] (D : S.JumpHolonomy G), (∀ i t, D.IsFlatOn (cellSliceSet c S.map (S.cellChart i) t)) →
    (∀ L : Subgroup G, D.tuple.vertexSubgroup ≤ L → (∀ p ∈ offFixedLocus c S.cornerFreePart S.map, ∀ p' ∈ offFixedLocus c S.cornerFreePart S.map,
      SameQuotientImage c S.map p p' → D.jump p p' ∈ L) → L = ⊤) →
    ∃ j : G, (∀ y, y ∈ Subgroup.zpowers j) ∧ D.JumpsInDoubleCoset S.faceGluingTwoFive j ∧
      D.tuple.first = D.tuple.third⁻¹ ∧ D.tuple.second = 1 ∧ D.tuple.fourth = D.tuple.third ∧ D.tuple.fifth = D.tuple.third⁻¹

def MeridianExponents : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [ChartedSpace RealFourSpace X] (c : TubularInvolution X) (S : FundamentalPiece c)
    (G : Type) [Group G] (D : S.JumpHolonomy G) (j : G), (∀ i t, D.IsFlatOn (cellSliceSet c S.map (S.cellChart i) t)) → (∀ y, y ∈ Subgroup.zpowers j) → D.JumpsInDoubleCoset S.faceGluingTwoFive j →
    D.tuple.first = D.tuple.third⁻¹ → D.tuple.second = 1 → D.tuple.fourth = D.tuple.third → D.tuple.fifth = D.tuple.third⁻¹ →
    ∃ ζ : G, (∀ y, y ∈ Subgroup.zpowers ζ) ∧
      (∀ (p p' : ↥genericLocus) (γ : Path p p') (β : C(I, ComplexTwoSpace)) (d : ℝ), (∀ t, (γ t).1 = β t) →
        S.faceGluingOneThree.HasPair p p' d → IsArgChangePath β (offFixedLocus c S.piece S.map) p p' d → D.holonomy.toFun γ * D.jump p' p = ζ⁻¹) ∧
      ∀ (c1 c2 e1 e2 p15 p45 : ↥genericLocus) (γ0 : Path e2 e1) (γ1 : Path c1 p15) (γ2 : Path p45 c2)
        (β0 β1 β2 : C(I, ComplexTwoSpace)) (d1 d2 d3 b0 b1 b2 : ℝ), (∀ t, (γ0 t).1 = β0 t) →
        (∀ t, (γ1 t).1 = β1 t) → (∀ t, (γ2 t).1 = β2 t) →
        S.faceGluingOneFour.HasPair c1 e1 d1 → S.faceGluingOneFour.HasPair c2 e2 d2 → S.faceGluingFourFive.HasPair p45 p15 d3 →
        IsArgChangePath β0 (offFixedLocus c S.piece S.map) e2 e1 b0 → IsArgChangePath β1 (offFixedLocus c S.piece S.map) c1 p15 b1 →
        IsArgChangePath β2 (offFixedLocus c S.piece S.map) p45 c2 b2 →
        b0 - d1 + b1 - d3 + b2 + d2 = 2 * Real.pi * S.circleLoopDegree →
        D.holonomy.toFun γ0 * D.jump e1 c1 * D.holonomy.toFun γ1 * D.jump p15 p45 * D.holonomy.toFun γ2 * D.jump c2 e2 = ζ ^ S.baseMeridianExponent

def FillingHolonomyHasJumps : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [ChartedSpace RealFourSpace X] [ClosedFourManifold X] (c : TubularInvolution X) (S : FundamentalPiece c)
    (A : Matrix (Fin 2) (Fin 2) ℤ) (Sg : Type) [TopologicalSpace Sg] [ChartedSpace RealFourSpace Sg]
    [ClosedFourManifold Sg] (Fl : QuotientFilling c A Sg), PathConnectedSpace ↥(zeroSectionTorus Fl.solidTorusMap)ᶜ ∧
    ∀ (G : Type) [Group G] (H : Holonomy ↥(zeroSectionTorus Fl.solidTorusMap)ᶜ G), ∃ D : S.JumpHolonomy G,
      (∀ ⦃p q : ↥genericLocus⦄ (γ : Path p q) ⦃a b : ↥(zeroSectionTorus Fl.solidTorusMap)ᶜ⦄ (δ : Path a b),
        (∀ t, (γ t).1 ∈ offFixedLocus c S.piece S.map ∧ (δ t).1 = Fl.quotientMap (S.map (γ t).1)) →
        D.holonomy.toFun γ = D.gaugeFn p * H.toFun δ * (D.gaugeFn q)⁻¹) ∧
      (∀ i t, D.IsFlatOn (cellSliceSet c S.map (S.cellChart i) t)) ∧
      ∀ L : Subgroup G, D.tuple.vertexSubgroup ≤ L → (∀ p ∈ offFixedLocus c S.cornerFreePart S.map, ∀ p' ∈ offFixedLocus c S.cornerFreePart S.map,
        SameQuotientImage c S.map p p' → D.jump p p' ∈ L) → ∀ p ∈ offFixedLocus c S.piece S.map, ∀ (a : ↥(zeroSectionTorus Fl.solidTorusMap)ᶜ)
        (δ : Path a a), a.1 = Fl.quotientMap (S.map p) → D.gaugeFn p * H.toFun δ * (D.gaugeFn p)⁻¹ ∈ L

end FourManifoldQuotient
