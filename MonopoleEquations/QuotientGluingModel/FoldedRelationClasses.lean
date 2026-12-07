import MonopoleEquations.QuotientGluingModel.GluingClassesFiniteness
import MonopoleEquations.QuotientGluingModel.NormalizedGluingMaps
open Set FourManifoldQuotient
namespace MonopoleEquations.FoldedRelationClasses

variable {ι : Type}

theorem foldedRel_finite_ncard_le_two_mul {U : ι → Set ComplexTwoSpace} {R Φ : ι × ComplexTwoSpace → ι × ComplexTwoSpace → Prop} {h : ι × ComplexTwoSpace → ℝ}
    (hE : IsEtaleEquivalence U R) (hF : IsFoldingInvolution U R Φ h) {n : ℕ}
    (hn : ∀ a, {b | R a b}.Finite ∧ {b | R a b}.ncard ≤ n) (a : ι × ComplexTwoSpace) :
    {b | FoldedRel R Φ a b}.Finite ∧ {b | FoldedRel R Φ a b}.ncard ≤ 2 * n := by
  by_cases hw : ∃ a' b', R a a' ∧ Φ a' b'
  · obtain ⟨a₀, b₀, ha₀, hΦ₀⟩ := hw
    have hsub : {b | FoldedRel R Φ a b} ⊆ {b | R a b} ∪ {b | R b₀ b} := by
      rintro b (hb | ⟨a', b', ha', hΦ, hb⟩)
      · exact Or.inl hb
      · exact Or.inr (hE.trans _ _ _
          (hF.rel_of_fold_of_rel _ _ _ _ hΦ₀ hΦ (hE.trans _ _ _ (hE.symm _ _ ha₀) ha')) hb)
    have hfin : ({b | R a b} ∪ {b | R b₀ b}).Finite := (hn a).1.union (hn b₀).1
    refine ⟨hfin.subset hsub, ?_⟩
    calc {b | FoldedRel R Φ a b}.ncard ≤ ({b | R a b} ∪ {b | R b₀ b}).ncard :=
          ncard_le_ncard hsub hfin
      _ ≤ {b | R a b}.ncard + {b | R b₀ b}.ncard := ncard_union_le _ _
      _ ≤ 2 * n := by have := (hn a).2; have := (hn b₀).2; omega
  · have hsub : {b | FoldedRel R Φ a b} ⊆ {b | R a b} := by
      rintro b (hb | ⟨a', b', ha', hΦ, -⟩)
      · exact hb
      · exact absurd ⟨a', b', ha', hΦ⟩ hw
    refine ⟨(hn a).1.subset hsub, ?_⟩
    have := ncard_le_ncard hsub (hn a).1
    have := (hn a).2
    omega

theorem identityRel_finite_ncard_le_one (U : ι → Set ComplexTwoSpace) (a : ι × ComplexTwoSpace) :
    {b | IdentityRel U a b}.Finite ∧ {b | IdentityRel U a b}.ncard ≤ 1 := by
  have hsub : {b | IdentityRel U a b} ⊆ {a} := by
    rintro b ⟨-, rfl⟩
    rfl
  refine ⟨(finite_singleton a).subset hsub, ?_⟩
  simpa using ncard_le_ncard hsub (finite_singleton a)

theorem reflTransGen_of_foldedRel {R Φ S : ι × ComplexTwoSpace → ι × ComplexTwoSpace → Prop}
    (hR : ∀ a b, R a b → Relation.ReflTransGen S a b) (hΦ : ∀ a b, Φ a b → S a b)
    (a b : ι × ComplexTwoSpace) (hab : FoldedRel R Φ a b) : Relation.ReflTransGen S a b := by
  rcases hab with hab | ⟨a', b', ha', hs, hb⟩
  · exact hR _ _ hab
  · exact ((hR _ _ ha').tail (hΦ _ _ hs)).trans (hR _ _ hb)

end MonopoleEquations.FoldedRelationClasses

namespace MonopoleEquations.BubbleGluing
open MonopoleEquations.FoldedRelationClasses

theorem gluingClassesFiniteAndGenerated [Fact PairGluingIsFolding] [Fact FoldGluingIsFolding] [Fact SectorGluingSymmIsFolding] [Fact TopologicalPropertiesHold] [Fact FourManifoldQuotient.EtalePreservedByFolding] :
    GluingClassesFiniteAndGenerated := by
  intro g hg a
  have hS : FourManifoldQuotient.EtalePreservedByFolding := Fact.out
  have f1 : IsFoldingInvolution g.pieceDomain (IdentityRel g.pieceDomain) g.PairGluingSymm g.pairGluingCutoff := (Fact.out : PairGluingIsFolding) g hg
  have f2 : IsFoldingInvolution g.pieceDomain g.RelAfterWalls g.FoldGluing g.foldCutoff := (Fact.out : FoldGluingIsFolding) g hg
  have f3 : IsFoldingInvolution g.pieceDomain g.RelAfterFolds g.SectorGluingSymm g.sectorCutoff := (Fact.out : SectorGluingSymmIsFolding) g hg
  have e0 : IsEtaleEquivalence g.pieceDomain (IdentityRel g.pieceDomain) := hS.1 _ _ ((Fact.out : TopologicalPropertiesHold) g hg).isOpen_pieceDomain
  have e1 : IsEtaleEquivalence g.pieceDomain g.RelAfterWalls := hS.2 _ _ _ _ _ e0 f1
  have e2 : IsEtaleEquivalence g.pieceDomain g.RelAfterFolds := hS.2 _ _ _ _ _ e1 f2
  have c1 : ∀ a, {b | g.RelAfterWalls a b}.Finite ∧ {b | g.RelAfterWalls a b}.ncard ≤ 2 * 1 :=
    foldedRel_finite_ncard_le_two_mul e0 f1 (identityRel_finite_ncard_le_one g.pieceDomain)
  have c2 : ∀ a, {b | g.RelAfterFolds a b}.Finite ∧ {b | g.RelAfterFolds a b}.ncard ≤ 2 * (2 * 1) :=
    foldedRel_finite_ncard_le_two_mul e1 f2 c1
  have c3 : ∀ a, {b | g.RelAfterSectors a b}.Finite ∧ {b | g.RelAfterSectors a b}.ncard ≤ 2 * (2 * (2 * 1)) :=
    foldedRel_finite_ncard_le_two_mul e2 f3 c2
  let S : LabeledPiece × ComplexTwoSpace → LabeledPiece × ComplexTwoSpace → Prop := fun x y => g.PairGluingSymm x y ∨ g.FoldGluing x y ∨ g.SectorGluingSymm x y
  have h0 : ∀ a b, IdentityRel g.pieceDomain a b → Relation.ReflTransGen S a b := by
    rintro a b ⟨-, rfl⟩
    exact Relation.ReflTransGen.refl
  have h1 : ∀ a b, g.RelAfterWalls a b → Relation.ReflTransGen S a b :=
    reflTransGen_of_foldedRel h0 (fun _ _ h => Or.inl h)
  have h2 : ∀ a b, g.RelAfterFolds a b → Relation.ReflTransGen S a b :=
    reflTransGen_of_foldedRel h1 (fun _ _ h => Or.inr (Or.inl h))
  have h3 : ∀ a b, g.RelAfterSectors a b → Relation.ReflTransGen S a b :=
    reflTransGen_of_foldedRel h2 (fun _ _ h => Or.inr (Or.inr h))
  exact ⟨(c3 a).1, (c3 a).2, h3 a⟩

instance instFactGluingClassesFiniteAndGenerated
    [Fact PairGluingIsFolding] [Fact FoldGluingIsFolding] [Fact SectorGluingSymmIsFolding] [Fact TopologicalPropertiesHold] [Fact FourManifoldQuotient.EtalePreservedByFolding] : Fact GluingClassesFiniteAndGenerated :=
  ⟨gluingClassesFiniteAndGenerated⟩

end MonopoleEquations.BubbleGluing
