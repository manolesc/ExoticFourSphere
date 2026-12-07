import MonopoleEquations.QuotientGluingModel.NormalizedGluingMaps
import FourManifoldQuotient.EtaleQuotientGluing.QuotientInvolutionMap
open scoped Manifold ContDiff Topology
open Set FourManifoldQuotient

noncomputable section
namespace MonopoleEquations
namespace GluingSwapInvariance
open MonopoleEquations.BubbleGluing

def IsSwapInvariant (R : LabeledPiece × ComplexTwoSpace → LabeledPiece × ComplexTwoSpace → Prop) : Prop := ∀ i j u v, R (i, u) (j, v) → R (swapLabel i, u) (swapLabel j, v)

theorem pieceDomain_swapLabel (g : GluingData) (i : LabeledPiece) : g.pieceDomain (swapLabel i) = g.pieceDomain i := by
  rcases i with ⟨_ | _ | _, _⟩ <;> rfl

theorem isSwapInvariant_identityRel (g : GluingData) : IsSwapInvariant (IdentityRel g.pieceDomain) := by
  intro i j u v h
  obtain ⟨h1, h2⟩ := h
  simp only [Prod.mk.injEq] at h2
  obtain ⟨rfl, rfl⟩ := h2
  exact ⟨by rw [pieceDomain_swapLabel]; exact h1, rfl⟩

theorem isSwapInvariant_foldedRel {R Φ : LabeledPiece × ComplexTwoSpace → LabeledPiece × ComplexTwoSpace → Prop} (hR : IsSwapInvariant R) (hΦ : IsSwapInvariant Φ) :
    IsSwapInvariant (FoldedRel R Φ) := by
  intro i j u v h
  rcases h with h | ⟨⟨i', u'⟩, ⟨j', v'⟩, h1, h2, h3⟩
  · exact Or.inl (hR _ _ _ _ h)
  · exact Or.inr ⟨(swapLabel i', u'), (swapLabel j', v'), hR _ _ _ _ h1, hΦ _ _ _ _ h2, hR _ _ _ _ h3⟩

theorem not_eq_xor_not_of_eq_xor (a b fl : Bool) (h : b = xor a fl) : (!b) = xor (!a) fl := by
  subst h; cases a <;> cases fl <;> rfl

theorem isSwapInvariant_tubeGluing (g : GluingData) (D D' : TubeFace) (fl : Bool) (W : ComplexTwoSpace → ComplexTwoSpace → Prop) : IsSwapInvariant (g.TubeGluing D D' fl W) := by
  intro i j u v h
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact ⟨h1, h2, not_eq_xor_not_of_eq_xor _ _ _ h3, h4⟩

theorem isSwapInvariant_or {R S : LabeledPiece × ComplexTwoSpace → LabeledPiece × ComplexTwoSpace → Prop} (hR : IsSwapInvariant R) (hS : IsSwapInvariant S) :
    IsSwapInvariant (fun a b => R a b ∨ S a b) := by
  intro i j u v h
  rcases h with h | h
  · exact Or.inl (hR _ _ _ _ h)
  · exact Or.inr (hS _ _ _ _ h)

theorem isSwapInvariant_flip {R : LabeledPiece × ComplexTwoSpace → LabeledPiece × ComplexTwoSpace → Prop} (hR : IsSwapInvariant R) : IsSwapInvariant (fun a b => R b a) := by
  intro i j u v h
  exact hR _ _ _ _ h

theorem isSwapInvariant_sectorGluing (g : GluingData) : IsSwapInvariant g.SectorGluing := by
  intro i j u v h
  obtain ⟨s, h1, h2, h3, h4⟩ := h
  exact ⟨s, h1, h2, not_eq_xor_not_of_eq_xor _ _ _ h3, h4⟩

theorem isSwapInvariant_relAfterSectors (g : GluingData) : IsSwapInvariant g.RelAfterSectors := by
  have h1 : IsSwapInvariant g.PairGluing := isSwapInvariant_or (isSwapInvariant_tubeGluing _ _ _ _ _) (isSwapInvariant_tubeGluing _ _ _ _ _)
  have hP1 : IsSwapInvariant g.PairGluingSymm := isSwapInvariant_or h1 (isSwapInvariant_flip h1)
  have hfold : IsSwapInvariant g.FoldGluing :=
    isSwapInvariant_or (isSwapInvariant_tubeGluing _ _ _ _ _) (isSwapInvariant_or (isSwapInvariant_tubeGluing _ _ _ _ _) (isSwapInvariant_or (isSwapInvariant_tubeGluing _ _ _ _ _) (isSwapInvariant_tubeGluing _ _ _ _ _)))
  have hP3 : IsSwapInvariant g.SectorGluingSymm := isSwapInvariant_or (isSwapInvariant_sectorGluing g) (isSwapInvariant_flip (isSwapInvariant_sectorGluing g))
  exact isSwapInvariant_foldedRel (isSwapInvariant_foldedRel (isSwapInvariant_foldedRel (isSwapInvariant_identityRel g) hP1) hfold) hP3

theorem one_one_mem_endDomain (g : GluingData) : ((1 : ℂ), (1 : ℂ)) ∈ g.endDomain := by
  simp [GluingData.endDomain, GluingData.scaledLogNormRadius, GluingData.scaledLogNorm, logNorm]

end GluingSwapInvariance

namespace BubbleGluing
open MonopoleEquations.GluingSwapInvariance in
theorem existsQuotientManifoldWithInvolution [Fact EtalePreservedByFolding] [Fact ExistsClosedManifoldQuotient] [Fact TopologicalPropertiesHold] [Fact PairGluingIsFolding] [Fact FoldGluingIsFolding]
    [Fact SectorGluingSymmIsFolding] [Fact CompactPiecesSaturate] : ExistsQuotientManifoldWithInvolution := by
  intro g hg
  have hU : ∀ i, IsOpen (g.pieceDomain i) := ((Fact.out : TopologicalPropertiesHold) g hg).isOpen_pieceDomain
  have E0 : IsEtaleEquivalence g.pieceDomain (IdentityRel g.pieceDomain) := (Fact.out : EtalePreservedByFolding).1 LabeledPiece g.pieceDomain hU
  have E1 : IsEtaleEquivalence g.pieceDomain g.RelAfterWalls := (Fact.out : EtalePreservedByFolding).2 _ _ _ _ _ E0 ((Fact.out : PairGluingIsFolding) g hg)
  have E2 : IsEtaleEquivalence g.pieceDomain g.RelAfterFolds := (Fact.out : EtalePreservedByFolding).2 _ _ _ _ _ E1 ((Fact.out : FoldGluingIsFolding) g hg)
  have E3 : IsEtaleEquivalence g.pieceDomain g.RelAfterSectors := (Fact.out : EtalePreservedByFolding).2 _ _ _ _ _ E2 ((Fact.out : SectorGluingSymmIsFolding) g hg)
  have hne : ∃ i, (g.pieceDomain i).Nonempty := ⟨(.firstEnd, false), _, one_one_mem_endDomain g⟩
  obtain ⟨Y, iT, iC, iM, iS, e, hP⟩ :=
    (Fact.out : ExistsClosedManifoldQuotient) LabeledPiece g.pieceDomain g.RelAfterSectors E3 hne ⟨g.compactPiece, (Fact.out : CompactPiecesSaturate) g hg⟩
  obtain ⟨τ, hτ, hτe⟩ := FourManifoldQuotient.QuotientInvolution.exists_contMDiff_quotient_map_of_swap hP hU swapLabel (pieceDomain_swapLabel g) (isSwapInvariant_relAfterSectors g)
  exact ⟨E3, Y, iT, iC, iM, iS, e, τ, hP, hτ, hτe⟩

instance instFactExistsQuotientManifoldWithInvolution
    [Fact EtalePreservedByFolding] [Fact ExistsClosedManifoldQuotient] [Fact TopologicalPropertiesHold] [Fact PairGluingIsFolding] [Fact FoldGluingIsFolding]
    [Fact SectorGluingSymmIsFolding] [Fact CompactPiecesSaturate] : Fact ExistsQuotientManifoldWithInvolution := ⟨existsQuotientManifoldWithInvolution⟩

end BubbleGluing
end MonopoleEquations
