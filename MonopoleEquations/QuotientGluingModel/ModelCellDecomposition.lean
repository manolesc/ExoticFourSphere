import MonopoleEquations.QuotientGluingModel.LogNormShellHomology
import MonopoleEquations.QuotientGluingModel.MiddlePieceCutoffs

open scoped Manifold ContDiff Topology
open Set Metric FourManifoldQuotient MonopoleEquations.BubbleGluing

noncomputable section
namespace MonopoleEquations
namespace ModelCellDecomposition

theorem scaledLogNorm_circle_mul (g : GluingData) (u : Circle) (z : ℂ) : g.scaledLogNorm ((u : ℂ) * z) = g.scaledLogNorm z := by
  simp [GluingData.scaledLogNorm, logNorm, Circle.norm_coe]

def endDomainRadiusLe (g : GluingData) : Set ComplexTwoSpace := {κ ∈ g.endDomain | g.scaledLogNormRadius κ ≤ 35}

theorem isRotationInvariant_endDomain (g : GluingData) : IsRotationInvariant g.endDomain := by
  intro p hp
  refine ⟨hp.1, fun u => ⟨mul_ne_zero (Circle.coe_ne_zero u) hp.1, hp.2.1, ?_⟩⟩
  show ‖((g.scaledLogNorm ((u : ℂ) * p.1), g.scaledLogNorm p.2) : ℝ × ℝ)‖ < 40
  rw [scaledLogNorm_circle_mul]; exact hp.2.2

theorem isRotationInvariant_endDomain_sdiff_endDomainRadiusLe (g : GluingData) : IsRotationInvariant (g.endDomain \ endDomainRadiusLe g) := by
  rintro p ⟨hp, hpZ⟩
  refine ⟨hp.1, fun u => ⟨(isRotationInvariant_endDomain g p hp).2 u, fun h => hpZ ⟨hp, ?_⟩⟩⟩
  have := h.2
  change ‖((g.scaledLogNorm ((u : ℂ) * p.1), g.scaledLogNorm p.2) : ℝ × ℝ)‖ ≤ 35 at this
  rw [scaledLogNorm_circle_mul] at this; exact this

theorem scaledLogNormRadius_eq_scaledLogSupNorm (g : GluingData) (κ : ComplexTwoSpace) : g.scaledLogNormRadius κ = scaledLogSupNorm g.heightUnit κ := rfl

theorem endDomain_sdiff_endDomainRadiusLe_eq_logNormShell (g : GluingData) : g.endDomain \ endDomainRadiusLe g = logNormShell g.heightUnit := by
  ext κ
  simp only [GluingData.endDomain, endDomainRadiusLe, logNormShell, mem_sdiff, mem_ofPred_eq, not_and, not_le, scaledLogNormRadius_eq_scaledLogSupNorm]
  constructor
  · rintro ⟨⟨h1, h2, h3⟩, h4⟩; exact ⟨h1, h2, h4 ⟨h1, h2, h3⟩, h3⟩
  · rintro ⟨h1, h2, h3, h4⟩; exact ⟨⟨h1, h2, h4⟩, fun _ => h3⟩

section
variable {g : GluingData} {C : FixedCurveCollar g} {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X]

theorem middleImage_eq_compl_iUnion_image (M : QuotientModel g C X) (hCl : g.RelClassDescription) (hF3 : IsFoldingInvolution g.pieceDomain g.RelAfterFolds g.SectorGluingSymm g.sectorCutoff)
    (hCS : ∀ b : LabeledPiece × ComplexTwoSpace, b.1.1 ≠ .middle → b.2 ∈ g.endDomain → 30 < g.scaledLogNormRadius b.2 → ∃ a, g.SectorGluing a b ∧ a.2 ∈ g.setOfLogRadiusGe 0) :
    M.middleImage = univ \ ⋃ i : {i : LabeledPiece // i.1 ≠ .middle}, M.pieceMap i.1 '' endDomainRadiusLe g := by
  ext x
  rw [mem_middleImage_iff M hCl hF3 hCS]
  simp only [mem_sdiff, mem_univ, true_and, mem_iUnion, not_exists, mem_image, not_and]
  constructor
  · intro H i κ hκ; exact H i.1 i.2 κ hκ.1 hκ.2
  · intro H i hi κ hκ h35; exact H ⟨i, hi⟩ κ ⟨hκ, h35⟩

theorem isOpen_middleImage (M : QuotientModel g C X) (hCl : g.RelClassDescription) (hU : ∀ i, IsOpen (g.pieceDomain i)) :
    IsOpen M.middleImage := by
  rw [isOpen_iff_forall_mem_open]
  rintro x ⟨⟨⟨p, b⟩, u⟩, haM, ha3, -, rfl⟩
  obtain ⟨hp, hu⟩ := haM
  simp only at hp hu; subst hp
  have hMt : IsOpen g.middleDomain := by simpa [GluingData.pieceDomain] using hU (.middle, b)
  refine ⟨M.pieceMap (.middle, b) '' (g.middleDomain ∩ (fun v => g.sectorCutoff ((.middle, b), v)) ⁻¹' Ioi 0), ?_, ?_, ⟨u, ⟨hu, ha3⟩, rfl⟩⟩
  · rintro _ ⟨v, ⟨hv, hv3⟩, rfl⟩; exact ⟨((.middle, b), v), ⟨rfl, hv⟩, hv3, trivial, rfl⟩
  · exact isOpen_image_of_isLocalDiffeomorphAt (S := g.middleDomain) (fun v hv => M.isQuotientPresentation.isLocalDiffeomorphAt (.middle, b) v hv)
      ((hCl.continuousOn_sectorCutoff b).isOpen_inter_preimage hMt isOpen_Ioi) inter_subset_left
end

theorem transferUnivToOuterImage_holds [Fact FourManifoldQuotient.RotationInvariantExcision] [Fact BubbleGluing.AdmissibleRelClassDescription] [Fact BubbleGluing.SectorGluingSymmIsFolding] [Fact BubbleGluing.SectorGluingSurjective] [Fact BubbleGluing.TopologicalPropertiesHold]
    [Fact BubbleGluing.ParameterBoundsHold] [Fact FourManifoldQuotient.AlternatingRankSumBasicProperties] [Fact FourManifoldQuotient.AlternatingRankSumProdCircleZero] : BubbleGluing.TransferUnivToOuterImage := by
  intro g hg C X _ _ _ M
  have hCl := (Fact.out : BubbleGluing.AdmissibleRelClassDescription) g hg
  have hF3 := (Fact.out : BubbleGluing.SectorGluingSymmIsFolding) g hg
  have hCS := (Fact.out : BubbleGluing.SectorGluingSurjective) g hg
  have hU := ((Fact.out : BubbleGluing.TopologicalPropertiesHold) g hg).isOpen_pieceDomain
  have hr : g.heightUnit ≠ 0 := by
    have := ((Fact.out : BubbleGluing.ParameterBoundsHold) g hg).depth_ge
    unfold GluingData.heightUnit; positivity
  have hKd : IsOpen g.endDomain := by simpa [GluingData.pieceDomain] using hU (.firstEnd, true)
  have key : ∀ a b : LabeledPiece × ComplexTwoSpace, a.1.1 ≠ .middle → b.1.1 ≠ .middle → a.2 ∈ g.endDomain → b.2 ∈ g.endDomain →
      M.pieceMap a.1 a.2 = M.pieceMap b.1 b.2 → a = b := fun a b ha hb haK hbK he =>
    eq_of_relAfterSectors_of_ne_middle hCl ha hb ((pieceMap_eq_iff_relAfterSectors M (by rw [pieceDomain_eq_endDomain_of_ne_middle ha]; exact haK) (by rw [pieceDomain_eq_endDomain_of_ne_middle hb]; exact hbK)).1 he)
  have P := (Fact.out : FourManifoldQuotient.RotationInvariantExcision).2 X univ M.middleImage {i : LabeledPiece // i.1 ≠ .middle} (fun i => M.pieceMap i.1)
    (fun _ => g.endDomain) (fun _ => endDomainRadiusLe g) isOpen_univ (isOpen_middleImage M hCl hU) (middleImage_eq_compl_iUnion_image M hCl hF3 hCS)
    (fun i => ⟨fun κ hκ => hκ.1, isRotationInvariant_endDomain g, isRotationInvariant_endDomain_sdiff_endDomainRadiusLe g, subset_univ _,
      isOpenEmbedding_restrict_of_injOn hKd (fun u hu => M.isQuotientPresentation.isLocalDiffeomorphAt i.1 u (by rw [pieceDomain_eq_endDomain_of_ne_middle i.2]; exact hu))
        (fun u hu v hv he => congrArg Prod.snd (key (i.1, u) (i.1, v) i.2 i.2 hu hv he))⟩)
    (fun i j hij => by
      rw [Set.disjoint_left]
      rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, he⟩
      exact hij (Subtype.ext (congrArg Prod.fst (key (i.1, u) (j.1, v) i.2 j.2 hu hv he.symm))))
  exact P.1 (fun _ => (endDomain_sdiff_endDomainRadiusLe_eq_logNormShell g) ▸ hasFiniteHomology_logNormShell (Fact.out : FourManifoldQuotient.AlternatingRankSumBasicProperties) (Fact.out : FourManifoldQuotient.AlternatingRankSumProdCircleZero) hr)

theorem alternatingRankSumFour_holds [Fact BubbleGluing.TransferUnivToOuterImage] [Fact BubbleGluing.TransferOuterImageToRestricted] [Fact BubbleGluing.TransferToFoldCutoffPosImage] [Fact BubbleGluing.TransferToFoldPairCutoffPosImage]
    [Fact BubbleGluing.FoldPairImageRankSumDouble] [Fact BubbleGluing.PositiveCutoffLocusAlternatingRankSum] [Fact FourManifoldQuotient.QuotientFillingAlternatingRankSum] [Fact FourManifoldQuotient.AlternatingRankSumBasicProperties] : BubbleGluing.AlternatingRankSumFour := by
  intro g hg C X _ _ _ M
  have hB : AlternatingRankSumBasicProperties := Fact.out
  have hX : HasFiniteHomology X := ((Fact.out : FourManifoldQuotient.QuotientFillingAlternatingRankSum).1 X).1
  have hU : HasFiniteHomology ↥(univ : Set X) := hasFiniteHomology_of_homeomorph hB (Homeomorph.Set.univ X).symm hX
  have s1 := (Fact.out : BubbleGluing.TransferUnivToOuterImage) g hg C X M
  have s2 := (Fact.out : BubbleGluing.TransferOuterImageToRestricted) g hg C X M
  have s3 := (Fact.out : BubbleGluing.TransferToFoldCutoffPosImage) g hg C X M
  have s4 := (Fact.out : BubbleGluing.TransferToFoldPairCutoffPosImage) g hg C X M
  have fa := (s1 hU).1
  have fb := (s2 fa).1
  have ff := (s3 fb).1
  have fd := (s4 ff).1
  obtain ⟨fP, hE⟩ := (Fact.out : BubbleGluing.FoldPairImageRankSumDouble) g hg C X M fd
  have cd := hE 2 ((Fact.out : BubbleGluing.PositiveCutoffLocusAlternatingRankSum) g hg fP)
  have cu := (s1 hU).2 _ ((s2 fa).2 _ ((s3 fb).2 _ ((s4 ff).2 _ cd)))
  have := hasAlternatingRankSum_of_homeomorph hB (Homeomorph.Set.univ X) cu
  norm_num at this
  exact this

end ModelCellDecomposition

namespace BubbleGluing

theorem transferUnivToOuterImage_holds [Fact FourManifoldQuotient.RotationInvariantExcision] [Fact BubbleGluing.AdmissibleRelClassDescription] [Fact BubbleGluing.SectorGluingSymmIsFolding] [Fact BubbleGluing.SectorGluingSurjective] [Fact BubbleGluing.TopologicalPropertiesHold]
    [Fact BubbleGluing.ParameterBoundsHold] [Fact FourManifoldQuotient.AlternatingRankSumBasicProperties] [Fact FourManifoldQuotient.AlternatingRankSumProdCircleZero] : BubbleGluing.TransferUnivToOuterImage := ModelCellDecomposition.transferUnivToOuterImage_holds

instance instFactTransferUnivToOuterImage
    [Fact FourManifoldQuotient.RotationInvariantExcision] [Fact BubbleGluing.AdmissibleRelClassDescription] [Fact BubbleGluing.SectorGluingSymmIsFolding] [Fact BubbleGluing.SectorGluingSurjective] [Fact BubbleGluing.TopologicalPropertiesHold]
    [Fact BubbleGluing.ParameterBoundsHold] [Fact FourManifoldQuotient.AlternatingRankSumBasicProperties] [Fact FourManifoldQuotient.AlternatingRankSumProdCircleZero] : Fact TransferUnivToOuterImage := ⟨transferUnivToOuterImage_holds⟩

theorem foldPairImageRankSumDouble_holds [Fact BubbleGluing.AdmissibleRelClassDescription] [Fact BubbleGluing.TopologicalPropertiesHold] [Fact FourManifoldQuotient.AlternatingRankSumBasicProperties] [Fact FourManifoldQuotient.AlternatingRankSumOpenUnionFormula] : BubbleGluing.FoldPairImageRankSumDouble :=
  ModelCellDecomposition.foldPairImageRankSumDouble

instance instFactFoldPairImageRankSumDouble
    [Fact BubbleGluing.AdmissibleRelClassDescription] [Fact BubbleGluing.TopologicalPropertiesHold] [Fact FourManifoldQuotient.AlternatingRankSumBasicProperties] [Fact FourManifoldQuotient.AlternatingRankSumOpenUnionFormula] : Fact FoldPairImageRankSumDouble := ⟨foldPairImageRankSumDouble_holds⟩

theorem alternatingRankSumFour_holds [Fact BubbleGluing.TransferUnivToOuterImage] [Fact BubbleGluing.TransferOuterImageToRestricted] [Fact BubbleGluing.TransferToFoldCutoffPosImage] [Fact BubbleGluing.TransferToFoldPairCutoffPosImage]
    [Fact BubbleGluing.FoldPairImageRankSumDouble] [Fact BubbleGluing.PositiveCutoffLocusAlternatingRankSum] [Fact FourManifoldQuotient.QuotientFillingAlternatingRankSum] [Fact FourManifoldQuotient.AlternatingRankSumBasicProperties] : BubbleGluing.AlternatingRankSumFour :=
  ModelCellDecomposition.alternatingRankSumFour_holds

instance instFactAlternatingRankSumFour
    [Fact BubbleGluing.TransferUnivToOuterImage] [Fact BubbleGluing.TransferOuterImageToRestricted] [Fact BubbleGluing.TransferToFoldCutoffPosImage] [Fact BubbleGluing.TransferToFoldPairCutoffPosImage]
    [Fact BubbleGluing.FoldPairImageRankSumDouble] [Fact BubbleGluing.PositiveCutoffLocusAlternatingRankSum] [Fact FourManifoldQuotient.QuotientFillingAlternatingRankSum] [Fact FourManifoldQuotient.AlternatingRankSumBasicProperties] : Fact AlternatingRankSumFour := ⟨alternatingRankSumFour_holds⟩

end BubbleGluing
end MonopoleEquations
