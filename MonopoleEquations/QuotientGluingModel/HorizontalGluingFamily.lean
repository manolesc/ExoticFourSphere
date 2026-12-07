import MonopoleEquations.QuotientGluingModel.HorizontalGluingFamilyBase
open scoped ComplexConjugate Real
open Set Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.HorizontalGluingFamily
open MonopoleEquations.BubbleGluing

variable {g : GluingData} {C : FixedCurveCollar g} {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [ClosedFourManifold X]

section
variable [Fact BubbleGluing.TubeCoordMembership] [Fact BubbleGluing.ClosedPieceMapCompatible] [Fact BubbleGluing.MiddleDomainPropertiesHold] [Fact BubbleGluing.GluingMapsAreStripGluingMaps] [Fact BubbleGluing.IsOrderFourSymmetry]
  (hg : g.IsAdmissible) (M : QuotientModel g C X) {p : Circle × ℂ} (hp : p ∈ familyBase M)
include hg hp

theorem horizontalGluingMap_circleProdPoint_mem_tubeStrip : horizontalGluingMap (circleProdPoint p) ∈ g.tubeStrip .horizontalNegDeck 1 ∧ g.scaledLogNorm (horizontalGluingMap (circleProdPoint p)).1 = 0 ∧ IsSmoothLocalDiffeomorphAt horizontalGluingMap (circleProdPoint p) :=
  horizontalGluingMap_mem_tubeStrip_of_mem_tubeStrip hg (circleProdPoint_mem_tubeStrip_horizontal hg M hp) (scaledLogNorm_circleProdPoint_fst g p)

theorem normalizedTubeChart_circleProdPoint_mem_middleDomain : g.normalizedTubeChart .horizontal (circleProdPoint p) ∈ g.middleDomain := ((Fact.out : BubbleGluing.ClosedPieceMapCompatible) g hg C X M).2.1 hp.2.1

theorem normalizedTubeChart_horizontalGluingMap_mem_middleDomain : horizontalGluingMap (circleProdPoint p) ∈ g.normalizedTubeDomain .horizontalNegDeck ∧ g.normalizedTubeChart .horizontalNegDeck (horizontalGluingMap (circleProdPoint p)) ∈ g.middleDomain :=
  mem_middleDomain_of_mem_tubeStrip hg (horizontalGluingMap_circleProdPoint_mem_tubeStrip hg M hp).1

theorem closedPieceMap_horizontalGluingMap_eq_involution : M.closedPieceMap (g.normalizedTubeChart .horizontalNegDeck (horizontalGluingMap (circleProdPoint p))) = M.tubularInvolution.involution (M.closedPieceMap (g.normalizedTubeChart .horizontal (circleProdPoint p))) :=
  closedPieceMap_eq_involution_of_horizontalGluingMap M (normalizedTubeChart_circleProdPoint_mem_middleDomain hg M hp) (normalizedTubeChart_horizontalGluingMap_mem_middleDomain hg M hp).2 hp.1 (normalizedTubeChart_horizontalGluingMap_mem_middleDomain hg M hp).1 rfl rfl
    (by rw [scaledLogNorm_circleProdPoint_fst]; norm_num) rfl

theorem normalizedTubeChart_circleProdPoint_mem_offFixedPiece : g.normalizedTubeChart .horizontal (circleProdPoint p) ∈ M.offFixedPiece := ⟨hp.2.1.1, hp.2.2⟩

theorem normalizedTubeChart_horizontalGluingMap_mem_offFixedPiece : g.normalizedTubeChart .horizontalNegDeck (horizontalGluingMap (circleProdPoint p)) ∈ M.offFixedPiece := by
  obtain ⟨hq, hlr, -⟩ := horizontalGluingMap_circleProdPoint_mem_tubeStrip hg M hp
  have h0 : p.2 ≠ 0 := hp.1.1
  have h1 : p.2 ≠ 1 := hp.1.2.1
  refine ⟨normalizedTubeChart_mem_setOfLogRadiusGe_zero hg hq hlr fun j => ?_, ?_⟩
  · rw [show (horizontalGluingMap (circleProdPoint p)).2 = conj p.2 from rfl, neighborOffset_horizontalNegDeck_conj]
    exact (cutLevel_horizontal_nonneg j).trans
      ((((Fact.out : BubbleGluing.TubeCoordMembership) g hg .horizontal (circleProdPoint p) (Circle.coe_ne_zero _) h0 h1).2.1
        (norm_circleProdPoint_fst p)).1 ⟨hp.1, hp.2.1⟩ j)
  · intro h
    rw [closedPieceMap_horizontalGluingMap_eq_involution hg M hp, M.tubularInvolution.involution_involution] at h
    exact hp.2.2 h.symm

theorem normalizedTubeChart_circleProdPoint_fst_ne_zero : (g.normalizedTubeChart .horizontal (circleProdPoint p)).1 ≠ 0 := (normalizedTubeChart_circleProdPoint_mem_middleDomain hg M hp).1.1
theorem normalizedTubeChart_horizontalGluingMap_fst_ne_zero : (g.normalizedTubeChart .horizontalNegDeck (horizontalGluingMap (circleProdPoint p))).1 ≠ 0 := (normalizedTubeChart_horizontalGluingMap_mem_middleDomain hg M hp).2.1.1

theorem neg_div_normalizedTubeChart_fst_mem_slitPlane : -(g.normalizedTubeChart .horizontalNegDeck (horizontalGluingMap (circleProdPoint p))).1 / (g.normalizedTubeChart .horizontal (circleProdPoint p)).1 ∈ slitPlane := by
  have hq := (normalizedTubeChart_horizontalGluingMap_mem_middleDomain hg M hp).1
  have h0 : p.2 ≠ 0 := hp.1.1
  have ea : (g.normalizedTubeChart .horizontal (circleProdPoint p)).1 =
      p.2 * (1 - (g.params.cutoffNearOne p.2 : ℂ) * horizontalZCoord g.params (g.fromNormalized .horizontal (circleProdPoint p)) / 2) := rfl
  have eb : (g.normalizedTubeChart .horizontalNegDeck (horizontalGluingMap (circleProdPoint p))).1 = -(conj p.2 *
      (1 - (g.params.cutoffNearOne (conj p.2) : ℂ) * horizontalZCoord g.params (g.fromNormalized .horizontalNegDeck (horizontalGluingMap (circleProdPoint p))) / 2))⁻¹ := by
    show (negInversionSymmetry (horizontalTubeChart g.params (g.fromNormalized .horizontalNegDeck (horizontalGluingMap (circleProdPoint p))))).1 = _
    rw [((Fact.out : BubbleGluing.IsOrderFourSymmetry).fst_apply _).1]; rfl
  rw [ea, eb]
  exact neg_div_mem_slitPlane_of_norm_sub_one_le _ _ _ h0
    (norm_one_sub_mul_div_two_sub_one_le _ (cutoffNearOne_mem_Icc _ _) _ (norm_horizontalZCoord_le_of_isSmall g.params hg.1.isSmall _ hp.1.2.2))
    (norm_one_sub_mul_div_two_sub_one_le _ (cutoffNearOne_mem_Icc _ _) _ (norm_horizontalZCoord_le_of_isSmall g.params hg.1.isSmall _ hq.2.2))

end

theorem continuousAt_normalizedTubeChart [Fact BubbleGluing.TubeStripPropertiesHold] (hg : g.IsAdmissible) (D : TubeFace) {p : ComplexTwoSpace} (hp : p ∈ g.normalizedTubeDomain D) :
    ContinuousAt (g.normalizedTubeChart D) p :=
  IsLocalDiffeomorphAt.contMDiffAt (((Fact.out : BubbleGluing.TubeStripPropertiesHold) g hg).isSmoothLocalDiffeomorphAt_normalizedTubeChart D p hp) |>.continuousAt

theorem continuous_circleProdPoint (M : QuotientModel g C X) : Continuous fun z : ↥(familyBase M) => circleProdPoint z.1 := by
  unfold circleProdPoint; fun_prop

section
variable [Fact BubbleGluing.TubeCoordMembership] [Fact BubbleGluing.ClosedPieceMapCompatible] [Fact BubbleGluing.TubeStripPropertiesHold] [Fact BubbleGluing.MiddleDomainPropertiesHold] [Fact BubbleGluing.GluingMapsAreStripGluingMaps]
  [Fact BubbleGluing.IsOrderFourSymmetry] (hg : g.IsAdmissible) (M : QuotientModel g C X)
include hg

theorem continuous_normalizedTubeChart_circleProdPoint : Continuous fun z : ↥(familyBase M) => g.normalizedTubeChart .horizontal (circleProdPoint z.1) :=
  continuous_iff_continuousAt.2 fun z =>
    ContinuousAt.comp (g := g.normalizedTubeChart .horizontal) (continuousAt_normalizedTubeChart hg .horizontal z.2.1) (continuous_circleProdPoint M).continuousAt

theorem continuous_normalizedTubeChart_horizontalGluingMap : Continuous fun z : ↥(familyBase M) => g.normalizedTubeChart .horizontalNegDeck (horizontalGluingMap (circleProdPoint z.1)) :=
  continuous_iff_continuousAt.2 fun z => by
    obtain ⟨-, -, hW⟩ := horizontalGluingMap_circleProdPoint_mem_tubeStrip hg M z.2
    have hq := (normalizedTubeChart_horizontalGluingMap_mem_middleDomain hg M z.2).1
    have hW' : ContinuousAt horizontalGluingMap (circleProdPoint z.1) := IsLocalDiffeomorphAt.contMDiffAt hW |>.continuousAt
    exact ContinuousAt.comp (g := g.normalizedTubeChart .horizontalNegDeck) (continuousAt_normalizedTubeChart hg .horizontalNegDeck hq)
      (ContinuousAt.comp (g := horizontalGluingMap) hW' (continuous_circleProdPoint M).continuousAt)

theorem continuous_pi_add_arg_neg_div : Continuous fun z : ↥(familyBase M) =>
    π + arg (-(g.normalizedTubeChart .horizontalNegDeck (horizontalGluingMap (circleProdPoint z.1))).1 / (g.normalizedTubeChart .horizontal (circleProdPoint z.1)).1) := by
  have h : Continuous fun z : ↥(familyBase M) =>
      -(g.normalizedTubeChart .horizontalNegDeck (horizontalGluingMap (circleProdPoint z.1))).1 / (g.normalizedTubeChart .horizontal (circleProdPoint z.1)).1 :=
    (continuous_normalizedTubeChart_horizontalGluingMap hg M).fst.neg.div (continuous_normalizedTubeChart_circleProdPoint hg M).fst fun z => normalizedTubeChart_circleProdPoint_fst_ne_zero hg M z.2
  exact continuous_const.add (continuous_iff_continuousAt.2 fun z =>
    (continuousAt_arg (neg_div_normalizedTubeChart_fst_mem_slitPlane hg M z.2)).comp
      (f := fun z : ↥(familyBase M) => -(g.normalizedTubeChart .horizontalNegDeck (horizontalGluingMap (circleProdPoint z.1))).1 / (g.normalizedTubeChart .horizontal (circleProdPoint z.1)).1)
      h.continuousAt)

def horizontalGluingFamily [Fact BubbleGluing.OffFixedPieceCharacterization] [Fact BubbleGluing.FaceBaseIsPathConnected] [Fact BubbleGluing.NeighborPropertiesHold] : RelatedPairFamily M.offFixedPiece M.SameQuotient where
  Param := ↥(familyBase M)
  pathConnectedSpace_param := isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_familyBase hg M)
  fst := ⟨fun z => ⟨g.normalizedTubeChart .horizontal (circleProdPoint z.1), normalizedTubeChart_circleProdPoint_mem_offFixedPiece hg M z.2⟩, (continuous_normalizedTubeChart_circleProdPoint hg M).subtype_mk _⟩
  snd := ⟨fun z => ⟨g.normalizedTubeChart .horizontalNegDeck (horizontalGluingMap (circleProdPoint z.1)), normalizedTubeChart_horizontalGluingMap_mem_offFixedPiece hg M z.2⟩, (continuous_normalizedTubeChart_horizontalGluingMap hg M).subtype_mk _⟩
  rel := fun z => Or.inr (closedPieceMap_horizontalGluingMap_eq_involution hg M z.2)
  argChange := ⟨_, continuous_pi_add_arg_neg_div hg M⟩
  phase_snd_eq_exp_mul := fun z => phase_eq_exp_pi_add_arg_mul _ _ (normalizedTubeChart_circleProdPoint_fst_ne_zero hg M z.2) (normalizedTubeChart_horizontalGluingMap_fst_ne_zero hg M z.2)

end
end MonopoleEquations.HorizontalGluingFamily

namespace MonopoleEquations.BubbleGluing
open MonopoleEquations.HorizontalGluingFamily in
theorem horizontalGluedPairFamily [Fact TubeCoordMembership] [Fact OffFixedPieceCharacterization] [Fact FaceBaseIsPathConnected] [Fact ClosedPieceMapCompatible] [Fact TubeStripPropertiesHold]
    [Fact NeighborPropertiesHold] [Fact MiddleDomainPropertiesHold] [Fact GluingMapsAreStripGluingMaps] [Fact IsOrderFourSymmetry] : HorizontalGluedPairFamily := by
  intro g hg C X _ _ _ M
  refine ⟨horizontalGluingFamily hg M, fun u u' d => ⟨?_, ?_⟩⟩
  · rintro ⟨z, rfl, rfl, rfl⟩
    exact ⟨⟨circleProdPoint z.1, z.2.1, norm_circleProdPoint_fst _, z.2.2, rfl, rfl⟩, rfl⟩
  · rintro ⟨⟨p, hp, hn, hu, rfl, rfl⟩, rfl⟩
    let N : Circle := ⟨p.1, mem_sphere_zero_iff_norm.2 hn⟩
    have hz : (N, p.2) ∈ familyBase M := ⟨hp, hu⟩
    exact ⟨⟨(N, p.2), hz⟩, rfl, rfl, rfl⟩

instance instFactHorizontalGluingSeam
    [Fact TubeCoordMembership] [Fact OffFixedPieceCharacterization] [Fact FaceBaseIsPathConnected] [Fact ClosedPieceMapCompatible] [Fact TubeStripPropertiesHold]
    [Fact NeighborPropertiesHold] [Fact MiddleDomainPropertiesHold] [Fact GluingMapsAreStripGluingMaps] [Fact IsOrderFourSymmetry] : Fact HorizontalGluedPairFamily := ⟨horizontalGluedPairFamily⟩

end MonopoleEquations.BubbleGluing
