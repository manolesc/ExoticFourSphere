import MonopoleEquations.QuotientGluingModel.VerticalPairFamily
open scoped Manifold ContDiff Topology ComplexConjugate Real
open Set Metric Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.VerticalPairFamilies
open MonopoleEquations.BubbleGluing

variable {g : GluingData} {C : FixedCurveCollar g} {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X]

section
variable [Fact BubbleGluing.TubeCoordMembership] [Fact BubbleGluing.OffFixedPieceCharacterization] [Fact BubbleGluing.FaceBaseIsPathConnected] [Fact BubbleGluing.ClosedPieceMapCompatible] [Fact BubbleGluing.TubeStripPropertiesHold]
  [Fact BubbleGluing.NeighborPropertiesHold] [Fact BubbleGluing.MiddleDomainPropertiesHold] (hg : g.IsAdmissible) [ClosedFourManifold X] (M : QuotientModel g C X)

include hg in
theorem isRelatedPairFamily_verticalGluedPair [Fact BubbleGluing.GluingMapsAreStripGluingMaps] : IsRelatedPairFamily (Y := M.offFixedPiece) (R := M.SameQuotient) M.VerticalGluedPair := by
  have G := ((Fact.out : BubbleGluing.GluingMapsAreStripGluingMaps) g hg).2
  refine isRelatedPairFamily_faceGluedPair_of_phase_eq hg M (D := .verticalInvDeck) (D' := .vertical) (β := true) (Or.inr (Or.inr (Or.inr rfl)))
    (Or.inl rfl) G (fun p hp h => neighborOffset_vertical_one_sub_inv_nonneg hp.2.1 h)
    (fun p hp hWp hlr ha hb => relAfterSectors_of_pairGluingSymm
      (Or.inl (Or.inr ⟨rfl, rfl, rfl, ha, hb, p, hp, _, hWp, rfl, rfl, hlr, rfl⟩)) ha hb) 0 ?_
  intro p hp hN hWp
  apply circle_eq_of_coe_eq
  show (phase (g.normalizedTubeChart .vertical (verticalGluingMap p)).1 : ℂ) = (Circle.exp 0 : ℂ) * (phase (g.normalizedTubeChart .verticalInvDeck p).1 : ℂ)
  have hN' : ‖-p.1⁻¹‖ = 1 := by rw [norm_neg, norm_inv, hN, inv_one]
  rw [normalizedTubeChart_vertical_fst, normalizedTubeChart_verticalInvDeck_fst, ← neg_mul, coe_phase_inv_mul_ofReal_of_pos (by rw [norm_neg, hN]) (Real.exp_pos _)]
  rw [show (verticalGluingMap p).1 = -p.1⁻¹ from rfl, coe_phase_mul_ofReal_of_pos hN' (Real.exp_pos _), Circle.coe_exp]
  simp [inv_neg]

include hg in
theorem isRelatedPairFamily_verticalDeckFoldedPair [Fact BubbleGluing.FoldingMapsAreInvolutions] : IsRelatedPairFamily (Y := M.offFixedPiece) (R := M.SameQuotient) M.VerticalDeckFoldedPair := by
  have G := ((Fact.out : BubbleGluing.FoldingMapsAreInvolutions) g hg).1
  refine isRelatedPairFamily_faceGluedPair_of_phase_eq hg M (D := .verticalDeck) (D' := .verticalDeck) (β := false) (Or.inr (Or.inl rfl))
    (Or.inr (Or.inl rfl)) G (fun p _ h => neighborOffset_one_sub_conj_nonneg (Or.inl rfl) p.2 h)
    (fun p hp hWp hlr ha hb => relAfterSectors_of_foldGluing
      (Or.inl ⟨rfl, rfl, rfl, ha, hb, p, hp, _, hWp, rfl, rfl, hlr, rfl⟩) ha hb) π ?_
  intro p hp hN hWp
  apply circle_eq_of_coe_eq
  show (phase (g.normalizedTubeChart .verticalDeck (verticalFoldingMap p)).1 : ℂ) = (Circle.exp π : ℂ) * (phase (g.normalizedTubeChart .verticalDeck p).1 : ℂ)
  have hN' : ‖-(conj p.1)⁻¹‖ = 1 := by rw [norm_neg, norm_inv, Complex.norm_conj, hN, inv_one]
  rw [normalizedTubeChart_verticalDeck_fst, normalizedTubeChart_verticalDeck_fst, coe_phase_mul_ofReal_of_pos hN (Real.exp_pos _)]
  rw [show (verticalFoldingMap p).1 = -(conj p.1)⁻¹ from rfl, coe_phase_mul_ofReal_of_pos hN' (Real.exp_pos _), Circle.coe_exp,
    Complex.exp_pi_mul_I, inv_conj_of_norm_eq_one hN]
  ring

include hg in
theorem isRelatedPairFamily_verticalInvFoldedPair [Fact BubbleGluing.FoldingMapsAreInvolutions] : IsRelatedPairFamily (Y := M.offFixedPiece) (R := M.SameQuotient) M.VerticalInvFoldedPair := by
  have G := ((Fact.out : BubbleGluing.FoldingMapsAreInvolutions) g hg).2.1
  refine isRelatedPairFamily_faceGluedPair_of_phase_eq hg M (D := .verticalInv) (D' := .verticalInv) (β := false) (Or.inr (Or.inr (Or.inl rfl)))
    (Or.inr (Or.inr (Or.inl rfl))) G (fun p _ h => neighborOffset_one_sub_conj_nonneg (Or.inr rfl) p.2 h)
    (fun p hp hWp hlr ha hb => relAfterSectors_of_foldGluing
      (Or.inr (Or.inl ⟨rfl, rfl, rfl, ha, hb, p, hp, _, hWp, rfl, rfl, hlr, rfl⟩)) ha hb) π ?_
  intro p hp hN hWp
  apply circle_eq_of_coe_eq
  show (phase (g.normalizedTubeChart .verticalInv (verticalFoldingMap p)).1 : ℂ) = (Circle.exp π : ℂ) * (phase (g.normalizedTubeChart .verticalInv p).1 : ℂ)
  have hN' : ‖-(-(conj p.1)⁻¹)‖ = 1 := by
    rw [norm_neg, norm_neg, norm_inv, Complex.norm_conj, hN, inv_one]
  rw [normalizedTubeChart_verticalInv_fst, normalizedTubeChart_verticalInv_fst, ← neg_mul, ← neg_mul, show (verticalFoldingMap p).1 = -(conj p.1)⁻¹ from rfl,
    coe_phase_inv_mul_ofReal_of_pos (u := - -(conj p.1)⁻¹) hN' (Real.exp_pos _),
    coe_phase_inv_mul_ofReal_of_pos (u := -p.1) (by rw [norm_neg, hN]) (Real.exp_pos _), Circle.coe_exp,
    Complex.exp_pi_mul_I, inv_conj_of_norm_eq_one hN]
  have h0 : p.1 ≠ 0 := by intro h; rw [h, norm_zero] at hN; exact zero_ne_one hN
  field_simp

end

end MonopoleEquations.VerticalPairFamilies

namespace MonopoleEquations.BubbleGluing

theorem verticalPairFamilies_of_properties [Fact BubbleGluing.TubeCoordMembership] [Fact BubbleGluing.OffFixedPieceCharacterization] [Fact BubbleGluing.FaceBaseIsPathConnected] [Fact BubbleGluing.ClosedPieceMapCompatible]
    [Fact BubbleGluing.TubeStripPropertiesHold] [Fact BubbleGluing.NeighborPropertiesHold] [Fact BubbleGluing.MiddleDomainPropertiesHold] [Fact BubbleGluing.GluingMapsAreStripGluingMaps] [Fact BubbleGluing.FoldingMapsAreInvolutions] :
    BubbleGluing.VerticalPairFamilies := by
  intro g hg C X _ _ _ M
  exact ⟨VerticalPairFamilies.isRelatedPairFamily_verticalGluedPair hg M, VerticalPairFamilies.isRelatedPairFamily_verticalDeckFoldedPair hg M, VerticalPairFamilies.isRelatedPairFamily_verticalInvFoldedPair hg M⟩

instance instFactVerticalFaceMapCompatible
    [Fact BubbleGluing.TubeCoordMembership] [Fact BubbleGluing.OffFixedPieceCharacterization] [Fact BubbleGluing.FaceBaseIsPathConnected] [Fact BubbleGluing.ClosedPieceMapCompatible]
    [Fact BubbleGluing.TubeStripPropertiesHold] [Fact BubbleGluing.NeighborPropertiesHold] [Fact BubbleGluing.MiddleDomainPropertiesHold] [Fact BubbleGluing.GluingMapsAreStripGluingMaps] [Fact BubbleGluing.FoldingMapsAreInvolutions] :
    Fact BubbleGluing.VerticalPairFamilies := ⟨verticalPairFamilies_of_properties⟩

end MonopoleEquations.BubbleGluing
