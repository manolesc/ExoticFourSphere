import MonopoleEquations.QuotientGluingModel.FaceFoldStripRelation
open scoped Manifold ContDiff Topology ComplexConjugate
open Set Metric Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.BubbleGluing
namespace FaceFold

lemma continuousOn_min {f g : ComplexTwoSpace → ℝ} {s : Set ComplexTwoSpace} (hf : ContinuousOn f s) (hg : ContinuousOn g s) :
    ContinuousOn (fun u => min (f u) (g u)) s :=
  continuous_min.comp_continuousOn (hf.prodMk hg)

lemma exists_foldGluing_of_truncLogRadius_lt_one {g : GluingData} (hS : g.NormalizedTubeChartProperties) (hM : g.MiddleDomainProperties) {D : TubeFace} {W : ComplexTwoSpace → ComplexTwoSpace → Prop}
    (hF : IsFaceFold g D W) (hG : IsStripFoldRel g D W) {a : LabeledPiece × ComplexTwoSpace} (ha : a.1.1 = .middle) (haM : a.2 ∈ g.middleDomain)
    (hr : g.truncLogRadius D 1 a.2 < 1) : ∃ a' b, g.RelAfterWalls a a' ∧ g.FoldGluing a' b := by
  obtain ⟨p, hp, hpa⟩ := exists_mem_tubeStrip_of_truncLogRadius_lt_one hS hM haM hr
  obtain ⟨p', hp', hW⟩ := hG.exists_rel_of_mem_strip p hp
  exact ⟨a, _, Or.inl ⟨mem_pieceDomain_of_mem_middleDomain ha haM, rfl⟩, foldGluing_iff.mpr ⟨D, W, hF, tubeGluing_of_mem_tubeStrip hM ha haM hp hpa hp' hW⟩⟩

theorem isFoldingInvolution_foldGluing (g : GluingData) (hg : g.IsAdmissible) (hS : g.NormalizedTubeChartProperties) (hM : g.MiddleDomainProperties) (hN : g.TubeNeighborProperties)
    (hP : g.TopologicalProperties) (hW : GluingMapsAreStripGluingMaps) (hF : FoldingMapsAreInvolutions) (h23 : HorizontalDeckFoldRelProperties) (hC : FoldGluingRespectsRelAfterWalls) :
    IsFoldingInvolution g.pieceDomain g.RelAfterWalls g.FoldGluing g.foldCutoff := by
  have hR : ∀ D, ContinuousOn (g.truncLogRadius D 1) g.middleDomain := fun D =>
    (hP.continuousOn_truncLogRadius D 1 (by norm_num)).mono middleDomain_subset_setOfLogRadiusGe
  have hW1 := (hW g hg).1
  have hW2 := (hW g hg).2
  refine ⟨?cont, ?gt, ?inv, ?mem, ?graph, ?total, ?func, ?invol, ?free⟩
  case cont =>
    rintro ⟨c, l⟩
    cases c
    · simp only [GluingData.foldCutoff, if_true]
      change ContinuousOn _ g.middleDomain
      exact continuousOn_min (continuousOn_min (hR .verticalDeck) (hR .verticalInv)) (continuousOn_min (hR .horizontalNeg) (hR .horizontalDeck))
    · simp [GluingData.foldCutoff, continuousOn_const]
    · simp [GluingData.foldCutoff, continuousOn_const]
  case gt =>
    rintro ⟨c, l⟩ u hu
    cases c
    · change u ∈ g.middleDomain at hu
      simp only [GluingData.foldCutoff, if_true]
      exact lt_min (lt_min (neg_one_lt_truncLogRadius hS hu _) (neg_one_lt_truncLogRadius hS hu _))
        (lt_min (neg_one_lt_truncLogRadius hS hu _) (neg_one_lt_truncLogRadius hS hu _))
    · simp [GluingData.foldCutoff]
    · simp [GluingData.foldCutoff]
  case inv =>
    rintro a b (⟨-, rfl⟩ | ⟨a', b', ⟨-, rfl⟩, hΦ, ⟨-, rfl⟩⟩)
    · rfl
    · rcases hΦ with (h | h) | (h | h)
      · exact foldCutoff_eq_of_horizontalGluing hS hM hN hW1 h
      · exact foldCutoff_eq_of_verticalGluing hS hM hN hW2 h
      · exact (foldCutoff_eq_of_horizontalGluing hS hM hN hW1 h).symm
      · exact (foldCutoff_eq_of_verticalGluing hS hM hN hW2 h).symm
  case mem =>
    intro a b h
    obtain ⟨D, W, hFC, hGl⟩ := foldGluing_iff.mp h
    have hG := isStripFoldRel_of_isFaceFold hS hg hF h23 hFC
    obtain ⟨p, hp, p', hp', hpa, hpb, hWp⟩ := exists_mem_tubeStrip_of_tubeGluing hM hG hGl
    obtain ⟨ha, hb, -, haM, hbM, -⟩ := hGl
    have e1 := foldCutoff_eq_scaledLogNorm_of_mem_tubeStrip hS hM hN (isSecondFoldFace_of_isFaceFold hFC) ha hp hpa
    have e2 := foldCutoff_eq_scaledLogNorm_of_mem_tubeStrip hS hM hN (isSecondFoldFace_of_isFaceFold hFC) hb hp' hpb
    refine ⟨mem_pieceDomain_of_mem_middleDomain ha haM, mem_pieceDomain_of_mem_middleDomain hb hbM, by rw [e1]; exact scaledLogNorm_lt_one_of_mem_tubeStrip hp, ?_⟩
    rw [e1, e2]; exact hG.scaledLogNorm_fst_eq_neg_of_rel p hp p' hWp
  case graph =>
    intro a b h
    obtain ⟨D, W, hFC, hGl⟩ := foldGluing_iff.mp h
    obtain ⟨φ, h1, h2, h3⟩ := exists_localDiffeomorph_of_tubeGluing hS hM (isStripFoldRel_of_isFaceFold hS hg hF h23 hFC) hGl
    exact ⟨φ, h1, h2, h3.mono fun u hu => foldGluing_iff.mpr ⟨D, W, hFC, hu⟩⟩
  case total =>
    intro i u hu hlt
    by_cases hi : i.1 = .middle
    · have huM : u ∈ g.middleDomain := mem_middleDomain_of_mem_pieceDomain (a := (i, u)) hi hu
      rw [foldCutoff_of_middle (a := (i, u)) hi] at hlt
      have hF1 : IsFaceFold g .verticalDeck (fun p p' => p' = verticalFoldingMap p) := Or.inl ⟨rfl, rfl⟩
      have hF2 : IsFaceFold g .verticalInv (fun p p' => p' = verticalFoldingMap p) := Or.inr (Or.inl ⟨rfl, rfl⟩)
      have hF3 : IsFaceFold g .horizontalNeg (fun p p' => p' = horizontalNegFoldingMap p) := Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
      have hF4 : IsFaceFold g .horizontalDeck g.HorizontalDeckFoldRel := Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
      rcases min_lt_iff.mp hlt with h | h <;> rcases min_lt_iff.mp h with h | h
      · exact exists_foldGluing_of_truncLogRadius_lt_one hS hM hF1 (isStripFoldRel_of_isFaceFold hS hg hF h23 hF1) (a := (i, u)) hi huM h
      · exact exists_foldGluing_of_truncLogRadius_lt_one hS hM hF2 (isStripFoldRel_of_isFaceFold hS hg hF h23 hF2) (a := (i, u)) hi huM h
      · exact exists_foldGluing_of_truncLogRadius_lt_one hS hM hF3 (isStripFoldRel_of_isFaceFold hS hg hF h23 hF3) (a := (i, u)) hi huM h
      · exact exists_foldGluing_of_truncLogRadius_lt_one hS hM hF4 (isStripFoldRel_of_isFaceFold hS hg hF h23 hF4) (a := (i, u)) hi huM h
    · rw [foldCutoff_of_ne_middle (a := (i, u)) hi] at hlt; exact (lt_irrefl _ hlt).elim
  case func =>
    exact fun a a' b b' h1 h2 h3 => hC g hg a a' b b' h1 h2 h3
  case invol =>
    intro a b h
    obtain ⟨D, W, hFC, hGl⟩ := foldGluing_iff.mp h
    have hG := isStripFoldRel_of_isFaceFold hS hg hF h23 hFC
    obtain ⟨p, hp, p', hp', hpa, hpb, hWp⟩ := exists_mem_tubeStrip_of_tubeGluing hM hG hGl
    obtain ⟨ha, hb, hlab, haM, hbM, -⟩ := hGl
    refine ⟨b, a, Or.inl ⟨mem_pieceDomain_of_mem_middleDomain hb hbM, rfl⟩, foldGluing_iff.mpr ⟨D, W, hFC, ?_⟩,
      Or.inl ⟨mem_pieceDomain_of_mem_middleDomain ha haM, rfl⟩⟩
    exact ⟨hb, ha, bool_eq_xor_true_symm hlab, hbM, haM, p', (mem_middleDomain_of_mem_tubeStrip hM hp').1, p, (mem_middleDomain_of_mem_tubeStrip hM hp).1, hpb, hpa,
      scaledLogNorm_lt_one_of_mem_tubeStrip hp', hG.symm p hp p' hp' hWp⟩
  case free =>
    intro a b h hR1
    obtain ⟨D, W, hFC, hGl⟩ := foldGluing_iff.mp h
    have hG := isStripFoldRel_of_isFaceFold hS hg hF h23 hFC
    have hD := isSecondFoldFace_of_isFaceFold hFC
    obtain ⟨p, hp, p', hp', hpa, hpb, hWp⟩ := exists_mem_tubeStrip_of_tubeGluing hM hG hGl
    obtain ⟨-, -, hlab, -, -, -⟩ := hGl
    rcases hR1 with ⟨-, rfl⟩ | ⟨a', b', ⟨-, rfl⟩, hΦ, ⟨-, rfl⟩⟩
    · exact bool_ne_xor_true hlab
    · rcases hΦ with (h1 | h1) | (h1 | h1)
      · obtain ⟨-, -, -, haM, -, q, hq, q', hq', hqa, hqb, hlq, -⟩ := h1
        have hqS : q ∈ g.tubeStrip .horizontal 1 := mem_tubeStrip_one_of_mem_middleDomain hM hq (by rw [hqa]; exact haM) hlq
        exact not_meets_horizontal_and_horizontalNegDeck hN hD (mem_middleDomain_of_mem_tubeStrip hM hp).1 (scaledLogNorm_lt_one_of_mem_tubeStrip hp) hqS hq (hpa.trans hqa.symm)
          (mem_middleDomain_of_mem_tubeStrip hM hp').1 hq' (hpb.trans hqb.symm)
      · exact false_of_eq_xor_true_of_eq_xor_false hlab h1.2.2.1
      · obtain ⟨-, -, -, hbM, -, q, hq, q', hq', hqb, hqa, hlq, -⟩ := h1
        have hqS : q ∈ g.tubeStrip .horizontal 1 := mem_tubeStrip_one_of_mem_middleDomain hM hq (by rw [hqb]; exact hbM) hlq
        exact not_meets_horizontal_and_horizontalNegDeck hN hD (mem_middleDomain_of_mem_tubeStrip hM hp').1 (scaledLogNorm_lt_one_of_mem_tubeStrip hp') hqS hq (hpb.trans hqb.symm)
          (mem_middleDomain_of_mem_tubeStrip hM hp).1 hq' (hpa.trans hqa.symm)
      · exact false_of_eq_xor_true_of_eq_xor_false_symm hlab h1.2.2.1

end FaceFold

theorem foldGluingIsFolding [Fact TubeStripPropertiesHold] [Fact MiddleDomainPropertiesHold] [Fact NeighborPropertiesHold] [Fact TopologicalPropertiesHold] [Fact GluingMapsAreStripGluingMaps] [Fact FoldingMapsAreInvolutions]
    [Fact HorizontalDeckFoldRelProperties] [Fact FoldGluingRespectsRelAfterWalls] : FoldGluingIsFolding :=
  fun g hg => FaceFold.isFoldingInvolution_foldGluing g hg ((Fact.out : TubeStripPropertiesHold) g hg) ((Fact.out : MiddleDomainPropertiesHold) g hg)
    ((Fact.out : NeighborPropertiesHold) g hg) ((Fact.out : TopologicalPropertiesHold) g hg) Fact.out Fact.out Fact.out Fact.out

instance instFactFoldGluingIsFolding
    [Fact TubeStripPropertiesHold] [Fact MiddleDomainPropertiesHold] [Fact NeighborPropertiesHold] [Fact TopologicalPropertiesHold] [Fact GluingMapsAreStripGluingMaps] [Fact FoldingMapsAreInvolutions]
    [Fact HorizontalDeckFoldRelProperties] [Fact FoldGluingRespectsRelAfterWalls] : Fact FoldGluingIsFolding := ⟨foldGluingIsFolding⟩

end MonopoleEquations.BubbleGluing
