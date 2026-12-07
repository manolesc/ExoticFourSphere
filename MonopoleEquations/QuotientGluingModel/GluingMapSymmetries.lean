import MonopoleEquations.QuotientGluingModel.GluingMapStripMembership
open scoped ComplexConjugate ContDiff Topology
open Set Complex FourManifoldQuotient Filter
noncomputable section
namespace MonopoleEquations.GluingMapSymmetries
open MonopoleEquations.BubbleGluing

theorem horizontalGluingMap_horizontalGluingMap (p : ComplexTwoSpace) : horizontalGluingMap (horizontalGluingMap p) = p := Prod.ext (by simp [horizontalGluingMap]) (by simp [horizontalGluingMap])
theorem verticalFoldingMap_verticalFoldingMap (p : ComplexTwoSpace) : verticalFoldingMap (verticalFoldingMap p) = p := Prod.ext (by simp [verticalFoldingMap]) (by simp [verticalFoldingMap])
theorem horizontalNegFoldingMap_horizontalNegFoldingMap (p : ComplexTwoSpace) : horizontalNegFoldingMap (horizontalNegFoldingMap p) = p := Prod.ext (by simp [horizontalNegFoldingMap]) (by simp [horizontalNegFoldingMap])
theorem verticalGluingMap_negInvProdInvOneSub (p : ComplexTwoSpace) : verticalGluingMap (negInvProdInvOneSub p) = p := Prod.ext (by simp [verticalGluingMap, negInvProdInvOneSub]) (by simp [verticalGluingMap, negInvProdInvOneSub])
theorem negInvProdInvOneSub_verticalGluingMap (p : ComplexTwoSpace) : negInvProdInvOneSub (verticalGluingMap p) = p := Prod.ext (by simp [verticalGluingMap, negInvProdInvOneSub]) (by simp [verticalGluingMap, negInvProdInvOneSub])

theorem contDiff_conj_fst : ContDiff ℝ ∞ (fun p : ComplexTwoSpace => conj p.1) :=
  Complex.conjCLE.contDiff.comp contDiff_fst
theorem contDiff_conj_snd : ContDiff ℝ ∞ (fun p : ComplexTwoSpace => conj p.2) :=
  Complex.conjCLE.contDiff.comp contDiff_snd

theorem contDiffAt_horizontalGluingMap {v : ComplexTwoSpace} (h0 : v.1 ≠ 0) : ContDiffAt ℝ ∞ horizontalGluingMap v :=
  ((contDiff_conj_fst.contDiffAt.inv (by simpa using h0)).neg.prodMk contDiff_conj_snd.contDiffAt)
theorem contDiffAt_verticalFoldingMap {v : ComplexTwoSpace} (h0 : v.1 ≠ 0) : ContDiffAt ℝ ∞ verticalFoldingMap v :=
  ((contDiff_conj_fst.contDiffAt.inv (by simpa using h0)).neg.prodMk (contDiffAt_const.sub contDiff_conj_snd.contDiffAt))
theorem contDiffAt_horizontalNegFoldingMap {v : ComplexTwoSpace} (h0 : v.1 ≠ 0) (h1 : v.2 ≠ 0) : ContDiffAt ℝ ∞ horizontalNegFoldingMap v :=
  ((contDiff_conj_fst.contDiffAt.inv (by simpa using h0)).prodMk (contDiff_conj_snd.contDiffAt.inv (by simpa using h1)))
theorem contDiffAt_verticalGluingMap {v : ComplexTwoSpace} (h0 : v.1 ≠ 0) (h1 : v.2 ≠ 0) : ContDiffAt ℝ ∞ verticalGluingMap v :=
  ((contDiffAt_fst.inv h0).neg.prodMk (contDiffAt_const.sub (contDiffAt_snd.inv h1)))
theorem contDiffAt_negInvProdInvOneSub {v : ComplexTwoSpace} (h0 : v.1 ≠ 0) (h1 : v.2 ≠ 1) : ContDiffAt ℝ ∞ negInvProdInvOneSub v :=
  ((contDiffAt_fst.inv h0).neg.prodMk ((contDiffAt_const.sub contDiffAt_snd).inv
    (sub_ne_zero.mpr (Ne.symm h1))))

theorem isSmoothLocalDiffeomorphAt_of_leftInverse [Fact LocalDiffeomorphCriteria] {φ ψ : ComplexTwoSpace → ComplexTwoSpace} {p : ComplexTwoSpace} {P Q : ComplexTwoSpace → Prop}
    (hP : ∀ᶠ v in 𝓝 p, P v) (hQ : ∀ᶠ v in 𝓝 (φ p), Q v)
    (hφ : ∀ v, P v → ContDiffAt ℝ ∞ φ v) (hψ : ∀ v, Q v → ContDiffAt ℝ ∞ ψ v)
    (hinv : ∀ v, ψ (φ v) = v) : IsSmoothLocalDiffeomorphAt φ p :=
  (Fact.out : LocalDiffeomorphCriteria).2.1 φ ψ p (hP.mono fun v hv => ⟨hφ v hv, hinv v⟩) (hQ.mono hψ)

theorem eventually_fst_ne_zero {p : ComplexTwoSpace} (h : p.1 ≠ 0) : ∀ᶠ v in 𝓝 p, v.1 ≠ 0 :=
  continuous_fst.continuousAt.eventually_ne h
theorem eventually_snd_ne {p : ComplexTwoSpace} {a : ℂ} (h : p.2 ≠ a) : ∀ᶠ v in 𝓝 p, v.2 ≠ a :=
  continuous_snd.continuousAt.eventually_ne h

variable (g : GluingData)

theorem isStripGluingMap_horizontalGluingMap [Fact LocalDiffeomorphCriteria] : g.IsStripGluingMap .horizontal .horizontalNegDeck horizontalGluingMap := by
  refine ⟨InvOn.bijOn ⟨fun x _ => horizontalGluingMap_horizontalGluingMap x, fun x _ => horizontalGluingMap_horizontalGluingMap x⟩ (fun p hp => horizontalGluingMap_mem_tubeStrip_horizontalNegDeck g hp)
    (fun p hp => horizontalGluingMap_mem_tubeStrip_horizontal g hp), fun p hp => ⟨scaledLogNorm_horizontalGluingMap g p, ?_⟩⟩
  obtain ⟨a0, -⟩ := (mem_tubeStrip_iff g).mp hp
  have b0 : (horizontalGluingMap p).1 ≠ 0 := by simpa [horizontalGluingMap] using a0
  exact isSmoothLocalDiffeomorphAt_of_leftInverse (eventually_fst_ne_zero a0) (eventually_fst_ne_zero b0) (fun v hv => contDiffAt_horizontalGluingMap hv) (fun v hv => contDiffAt_horizontalGluingMap hv) horizontalGluingMap_horizontalGluingMap

theorem isStripGluingMap_verticalGluingMap [Fact LocalDiffeomorphCriteria] : g.IsStripGluingMap .verticalInvDeck .vertical verticalGluingMap := by
  refine ⟨InvOn.bijOn ⟨fun x _ => negInvProdInvOneSub_verticalGluingMap x, fun x _ => verticalGluingMap_negInvProdInvOneSub x⟩ (fun p hp => verticalGluingMap_mem_tubeStrip_vertical g hp)
    (fun p hp => negInvProdInvOneSub_mem_tubeStrip_verticalInvDeck g hp), fun p hp => ⟨scaledLogNorm_verticalGluingMap g p, ?_⟩⟩
  obtain ⟨a0, a1, -⟩ := (mem_tubeStrip_iff g).mp hp
  obtain ⟨b0, -, b2, -⟩ := (mem_tubeStrip_iff g).mp (verticalGluingMap_mem_tubeStrip_vertical g hp)
  exact isSmoothLocalDiffeomorphAt_of_leftInverse ((eventually_fst_ne_zero a0).and (eventually_snd_ne a1)) ((eventually_fst_ne_zero b0).and (eventually_snd_ne b2))
    (fun v hv => contDiffAt_verticalGluingMap hv.1 hv.2) (fun v hv => contDiffAt_negInvProdInvOneSub hv.1 hv.2) negInvProdInvOneSub_verticalGluingMap

theorem isStripGluingMap_verticalFoldingMap_verticalDeck [Fact LocalDiffeomorphCriteria] : g.IsStripGluingMap .verticalDeck .verticalDeck verticalFoldingMap := by
  refine ⟨InvOn.bijOn ⟨fun x _ => verticalFoldingMap_verticalFoldingMap x, fun x _ => verticalFoldingMap_verticalFoldingMap x⟩ (fun p hp => verticalFoldingMap_mem_tubeStrip_verticalDeck g hp)
    (fun p hp => verticalFoldingMap_mem_tubeStrip_verticalDeck g hp), fun p hp => ⟨scaledLogNorm_verticalFoldingMap g p, ?_⟩⟩
  obtain ⟨a0, -⟩ := (mem_tubeStrip_iff g).mp hp
  have b0 : (verticalFoldingMap p).1 ≠ 0 := by simpa [verticalFoldingMap] using a0
  exact isSmoothLocalDiffeomorphAt_of_leftInverse (eventually_fst_ne_zero a0) (eventually_fst_ne_zero b0) (fun v hv => contDiffAt_verticalFoldingMap hv) (fun v hv => contDiffAt_verticalFoldingMap hv) verticalFoldingMap_verticalFoldingMap

theorem isStripGluingMap_verticalFoldingMap_verticalInv [Fact LocalDiffeomorphCriteria] : g.IsStripGluingMap .verticalInv .verticalInv verticalFoldingMap := by
  refine ⟨InvOn.bijOn ⟨fun x _ => verticalFoldingMap_verticalFoldingMap x, fun x _ => verticalFoldingMap_verticalFoldingMap x⟩ (fun p hp => verticalFoldingMap_mem_tubeStrip_verticalInv g hp)
    (fun p hp => verticalFoldingMap_mem_tubeStrip_verticalInv g hp), fun p hp => ⟨scaledLogNorm_verticalFoldingMap g p, ?_⟩⟩
  obtain ⟨a0, -⟩ := (mem_tubeStrip_iff g).mp hp
  have b0 : (verticalFoldingMap p).1 ≠ 0 := by simpa [verticalFoldingMap] using a0
  exact isSmoothLocalDiffeomorphAt_of_leftInverse (eventually_fst_ne_zero a0) (eventually_fst_ne_zero b0) (fun v hv => contDiffAt_verticalFoldingMap hv) (fun v hv => contDiffAt_verticalFoldingMap hv) verticalFoldingMap_verticalFoldingMap

theorem isStripGluingMap_horizontalNegFoldingMap [Fact LocalDiffeomorphCriteria] : g.IsStripGluingMap .horizontalNeg .horizontalNeg horizontalNegFoldingMap := by
  refine ⟨InvOn.bijOn ⟨fun x _ => horizontalNegFoldingMap_horizontalNegFoldingMap x, fun x _ => horizontalNegFoldingMap_horizontalNegFoldingMap x⟩ (fun p hp => horizontalNegFoldingMap_mem_tubeStrip g hp)
    (fun p hp => horizontalNegFoldingMap_mem_tubeStrip g hp), fun p hp => ⟨scaledLogNorm_horizontalNegFoldingMap g p, ?_⟩⟩
  obtain ⟨a0, a1, -⟩ := (mem_tubeStrip_iff g).mp hp
  obtain ⟨b0, b1, -⟩ := (mem_tubeStrip_iff g).mp (horizontalNegFoldingMap_mem_tubeStrip g hp)
  exact isSmoothLocalDiffeomorphAt_of_leftInverse ((eventually_fst_ne_zero a0).and (eventually_snd_ne a1)) ((eventually_fst_ne_zero b0).and (eventually_snd_ne b1))
    (fun v hv => contDiffAt_horizontalNegFoldingMap hv.1 hv.2) (fun v hv => contDiffAt_horizontalNegFoldingMap hv.1 hv.2) horizontalNegFoldingMap_horizontalNegFoldingMap

end MonopoleEquations.GluingMapSymmetries

namespace MonopoleEquations.BubbleGluing
open MonopoleEquations.GluingMapSymmetries

theorem gluingMapsAreStripGluingMaps [Fact LocalDiffeomorphCriteria] : GluingMapsAreStripGluingMaps := fun g _ => ⟨isStripGluingMap_horizontalGluingMap g, isStripGluingMap_verticalGluingMap g⟩

instance instFactGluingMapsOfLocalDiffeomorphCriteria [Fact LocalDiffeomorphCriteria] : Fact GluingMapsAreStripGluingMaps := ⟨gluingMapsAreStripGluingMaps⟩

theorem foldingMapsAreInvolutions [Fact LocalDiffeomorphCriteria] : FoldingMapsAreInvolutions := fun g _ =>
  ⟨isStripGluingMap_verticalFoldingMap_verticalDeck g, isStripGluingMap_verticalFoldingMap_verticalInv g, isStripGluingMap_horizontalNegFoldingMap g, verticalFoldingMap_verticalFoldingMap, horizontalNegFoldingMap_horizontalNegFoldingMap, horizontalGluingMap_horizontalGluingMap⟩

instance instFactFoldingMapsAreInvolutionsOfLocalDiffeomorphCriteria [Fact LocalDiffeomorphCriteria] : Fact FoldingMapsAreInvolutions := ⟨foldingMapsAreInvolutions⟩

end MonopoleEquations.BubbleGluing
