import MonopoleEquations.QuotientGluingModel.QuotientModelGluedPairs
open scoped ComplexConjugate Real
open Set Metric Complex FourManifoldQuotient MonopoleEquations.BubbleGluing
noncomputable section
namespace MonopoleEquations.GluedPairEquivalence

variable {g : GluingData} {C : FixedCurveCollar g} {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X]

def GluedPairRel (M : QuotientModel g C X) (u u' : ComplexTwoSpace) : Prop := ∃ d, M.HorizontalGluedPair u u' d ∨ M.VerticalGluedPair u u' d ∨ M.VerticalDeckFoldedPair u u' d ∨
  M.VerticalInvFoldedPair u u' d ∨ M.HorizontalNegFoldedPair u u' d ∨ M.HorizontalDeckFoldedPair u u' d

lemma closedPieceMap_eq_pieceMap_of_mem_middleDomain (M : QuotientModel g C X) {u : ComplexTwoSpace} (hu : u ∈ g.middleDomain) : M.closedPieceMap u = M.pieceMap (.middle, true) u := by
  unfold QuotientModel.closedPieceMap; rw [if_pos hu]

lemma middlePieceAwayFromCorners_subset_setOfLogRadiusGe : g.middlePieceAwayFromCorners ⊆ g.setOfLogRadiusGe 0 := fun _ h => h.1

lemma scaledLogNorm_nonneg_of_mem_setOfLogRadiusGe {u : ComplexTwoSpace} (hu : u ∈ g.setOfLogRadiusGe 0) {D : TubeFace} {p : ComplexTwoSpace} (hp : p ∈ g.normalizedTubeDomain D)
    (he : g.normalizedTubeChart D p = u) : 0 ≤ g.scaledLogNorm p.1 := hu.2 D p hp he

lemma scaledLogNorm_eq_neg_of_norm_eq_inv {z z' : ℂ} (h : ‖z'‖ = ‖z‖⁻¹) : g.scaledLogNorm z' = -g.scaledLogNorm z := by
  unfold GluingData.scaledLogNorm logNorm; rw [h, Real.log_inv, neg_div]

lemma norm_eq_one_of_scaledLogNorm_eq_zero (hr : 0 < g.heightUnit) {z : ℂ} (hz : z ≠ 0) (h : g.scaledLogNorm z = 0) : ‖z‖ = 1 := by
  unfold GluingData.scaledLogNorm logNorm at h
  have : Real.log ‖z‖ = 0 := by
    rcases div_eq_zero_iff.mp h with h | h
    · exact h
    · exact absurd h hr.ne'
  exact Real.eq_one_of_pos_of_log_eq_zero (norm_pos_iff.mpr hz) this

lemma scaledLogNorm_eq_zero_of_norm_eq_one {z : ℂ} (h : ‖z‖ = 1) : g.scaledLogNorm z = 0 := by
  simp [GluingData.scaledLogNorm, logNorm, h]

lemma piece_eq_middle_of_relAfterWalls {a b : LabeledPiece × ComplexTwoSpace} (h : g.RelAfterWalls a b) (ha : a.1.1 = .middle) : b.1.1 = .middle := by
  rcases h with ⟨-, rfl⟩ | ⟨a', b', ⟨-, rfl⟩, hΦ, ⟨-, rfl⟩⟩
  · exact ha
  · rcases hΦ with (h | h) | (h | h) <;> first | exact h.2.1 | exact h.1

lemma eq_of_relAfterWalls_of_ne_middle {a b : LabeledPiece × ComplexTwoSpace} (h : g.RelAfterWalls a b) (ha : a.1.1 ≠ .middle) : b = a := by
  rcases h with ⟨-, rfl⟩ | ⟨a', b', ⟨-, rfl⟩, hΦ, ⟨-, rfl⟩⟩
  · rfl
  · exfalso; rcases hΦ with (h | h) | (h | h) <;> first | exact ha h.1 | exact ha h.2.1

lemma eq_of_relAfterFolds_of_ne_middle {a b : LabeledPiece × ComplexTwoSpace} (h : g.RelAfterFolds a b) (ha : a.1.1 ≠ .middle) : b = a := by
  rcases h with h | ⟨a', b', h1, hΦ, -⟩
  · exact eq_of_relAfterWalls_of_ne_middle h ha
  · exfalso
    have := eq_of_relAfterWalls_of_ne_middle h1 ha
    subst this
    rcases hΦ with h | h | h | h <;> exact ha h.1

lemma sectors_endPiece_ne_middle (i : Fin 6) : (g.sectors i).endPiece ≠ .middle := by
  fin_cases i <;> simp [GluingData.sectors]

lemma relAfterFolds_of_relAfterSectors {a b : LabeledPiece × ComplexTwoSpace} (h : g.RelAfterSectors a b) (ha : a.1.1 = .middle) (hb : b.1.1 = .middle) : g.RelAfterFolds a b := by
  rcases h with h | ⟨a', b', h1, hΦ, h2⟩
  · exact h
  · exfalso
    have ha' : a'.1.1 = .middle := by
      rcases h1 with h1 | ⟨a'', b'', h1, hΦ2, h1'⟩
      · exact piece_eq_middle_of_relAfterWalls h1 ha
      · apply piece_eq_middle_of_relAfterWalls h1'
        rcases hΦ2 with h | h | h | h <;> exact h.2.1
    have hb' : b'.1.1 ≠ .middle := by
      rcases hΦ with ⟨i, -, h, -⟩ | ⟨i, -, h, -⟩
      · rw [h]; exact sectors_endPiece_ne_middle _
      · rw [h] at ha'; exact (sectors_endPiece_ne_middle _ ha').elim
    have := eq_of_relAfterFolds_of_ne_middle h2 hb'
    rw [this] at hb; exact hb' hb

lemma relAfterSectors_of_relAfterWalls {a b : LabeledPiece × ComplexTwoSpace} (h : g.RelAfterWalls a b) : g.RelAfterSectors a b := Or.inl (Or.inl h)

lemma pieceMap_middle_eq_or_eq_involution (M : QuotientModel g C X) {u : ComplexTwoSpace} (hu : u ∈ g.middleDomain) (β : Bool) :
    M.pieceMap (.middle, β) u = M.closedPieceMap u ∨ M.pieceMap (.middle, β) u = M.tubularInvolution.involution (M.closedPieceMap u) := by
  rw [closedPieceMap_eq_pieceMap_of_mem_middleDomain M hu]
  cases β with
  | true => exact Or.inl rfl
  | false =>
    right
    have h2 := M.involution_pieceMap (.middle, true) u hu
    simp only [swapLabel, Bool.not_true] at h2
    exact h2.symm

lemma involution_ne_of_relAfterSectors (M : QuotientModel g C X) {u v : ComplexTwoSpace} (hu : u ∈ g.middleDomain) (hv : v ∈ g.middleDomain) (β γ : Bool)
    (h : g.RelAfterSectors ((.middle, β), u) ((.middle, γ), v)) (hv' : M.tubularInvolution.involution (M.closedPieceMap v) ≠ M.closedPieceMap v) :
    M.tubularInvolution.involution (M.closedPieceMap u) ≠ M.closedPieceMap u := by
  intro hfix
  have he := (M.isQuotientPresentation.eq_iff_rel (.middle, β) (.middle, γ) u hu v hv).mpr h
  have hx : M.tubularInvolution.involution (M.pieceMap (.middle, β) u) = M.pieceMap (.middle, β) u := by
    rcases pieceMap_middle_eq_or_eq_involution M hu β with h1 | h1 <;> rw [h1]
    · exact hfix
    · rw [M.tubularInvolution.involution_involution, hfix]
  rw [he] at hx
  rcases pieceMap_middle_eq_or_eq_involution M hv γ with h1 | h1 <;> rw [h1] at hx
  · exact hv' hx
  · apply hv'
    rw [M.tubularInvolution.involution_involution] at hx
    exact hx.symm

lemma gluedPairRel_of_pairGluing (M : QuotientModel g C X) (hr : 0 < g.heightUnit) (hne : ∀ D, ∀ p ∈ g.normalizedTubeDomain D, p.1 ≠ 0)
    {a b : LabeledPiece × ComplexTwoSpace} (h : g.PairGluing a b) (ha : a.2 ∈ M.offFixedPieceAwayFromCorners) (hb : b.2 ∈ g.setOfLogRadiusGe 0) : GluedPairRel M a.2 b.2 := by
  rcases h with ⟨-, -, -, -, -, p, hp, p', hp', h1, h2, -, rfl⟩ |
    ⟨-, -, -, -, -, p, hp, p', hp', h1, h2, -, rfl⟩
  · have n1 := scaledLogNorm_nonneg_of_mem_setOfLogRadiusGe (middlePieceAwayFromCorners_subset_setOfLogRadiusGe ha.1) hp h1
    have n2 := scaledLogNorm_nonneg_of_mem_setOfLogRadiusGe hb hp' h2
    have hn : g.scaledLogNorm (horizontalGluingMap p).1 = -g.scaledLogNorm p.1 := scaledLogNorm_eq_neg_of_norm_eq_inv (by simp [horizontalGluingMap, norm_inv])
    rw [hn] at n2
    have h1' : ‖p.1‖ = 1 := norm_eq_one_of_scaledLogNorm_eq_zero hr (hne _ _ hp) (by linarith)
    exact ⟨_, Or.inl ⟨⟨p, hp, h1', ha, h1.symm, h2.symm⟩, rfl⟩⟩
  · have n1 := scaledLogNorm_nonneg_of_mem_setOfLogRadiusGe (middlePieceAwayFromCorners_subset_setOfLogRadiusGe ha.1) hp h1
    have n2 := scaledLogNorm_nonneg_of_mem_setOfLogRadiusGe hb hp' h2
    have hn : g.scaledLogNorm (verticalGluingMap p).1 = -g.scaledLogNorm p.1 := scaledLogNorm_eq_neg_of_norm_eq_inv (by simp [BubbleGluing.verticalGluingMap, norm_inv])
    rw [hn] at n2
    have h1' : ‖p.1‖ = 1 := norm_eq_one_of_scaledLogNorm_eq_zero hr (hne _ _ hp) (by linarith)
    exact ⟨_, Or.inr (Or.inl ⟨⟨p, hp, h1', ha, h1.symm, h2.symm⟩, rfl⟩)⟩

lemma eqvGen_gluedPairRel_of_relAfterWalls (M : QuotientModel g C X) (hr : 0 < g.heightUnit) (hne : ∀ D, ∀ p ∈ g.normalizedTubeDomain D, p.1 ≠ 0)
    {a b : LabeledPiece × ComplexTwoSpace} (h : g.RelAfterWalls a b) (ha : a.2 ∈ M.offFixedPieceAwayFromCorners)
    (hb : b.2 ∈ M.offFixedPieceAwayFromCorners) : Relation.EqvGen (GluedPairRel M) a.2 b.2 := by
  rcases h with ⟨-, rfl⟩ | ⟨a', b', ⟨-, rfl⟩, hΦ, ⟨-, rfl⟩⟩
  · exact Relation.EqvGen.refl _
  · rcases hΦ with h | h
    · exact Relation.EqvGen.rel _ _ (gluedPairRel_of_pairGluing M hr hne h ha (middlePieceAwayFromCorners_subset_setOfLogRadiusGe hb.1))
    · exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (gluedPairRel_of_pairGluing M hr hne h hb (middlePieceAwayFromCorners_subset_setOfLogRadiusGe ha.1)))

lemma truncLogRadius_nonneg {u : ComplexTwoSpace} (hu : u ∈ g.setOfLogRadiusGe 0) (D : TubeFace) : 0 ≤ g.truncLogRadius D 1 u := by
  unfold GluingData.truncLogRadius
  split_ifs with h
  · exact le_min (hu.2 D _ h.choose_spec.1 h.choose_spec.2) zero_le_one
  · exact zero_le_one

lemma exists_mem_domain_of_truncLogRadius_eq_zero {D : TubeFace} {u : ComplexTwoSpace} (h : g.truncLogRadius D 1 u = 0) :
    ∃ q ∈ g.normalizedTubeDomain D, g.normalizedTubeChart D q = u ∧ g.scaledLogNorm q.1 = 0 := by
  unfold GluingData.truncLogRadius at h
  split_ifs at h with hh
  · refine ⟨hh.choose, hh.choose_spec.1, hh.choose_spec.2, ?_⟩
    rcases min_choice (g.scaledLogNorm hh.choose.1) 1 with h' | h' <;> rw [h'] at h
    · exact h
    · norm_num at h
  · norm_num at h

lemma foldCutoff_nonneg {a : LabeledPiece × ComplexTwoSpace} (hM : a.1.1 = .middle) (hu : a.2 ∈ g.setOfLogRadiusGe 0) : 0 ≤ g.foldCutoff a := by
  unfold GluingData.foldCutoff; rw [if_pos hM]
  exact le_min (le_min (truncLogRadius_nonneg hu _) (truncLogRadius_nonneg hu _)) (le_min (truncLogRadius_nonneg hu _) (truncLogRadius_nonneg hu _))

lemma eq_zero_or_eq_zero_of_min_eq_zero {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : min x y = 0) : x = 0 ∨ y = 0 := by
  rcases min_choice x y with h' | h' <;> rw [h'] at h <;> simp [h]

lemma exists_fold_face_of_foldCutoff_eq_zero (hr : 0 < g.heightUnit) (hne : ∀ D, ∀ p ∈ g.normalizedTubeDomain D, p.1 ≠ 0)
    {a : LabeledPiece × ComplexTwoSpace} (hM : a.1.1 = .middle) (hu : a.2 ∈ g.setOfLogRadiusGe 0) (h : g.foldCutoff a = 0) :
    ∃ D : TubeFace, (D = .verticalDeck ∨ D = .verticalInv ∨ D = .horizontalNeg ∨ D = .horizontalDeck) ∧
      ∃ q ∈ g.normalizedTubeDomain D, g.normalizedTubeChart D q = a.2 ∧ ‖q.1‖ = 1 := by
  unfold GluingData.foldCutoff at h; rw [if_pos hM] at h
  have r := fun D => truncLogRadius_nonneg (g := g) hu D
  have fin : ∀ D, g.truncLogRadius D 1 a.2 = 0 → ∃ q ∈ g.normalizedTubeDomain D, g.normalizedTubeChart D q = a.2 ∧ ‖q.1‖ = 1 := by
    intro D hD
    obtain ⟨q, hq, he, hl⟩ := exists_mem_domain_of_truncLogRadius_eq_zero hD
    exact ⟨q, hq, he, norm_eq_one_of_scaledLogNorm_eq_zero hr (hne _ _ hq) hl⟩
  rcases eq_zero_or_eq_zero_of_min_eq_zero (le_min (r _) (r _)) (le_min (r _) (r _)) h with h | h
  · rcases eq_zero_or_eq_zero_of_min_eq_zero (r _) (r _) h with h | h
    · exact ⟨_, Or.inl rfl, fin _ h⟩
    · exact ⟨_, Or.inr (Or.inl rfl), fin _ h⟩
  · rcases eq_zero_or_eq_zero_of_min_eq_zero (r _) (r _) h with h | h
    · exact ⟨_, Or.inr (Or.inr (Or.inl rfl)), fin _ h⟩
    · exact ⟨_, Or.inr (Or.inr (Or.inr rfl)), fin _ h⟩

end MonopoleEquations.GluedPairEquivalence
