import MonopoleEquations.QuotientGluingModel.TubeAtlas
open Set Metric Complex FourManifoldQuotient Filter
noncomputable section
namespace MonopoleEquations.VerticalTubeCorners
open MonopoleEquations.BubbleGluing

lemma norm_fst_lt_one_of_mem_verticalTubeDomain (k : Parameters) (hk : k.IsSmall (1 / 1000)) (hB : BasicCutoffProperties) (p : ComplexTwoSpace) (hp : p ∈ verticalTubeDomain k) :
    ‖p.1‖ < 1 := by
  obtain ⟨hc0, hc1, -, hd⟩ := hk
  obtain ⟨-, h2, -, -⟩ := hp
  have hLL := (hB.interpolatedNorm_le k p.2 hc0 (by linarith)).1
  have hs : Real.sqrt (k.interpolatedNorm p.2) ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
  have hc4 : k.cutoffRadius ^ 4 < 1 := pow_lt_one₀ hc0.le (by linarith) (by norm_num)
  have hdel : tubeRadius k < 1 := by
    unfold tubeRadius
    nlinarith
  have hdel0 : 0 ≤ tubeRadius k := (Real.exp_pos _).le
  calc ‖p.1‖ < tubeRadius k * Real.sqrt (k.interpolatedNorm p.2) := h2
    _ ≤ tubeRadius k * 1 := mul_le_mul_of_nonneg_left hs hdel0
    _ < 1 := by linarith

lemma ne_neg_inv_of_norm_lt_one {a b : ℂ} (ha : a ≠ 0) (hb1 : ‖b‖ < 1) (ha1 : ‖a‖ < 1) : a ≠ -b⁻¹ := by
  intro h
  have hb : b ≠ 0 := by
    rintro rfl
    simp at h
    exact ha h
  have e : ‖a‖ = ‖b‖⁻¹ := by rw [h, norm_neg, norm_inv]
  have hbpos : 0 < ‖b‖ := norm_pos_iff.mpr hb
  have : 1 < ‖b‖⁻¹ := (one_lt_inv₀ hbpos).mpr hb1
  linarith

lemma tubePairOverlapsAtCorners_vertical_verticalInvDeck (k : Parameters) (hk : k.IsSmall (1 / 1000)) (hB : BasicCutoffProperties) (hS : IsOrderFourSymmetry) :
    TubePairOverlapsAtCorners k .vertical .verticalInvDeck := by
  intro p hp p' hp'
  change p ∈ verticalTubeDomain k at hp
  change p' ∈ verticalTubeDomain k at hp'
  constructor
  · intro h
    exfalso
    have h1 := congrArg Prod.fst h
    change (verticalTubeChart k p).1 = (negInversionSymmetry (verticalTubeChart k p')).1 at h1
    rw [(hS.fst_apply _).1] at h1
    change p.1 = -(p'.1)⁻¹ at h1
    exact ne_neg_inv_of_norm_lt_one hp.1 (norm_fst_lt_one_of_mem_verticalTubeDomain k hk hB p' hp') (norm_fst_lt_one_of_mem_verticalTubeDomain k hk hB p hp) h1
  · rintro (h | h) <;> exact h.elim

lemma tubePairOverlapsAtCorners_vertical_verticalInv (k : Parameters) (hk : k.IsSmall (1 / 1000)) (hB : BasicCutoffProperties) (hS : IsOrderFourSymmetry) :
    TubePairOverlapsAtCorners k .vertical .verticalInv := by
  intro p hp p' hp'
  change p ∈ verticalTubeDomain k at hp
  change p' ∈ verticalTubeDomain k at hp'
  constructor
  · intro h
    exfalso
    have h1 := congrArg Prod.fst h
    change (verticalTubeChart k p).1 = (negInversionSymmetry (deckInvolution (verticalTubeChart k p'))).1 at h1
    rw [(hS.fst_apply _).1, (hS.fst_apply _).2] at h1
    change p.1 = -(p'.1)⁻¹ at h1
    exact ne_neg_inv_of_norm_lt_one hp.1 (norm_fst_lt_one_of_mem_verticalTubeDomain k hk hB p' hp') (norm_fst_lt_one_of_mem_verticalTubeDomain k hk hB p hp) h1
  · rintro (h | h) <;> exact h.elim

def rescaledNormalCoord (k : Parameters) (p : ComplexTwoSpace) : ℂ := p.1 / (Real.exp (-k.neckLength) * Real.sqrt (k.interpolatedNorm p.2) : ℝ)

lemma rescaledNormalCoord_mul_sqrt_norm_eq (k : Parameters) (hc0 : 0 < k.cutoffRadius) (hc1 : k.cutoffRadius < 1 / 4) (hB : BasicCutoffProperties) (p : ComplexTwoSpace)
    (h1 : p.2 ≠ 1) (ha : ‖p.2 - 1‖ < k.cutoffRadius) :
    rescaledNormalCoord k p * ((Real.exp (-k.neckLength) * Real.sqrt ‖localCoordAtOne p.2‖ : ℝ) : ℂ) = p.1 ∧
      rescaledNormalCoord k p * ((Real.sqrt ‖localCoordAtOne p.2‖ : ℝ) : ℂ) = p.1 / ((Real.exp (-k.neckLength) : ℝ) : ℂ) := by
  have hL : k.interpolatedNorm p.2 = ‖localCoordAtOne p.2‖ := by
    unfold Parameters.interpolatedNorm
    rw [hB.cutoffNearOne_eq_one k p.2 hc0 ha.le]
    ring
  have hs : 0 < Real.sqrt ‖localCoordAtOne p.2‖ := Real.sqrt_pos.mpr (hL ▸ hB.interpolatedNorm_pos k p.2 hc0 hc1 h1)
  have hE := Real.exp_pos (-k.neckLength)
  have hsc : ((Real.sqrt ‖localCoordAtOne p.2‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have hEc : ((Real.exp (-k.neckLength) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hE.ne'
  have hne : ((Real.exp (-k.neckLength) * Real.sqrt ‖localCoordAtOne p.2‖ : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (mul_pos hE hs).ne'
  unfold rescaledNormalCoord
  rw [hL]
  refine ⟨div_mul_cancel₀ _ hne, ?_⟩
  push_cast
  field_simp

lemma isIndexTwoCorner_iff_isCornerIndexTwo (k : Parameters) (hc0 : 0 < k.cutoffRadius) (hc1 : k.cutoffRadius < 1 / 4) (hB : BasicCutoffProperties) (p p' : ComplexTwoSpace)
    (h1 : p.2 ≠ 1) (h1' : p'.2 ≠ 1) :
    k.IsIndexTwoCorner (rescaledNormalCoord k p, p.2) (rescaledNormalCoord k p', p'.2) ↔ IsCornerIndexTwo k p p' := by
  have hEc : ((Real.exp (-k.neckLength) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos (-k.neckLength)).ne'
  unfold Parameters.IsIndexTwoCorner IsCornerIndexTwo
  simp only
  constructor
  · rintro ⟨ha, hb, hc, hd⟩
    obtain ⟨k1, k2⟩ := rescaledNormalCoord_mul_sqrt_norm_eq k hc0 hc1 hB p h1 ha
    obtain ⟨k1', k2'⟩ := rescaledNormalCoord_mul_sqrt_norm_eq k hc0 hc1 hB p' h1' hb
    rw [k2, k2'] at hc
    rw [k1] at hd
    exact ⟨ha, hb, (div_left_inj' hEc).mp hc, hd⟩
  · rintro ⟨ha, hb, hc, hd⟩
    obtain ⟨k1, k2⟩ := rescaledNormalCoord_mul_sqrt_norm_eq k hc0 hc1 hB p h1 ha
    obtain ⟨k1', k2'⟩ := rescaledNormalCoord_mul_sqrt_norm_eq k hc0 hc1 hB p' h1' hb
    refine ⟨ha, hb, ?_, ?_⟩
    · rw [k2, k2', hc]
    · rw [k1]
      exact hd

lemma tubePairOverlapsAtCorners_vertical_verticalDeck (k : Parameters) (hk : k.IsSmall (1 / 1000)) (hB : BasicCutoffProperties) (hV : VerticalTubeEqRescaledChart)
    (hC : k.TubeChartsMeetAtCorners .vertical .verticalDeck) : TubePairOverlapsAtCorners k .vertical .verticalDeck := by
  intro p hp p' hp'
  change p ∈ verticalTubeDomain k at hp
  change p' ∈ verticalTubeDomain k at hp'
  obtain ⟨hc0, hc1, -, -⟩ := hk
  have hc14 : k.cutoffRadius < 1 / 4 := by linarith
  obtain ⟨e1, d1⟩ := hV k hc0 hc14 p hp.2.2.2
  obtain ⟨e1', d1'⟩ := hV k hc0 hc14 p' hp'.2.2.2
  have hP := d1.mp hp
  have hP' := d1'.mp hp'
  have key := hC _ hP _ hP'
  change k.verticalTube (rescaledNormalCoord k p, p.2) = deckInvolution (k.verticalTube (rescaledNormalCoord k p', p'.2)) ↔
    k.IsIndexTwoCorner (rescaledNormalCoord k p, p.2) (rescaledNormalCoord k p', p'.2) at key
  change verticalTubeChart k p = deckInvolution (verticalTubeChart k p') ↔ IsCornerIndexTwo k p p' ∨ False
  rw [e1, e1', ← isIndexTwoCorner_iff_isCornerIndexTwo k hc0 hc14 hB p p' hp.2.2.2 hp'.2.2.2, or_false]
  exact key

end MonopoleEquations.VerticalTubeCorners

namespace MonopoleEquations.BubbleGluing
open MonopoleEquations.VerticalTubeCorners

theorem verticalCornerOverlaps_holds [Fact VerticalTubeEqRescaledChart] [Fact IsOrderFourSymmetry] [Fact BasicCutoffProperties] [Fact EventuallyVerticalTubeCorners] : VerticalCornerOverlaps := by
  have hB : BasicCutoffProperties := Fact.out
  filter_upwards [hB.eventually_isSmall (1 / 1000) (by norm_num), (Fact.out : EventuallyVerticalTubeCorners)] with k hk hC
  exact ⟨tubePairOverlapsAtCorners_vertical_verticalDeck k hk hB Fact.out hC.1, tubePairOverlapsAtCorners_vertical_verticalInvDeck k hk hB Fact.out, tubePairOverlapsAtCorners_vertical_verticalInv k hk hB Fact.out⟩

instance instFactVerticalCornerOverlaps [Fact VerticalTubeEqRescaledChart] [Fact IsOrderFourSymmetry]
    [Fact BasicCutoffProperties] [Fact EventuallyVerticalTubeCorners] : Fact VerticalCornerOverlaps :=
  ⟨verticalCornerOverlaps_holds⟩

end MonopoleEquations.BubbleGluing
