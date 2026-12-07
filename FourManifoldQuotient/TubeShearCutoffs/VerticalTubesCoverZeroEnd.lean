import FourManifoldQuotient.TubeShearCutoffs.CutoffShearAndTubeProperties

open scoped Topology
open Set Metric Complex

noncomputable section
namespace FourManifoldQuotient
namespace VerticalTubeRelation

lemma mul_one_sub_mul_eq_of_div_eq_inv (x y f χ : ℂ) (h1 : 1 - x * y ≠ 0) (h4 : 4 - χ * x * (1 + f) ≠ 0)
    (h : (4 * f + χ * x * (1 + f)) / (4 - χ * x * (1 + f)) = (1 - x * y)⁻¹) :
    (4 * f + χ * x * (1 + f)) * (1 - x * y) = 4 - χ * x * (1 + f) := by
  rw [div_eq_iff h4] at h
  rw [h]; field_simp

lemma two_mul_sub_one_mul_eq_of_mul_one_sub_mul_eq (x y f : ℂ) (h : (4 * f + 1 * x * (1 + f)) * (1 - x * y) = 4 - 1 * x * (1 + f)) :
    2 * (f - 1) * (2 - x * y) = x * ((2 + x) * y - 2) * (f + 1) := by
  linear_combination h

lemma verticalTube_div_eq_of_relation (k : Parameters) (v : ComplexTwoSpace) (f : ℂ) (hx : v.1 ≠ 0) (hL : 0 < k.interpolatedNorm f)
    (h4' : 4 * f + (k.cutoffNearOne f : ℂ) * v.1 * (1 + f) ≠ 0)
    (hrel : (4 * f + (k.cutoffNearOne f : ℂ) * v.1 * (1 + f)) * (1 - v.1 * v.2) =
      4 - (k.cutoffNearOne f : ℂ) * v.1 * (1 + f)) :
    k.verticalTube (v.1 / ((Real.exp (-k.neckLength) * Real.sqrt (k.interpolatedNorm f) : ℝ) : ℂ), f) = v := by
  have hr : ((Real.exp (-k.neckLength) * Real.sqrt (k.interpolatedNorm f) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (mul_pos (Real.exp_pos _) (Real.sqrt_pos.2 hL)).ne'
  obtain ⟨x, y⟩ := v
  simp only at hx h4' hrel ⊢
  simp only [Parameters.verticalTube, div_mul_cancel₀ x hr]
  refine Prod.ext rfl ?_
  simp only
  rw [div_eq_iff (mul_ne_zero hx h4')]
  linear_combination hrel

lemma lt_mul_sqrt_of_lt_sq (a L E : ℝ) (ha : 0 < a) (hL : a ≤ L) (hE : 0 < E) (h : a < E ^ 2) :
    a < E * Real.sqrt L := by
  have h1 : Real.sqrt a < E := (Real.sqrt_lt' hE).2 h
  have h2 : Real.sqrt a ≤ Real.sqrt L := Real.sqrt_le_sqrt hL
  have h3 : 0 < Real.sqrt a := Real.sqrt_pos.2 ha
  calc a = Real.sqrt a * Real.sqrt a := (Real.mul_self_sqrt ha.le).symm
    _ < E * Real.sqrt a := mul_lt_mul_of_pos_right h1 h3
    _ ≤ E * Real.sqrt L := mul_le_mul_of_nonneg_left h2 hE.le

lemma add_one_ne_zero_of_norm_sub_one_lt (f : ℂ) (c : ℝ) (hc : c < 1 / 4) (h : ‖f - 1‖ < c) : f + 1 ≠ 0 := by
  intro h0
  have : f = -1 := by linear_combination h0
  rw [this] at h
  have h2 : ‖(-1 : ℂ) - 1‖ = 2 := by norm_num
  linarith

lemma two_sub_mul_ne_zero_and_mul_sub_two_ne_zero (x y f f' : ℂ) (hx : x ≠ 0) (hf : f + 1 ≠ 0) (hf' : f' + 1 ≠ 0)
    (rA : 2 * (f - 1) * (2 - x * y) = x * ((2 + x) * y - 2) * (f + 1))
    (rB : 2 * (f' - 1) * ((2 + x) * y - 2) = x * (2 - x * y) * (f' + 1)) :
    2 - x * y ≠ 0 ∧ (2 + x) * y - 2 ≠ 0 := by
  have key : ¬ (2 - x * y = 0 ∧ (2 + x) * y - 2 = 0) := by
    rintro ⟨hA0, hB0⟩
    have : (2 : ℂ) = 0 := by linear_combination hA0 + x / 2 * (hA0 + hB0)
    norm_num at this
  constructor
  · intro hA0
    apply key ⟨hA0, ?_⟩
    rw [hA0, mul_zero] at rA
    rcases mul_eq_zero.1 rA.symm with h | h
    · rcases mul_eq_zero.1 h with h | h
      · exact absurd h hx
      · exact h
    · exact absurd h hf
  · intro hB0
    apply key ⟨?_, hB0⟩
    rw [hB0, mul_zero] at rB
    rcases mul_eq_zero.1 rB.symm with h | h
    · rcases mul_eq_zero.1 h with h | h
      · exact absurd h hx
      · exact h
    · exact absurd h hf'

end VerticalTubeRelation

open VerticalTubeRelation in
theorem verticalTubesCoverZeroEnd_holds [Fact BasicCutoffProperties] [Fact GenericLocusSymmetries] [Fact VerticalShearEstimates] : VerticalTubesCoverZeroEnd := by
  have B : BasicCutoffProperties := Fact.out
  have S : GenericLocusSymmetries := Fact.out
  filter_upwards [B.eventually_isSmall (1 / 4) (by norm_num), (Fact.out : VerticalShearEstimates)] with k hk hV
  obtain ⟨hc0, hc1, -, -⟩ : 0 < k.cutoffRadius ∧ k.cutoffRadius < 1 / 4 ∧ _ ∧ _ := hk
  obtain ⟨⟨g, hg⟩, hb⟩ := hV
  intro t ht
  have mk : ∀ v : ComplexTwoSpace, v.1 ≠ 0 → v.1 * v.2 ≠ 1 → ‖v.1‖ < k.cutoffRadius ^ 2 → g (v.1, rulingCoordinate v) ≠ 1 →
      ‖v.1‖ < Real.exp t * (Real.exp (-k.neckLength) * Real.sqrt (k.interpolatedNorm (g (v.1, rulingCoordinate v)))) →
      ∃ p ∈ TubeFace.chartDomain .vertical, ‖p.1‖ < Real.exp t ∧ k.verticalTube p = v := by
    intro v hx hxy hs hf1 hN
    obtain ⟨-, hGG, -, -⟩ := hg v.1 (rulingCoordinate v) hs
    set f := g (v.1, rulingCoordinate v) with hfd
    obtain ⟨-, h4, h4'⟩ := hb v.1 f hs
    have h1 : 1 - v.1 * v.2 ≠ 0 := sub_ne_zero.2 (Ne.symm hxy)
    have hf0 : f ≠ 0 := by
      intro h0
      have hchi : k.cutoffNearOne 0 = 0 := B.cutoffNearOne_eq_zero k 0 hc0 (by simp; linarith)
      have h00 : k.tubeShear v.1 f = 0 := by simp [Parameters.tubeShear, h0, hchi]
      rw [hGG] at h00
      simp [rulingCoordinate] at h00
      exact h1 h00
    have hL : 0 < k.interpolatedNorm f := B.interpolatedNorm_pos k f hc0 (by linarith) hf1
    have hr : 0 < Real.exp (-k.neckLength) * Real.sqrt (k.interpolatedNorm f) :=
      mul_pos (Real.exp_pos _) (Real.sqrt_pos.2 hL)
    have hrel := mul_one_sub_mul_eq_of_div_eq_inv v.1 v.2 f (k.cutoffNearOne f) h1 h4 hGG
    have hn : ‖v.1 / ((Real.exp (-k.neckLength) * Real.sqrt (k.interpolatedNorm f) : ℝ) : ℂ)‖ < Real.exp t := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le]
      exact (div_lt_iff₀ hr).2 hN
    refine ⟨(v.1 / ((Real.exp (-k.neckLength) * Real.sqrt (k.interpolatedNorm f) : ℝ) : ℂ), f), ?_, hn,
      verticalTube_div_eq_of_relation k v f hx hL (h4' hf0) hrel⟩
    simp only [TubeFace.chartDomain, TubeFace.thirdPuncture, Set.mem_ofPred_eq]
    refine ⟨div_ne_zero hx (by exact_mod_cast hr.ne'), hn.trans (Real.exp_lt_exp.2 ht), hf0, hf1⟩
  refine ⟨min (k.cutoffRadius ^ 2) (min (Real.exp t * (Real.exp (-k.neckLength) * Real.sqrt (k.cutoffRadius / 2)))
    ((Real.exp t * Real.exp (-k.neckLength)) ^ 2)), by positivity, ?_⟩
  intro u hu hx
  have hη1 := lt_of_lt_of_le hx (min_le_left _ _)
  have hη2 := lt_of_lt_of_le hx ((min_le_right _ _).trans (min_le_left _ _))
  have hη3 := lt_of_lt_of_le hx ((min_le_right _ _).trans (min_le_right _ _))
  have hdu : deckInvolution u ∈ genericLocus := S.mapsTo_genericLocus.1 hu
  have hdd : deckInvolution (deckInvolution u) = u := (S.involutive u hu).1
  obtain ⟨hx0, hy1, hxy, hxy'⟩ := hu
  have hx0' : 0 < ‖u.1‖ := norm_pos_iff.2 hx0
  have far : ∀ f : ℂ, k.cutoffRadius ≤ ‖f - 1‖ → f ≠ 1 ∧
      ‖u.1‖ < Real.exp t * (Real.exp (-k.neckLength) * Real.sqrt (k.interpolatedNorm f)) := by
    intro f hf
    refine ⟨by rintro rfl; rw [sub_self, norm_zero] at hf; linarith, hη2.trans_le ?_⟩
    have := B.half_cutoffRadius_le_interpolatedNorm k f hc0 hc1 hf
    gcongr
  by_cases c1 : k.cutoffRadius ≤ ‖g (u.1, rulingCoordinate u) - 1‖
  · obtain ⟨p, hp, hpn, hpe⟩ := mk u hx0 hxy hη1 (far _ c1).1 (far _ c1).2
    exact ⟨p, hp, hpn, Or.inl hpe⟩
  by_cases c2 : k.cutoffRadius ≤ ‖g ((deckInvolution u).1, rulingCoordinate (deckInvolution u)) - 1‖
  · obtain ⟨p, hp, hpn, hpe⟩ := mk (deckInvolution u) hdu.1 hdu.2.2.1 hη1 (far _ c2).1 (far _ c2).2
    exact ⟨p, hp, hpn, Or.inr (by rw [hpe, hdd])⟩
  rw [not_le] at c1 c2
  set f := g (u.1, rulingCoordinate u) with hfd
  set f' := g ((deckInvolution u).1, rulingCoordinate (deckInvolution u)) with hfd'
  have hm : (1 + u.1) * u.2 - 1 ≠ 0 := sub_ne_zero.2 hxy'
  have hchi : k.cutoffNearOne f = 1 := B.cutoffNearOne_eq_one k f hc0 c1.le
  have hchi' : k.cutoffNearOne f' = 1 := B.cutoffNearOne_eq_one k f' hc0 c2.le
  have hf1 := add_one_ne_zero_of_norm_sub_one_lt f k.cutoffRadius hc1 c1
  have hf1' := add_one_ne_zero_of_norm_sub_one_lt f' k.cutoffRadius hc1 c2
  have hxy1 : 1 - u.1 * u.2 ≠ 0 := sub_ne_zero.2 (Ne.symm hxy)
  have hxy2 : 1 - (deckInvolution u).1 * (deckInvolution u).2 ≠ 0 := sub_ne_zero.2 (Ne.symm hdu.2.2.1)
  obtain ⟨-, hG, -, -⟩ := hg u.1 (rulingCoordinate u) hη1
  obtain ⟨-, hG', -, -⟩ := hg (deckInvolution u).1 (rulingCoordinate (deckInvolution u)) hη1
  obtain ⟨-, h4, -⟩ := hb u.1 f hη1
  obtain ⟨-, h4', -⟩ := hb (deckInvolution u).1 f' hη1
  have r1 := mul_one_sub_mul_eq_of_div_eq_inv u.1 u.2 f (k.cutoffNearOne f) hxy1 h4 hG
  have r2 := mul_one_sub_mul_eq_of_div_eq_inv (deckInvolution u).1 (deckInvolution u).2 f' (k.cutoffNearOne f') hxy2 h4' hG'
  rw [hchi, Complex.ofReal_one] at r1
  rw [hchi', Complex.ofReal_one] at r2
  have rA := two_mul_sub_one_mul_eq_of_mul_one_sub_mul_eq _ _ _ r1
  have rB0 := two_mul_sub_one_mul_eq_of_mul_one_sub_mul_eq _ _ _ r2
  have hy' : (deckInvolution u).2 = u.2 / ((1 + u.1) * u.2 - 1) := rfl
  have hx' : (deckInvolution u).1 = u.1 := rfl
  rw [hy', hx'] at rB0
  have hw : u.2 / ((1 + u.1) * u.2 - 1) * ((1 + u.1) * u.2 - 1) = u.2 := div_mul_cancel₀ _ hm
  have rB : 2 * (f' - 1) * ((2 + u.1) * u.2 - 2) = u.1 * (2 - u.1 * u.2) * (f' + 1) := by
    linear_combination ((1 + u.1) * u.2 - 1) * rB0 +
      (2 * u.1 * (f' - 1) + u.1 * (2 + u.1) * (f' + 1)) * hw
  obtain ⟨hA, hB⟩ := two_sub_mul_ne_zero_and_mul_sub_two_ne_zero u.1 u.2 f f' hx0 hf1 hf1' rA rB
  have eA : localCoordAtOne f * (2 - u.1 * u.2) = u.1 * ((2 + u.1) * u.2 - 2) := by
    rw [localCoordAtOne, div_mul_eq_mul_div, div_eq_iff hf1]; linear_combination rA
  have eB : localCoordAtOne f' * ((2 + u.1) * u.2 - 2) = u.1 * (2 - u.1 * u.2) := by
    rw [localCoordAtOne, div_mul_eq_mul_div, div_eq_iff hf1']; linear_combination rB
  have nA := congrArg norm eA
  have nB := congrArg norm eB
  simp only [norm_mul] at nA nB
  have hApos := norm_pos_iff.2 hA
  have hBpos := norm_pos_iff.2 hB
  have hLL : k.interpolatedNorm f = ‖localCoordAtOne f‖ := by simp [Parameters.interpolatedNorm, hchi]
  have hLL' : k.interpolatedNorm f' = ‖localCoordAtOne f'‖ := by simp [Parameters.interpolatedNorm, hchi']
  have near : ∀ w : ℂ, ‖u.1‖ ≤ ‖localCoordAtOne w‖ → k.interpolatedNorm w = ‖localCoordAtOne w‖ → w ≠ 1 ∧
      ‖u.1‖ < Real.exp t * (Real.exp (-k.neckLength) * Real.sqrt (k.interpolatedNorm w)) := by
    intro w hw hLw
    refine ⟨?_, ?_⟩
    · have hX : localCoordAtOne w ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le hx0' hw)
      rintro rfl; apply hX; simp [localCoordAtOne]
    · rw [← mul_assoc]
      exact lt_mul_sqrt_of_lt_sq _ _ _ hx0' (hLw ▸ hw) (by positivity) hη3
  rcases le_total ‖2 - u.1 * u.2‖ ‖(2 + u.1) * u.2 - 2‖ with hAB | hAB
  · have hge : ‖u.1‖ ≤ ‖localCoordAtOne f‖ := by
      refine le_of_mul_le_mul_right ?_ hApos
      rw [nA]; exact mul_le_mul_of_nonneg_left hAB (norm_nonneg _)
    obtain ⟨p, hp, hpn, hpe⟩ := mk u hx0 hxy hη1 (near f hge hLL).1 (near f hge hLL).2
    exact ⟨p, hp, hpn, Or.inl hpe⟩
  · have hge : ‖u.1‖ ≤ ‖localCoordAtOne f'‖ := by
      refine le_of_mul_le_mul_right ?_ hBpos
      rw [nB]; exact mul_le_mul_of_nonneg_left hAB (norm_nonneg _)
    obtain ⟨p, hp, hpn, hpe⟩ := mk (deckInvolution u) hdu.1 hdu.2.2.1 hη1 (near f' hge hLL').1
      (near f' hge hLL').2
    exact ⟨p, hp, hpn, Or.inr (by rw [hpe, hdd])⟩

instance instFactVerticalTubesCoverZeroEnd [Fact BasicCutoffProperties] [Fact GenericLocusSymmetries] [Fact VerticalShearEstimates] :
    Fact VerticalTubesCoverZeroEnd := ⟨verticalTubesCoverZeroEnd_holds⟩

end FourManifoldQuotient
