import FourManifoldQuotient.TubeShearCutoffs.VerticalTubeCornerIdentities

open scoped Topology
open Set Metric Complex

noncomputable section
namespace FourManifoldQuotient
namespace VerticalTubeCornerCompatibility

structure CornerHypotheses (k : Parameters) : Prop where
  cutoffRadius_pos : 0 < k.cutoffRadius
  cutoffRadius_lt_quarter : k.cutoffRadius < 1 / 4
  verticalTube_mem_genericLocus : ∀ p ∈ TubeFace.chartDomain .vertical, k.verticalTube p ∈ genericLocus ∧ ‖(k.verticalTube p).1‖ < 1 / 4 * k.cutoffRadius ^ 2 ∧
    rulingCoordinate (k.verticalTube p) = k.tubeShear (k.verticalTube p).1 p.2 ∧ ‖rulingCoordinate (deckInvolution (k.verticalTube p)) - 1‖ < 1 / 4 * k.cutoffRadius
  tubeShear_estimates : ∀ x f, ‖x‖ < k.cutoffRadius ^ 2 → ‖k.tubeShear x f - f‖ ≤ 2 * ‖x‖ ∧
    (4 : ℂ) - (k.cutoffNearOne f : ℂ) * x * (1 + f) ≠ 0 ∧
    (f ≠ 0 → 4 * f + (k.cutoffNearOne f : ℂ) * x * (1 + f) ≠ 0)
  cutoffNearOne_eq_one : ∀ w, ‖w - 1‖ ≤ k.cutoffRadius → k.cutoffNearOne w = 1
  genericLocusSymmetries : GenericLocusSymmetries

variable {k : Parameters}

lemma norm_verticalTube_fst_lt_sq_cutoffRadius (H : CornerHypotheses k) {p : ComplexTwoSpace} (hp : p ∈ TubeFace.chartDomain .vertical) : ‖(k.verticalTube p).1‖ < k.cutoffRadius ^ 2 := by
  have := (H.verticalTube_mem_genericLocus p hp).2.1
  have := pow_pos H.cutoffRadius_pos 2
  linarith

lemma norm_verticalTube_fst_lt_one_and_ne_zero (H : CornerHypotheses k) {p : ComplexTwoSpace} (hp : p ∈ TubeFace.chartDomain .vertical) :
    ‖(k.verticalTube p).1‖ < 1 ∧ (k.verticalTube p).1 ≠ 0 := by
  refine ⟨?_, (H.verticalTube_mem_genericLocus p hp).1.1⟩
  have := norm_verticalTube_fst_lt_sq_cutoffRadius H hp
  have := H.cutoffRadius_pos; have := H.cutoffRadius_lt_quarter
  nlinarith

lemma one_add_ne_zero_of_norm_sub_one_lt (H : CornerHypotheses k) {f : ℂ} (h : ‖f - 1‖ < k.cutoffRadius) : 1 + f ≠ 0 := by
  intro h0
  have e : f = -1 := by linear_combination h0
  rw [e] at h
  norm_num at h
  have := H.cutoffRadius_lt_quarter
  linarith

lemma verticalTube_eq_deckInvolution_iff (H : CornerHypotheses k) {p p' : ComplexTwoSpace} (hp : p ∈ TubeFace.chartDomain .vertical) (hp' : p' ∈ TubeFace.chartDomain .vertical)
    (hc : k.cutoffNearOne p.2 = 1) (hc' : k.cutoffNearOne p'.2 = 1) (hf : 1 + p.2 ≠ 0) (hf' : 1 + p'.2 ≠ 0) :
    k.verticalTube p = deckInvolution (k.verticalTube p') ↔
      ((k.verticalTube p).1 = (k.verticalTube p').1 ∧ negLocalCoordAtOne p.2 * negLocalCoordAtOne p'.2 = (k.verticalTube p).1 ^ 2) := by
  obtain ⟨hm, -, -, -⟩ := H.verticalTube_mem_genericLocus p hp
  obtain ⟨hm', -, -, -⟩ := H.verticalTube_mem_genericLocus p' hp'
  have hB := (H.tubeShear_estimates _ p.2 (norm_verticalTube_fst_lt_sq_cutoffRadius H hp)).2.2 hp.2.2.1
  have hB' := (H.tubeShear_estimates _ p'.2 (norm_verticalTube_fst_lt_sq_cutoffRadius H hp')).2.2 hp'.2.2.1
  rw [hc, Complex.ofReal_one, one_mul, four_mul_add_mul_one_add_eq_mul _ _ hf] at hB
  rw [hc', Complex.ofReal_one, one_mul, four_mul_add_mul_one_add_eq_mul _ _ hf'] at hB'
  have hb := right_ne_zero_of_mul hB
  have hb' := right_ne_zero_of_mul hB'
  have hden : (1 + (k.verticalTube p').1) * (k.verticalTube p').2 - 1 ≠ 0 := sub_ne_zero.mpr hm'.2.2.2
  have hx : (k.verticalTube p).1 ≠ 0 := hm.1
  rw [Prod.ext_iff, deckInvolution_fst, deckInvolution_snd]
  rw [verticalTube_snd_of_cutoffNearOne_eq_one k p hc hf, verticalTube_snd_of_cutoffNearOne_eq_one k p' hc' hf']
  rw [verticalTube_snd_of_cutoffNearOne_eq_one k p' hc' hf'] at hden
  generalize (k.verticalTube p).1 = x at *
  generalize (k.verticalTube p').1 = x' at *
  constructor
  · rintro ⟨h1, h2⟩
    subst h1
    exact ⟨rfl, (tube_snd_eq_deck_iff_mul_eq_sq x _ _ hx hb hb' hden).1 h2⟩
  · rintro ⟨h1, h2⟩
    subst h1
    exact ⟨rfl, (tube_snd_eq_deck_iff_mul_eq_sq x _ _ hx hb hb' hden).2 h2⟩

lemma interpolatedNorm_eq_norm_of_cutoffNearOne_eq_one (k : Parameters) {w : ℂ} (hc : k.cutoffNearOne w = 1) : k.interpolatedNorm w = ‖localCoordAtOne w‖ := by
  simp [Parameters.interpolatedNorm, hc]

lemma isIndexTwoCorner_iff_of_cutoffNearOne_eq_one {p p' : ComplexTwoSpace} (hc : k.cutoffNearOne p.2 = 1) (hc' : k.cutoffNearOne p'.2 = 1) :
    k.IsIndexTwoCorner p p' ↔ (‖p.2 - 1‖ < k.cutoffRadius ∧ ‖p'.2 - 1‖ < k.cutoffRadius ∧
      ((k.verticalTube p).1 = (k.verticalTube p').1 ∧ negLocalCoordAtOne p.2 * negLocalCoordAtOne p'.2 = (k.verticalTube p).1 ^ 2)) := by
  have hE : ((Real.exp (-k.neckLength) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos _).ne'
  have e : ∀ (N : ℂ) (r : ℝ), N * (((Real.exp (-k.neckLength) * r : ℝ)) : ℂ) =
      (N * (r : ℂ)) * ((Real.exp (-k.neckLength) : ℝ) : ℂ) := by
    intro N r; push_cast; ring
  have h3 : p.1 * (Real.sqrt ‖localCoordAtOne p.2‖ : ℝ) = p'.1 * (Real.sqrt ‖localCoordAtOne p'.2‖ : ℝ) ↔
      (k.verticalTube p).1 = (k.verticalTube p').1 := by
    rw [verticalTube_fst, verticalTube_fst, interpolatedNorm_eq_norm_of_cutoffNearOne_eq_one k hc, interpolatedNorm_eq_norm_of_cutoffNearOne_eq_one k hc', e, e, mul_left_inj' hE]
  have h4 : localCoordAtOne p.2 * localCoordAtOne p'.2 = (p.1 * (Real.exp (-k.neckLength) * Real.sqrt ‖localCoordAtOne p.2‖ : ℝ)) ^ 2 ↔
      negLocalCoordAtOne p.2 * negLocalCoordAtOne p'.2 = (k.verticalTube p).1 ^ 2 := by
    rw [verticalTube_fst, interpolatedNorm_eq_norm_of_cutoffNearOne_eq_one k hc, localCoordAtOne_eq_neg, localCoordAtOne_eq_neg, neg_mul_neg]
  unfold Parameters.IsIndexTwoCorner
  rw [h3, h4]

lemma norm_sub_one_lt_of_verticalTube_eq_deckInvolution (H : CornerHypotheses k) {p p' : ComplexTwoSpace} (hp : p ∈ TubeFace.chartDomain .vertical) (hp' : p' ∈ TubeFace.chartDomain .vertical)
    (h : k.verticalTube p = deckInvolution (k.verticalTube p')) : ‖p.2 - 1‖ < k.cutoffRadius := by
  obtain ⟨-, hx, hG, -⟩ := H.verticalTube_mem_genericLocus p hp
  obtain ⟨-, -, -, hd'⟩ := H.verticalTube_mem_genericLocus p' hp'
  rw [← h, hG] at hd'
  have hs := (H.tubeShear_estimates _ p.2 (norm_verticalTube_fst_lt_sq_cutoffRadius H hp)).1
  have tri := norm_sub_le_norm_sub_add_norm_sub p.2 (k.tubeShear (k.verticalTube p).1 p.2) 1
  rw [norm_sub_rev p.2 (k.tubeShear _ p.2)] at tri
  have := H.cutoffRadius_pos; have := H.cutoffRadius_lt_quarter
  nlinarith

lemma tubeChartsMeetAtCorners_vertical_verticalDeck (H : CornerHypotheses k) : k.TubeChartsMeetAtCorners .vertical .verticalDeck := by
  intro p hp p' hp'
  have hp'' : p' ∈ TubeFace.chartDomain .vertical := hp'
  show k.verticalTube p = deckInvolution (k.verticalTube p') ↔ k.IsIndexTwoCorner p p'
  constructor
  · intro h
    have h' : k.verticalTube p' = deckInvolution (k.verticalTube p) := by
      rw [h, ((H.genericLocusSymmetries.involutive _ (H.verticalTube_mem_genericLocus p' hp'').1).1)]
    have n1 := norm_sub_one_lt_of_verticalTube_eq_deckInvolution H hp hp'' h
    have n2 := norm_sub_one_lt_of_verticalTube_eq_deckInvolution H hp'' hp h'
    have hc := H.cutoffNearOne_eq_one _ n1.le
    have hc' := H.cutoffNearOne_eq_one _ n2.le
    exact (isIndexTwoCorner_iff_of_cutoffNearOne_eq_one hc hc').2 ⟨n1, n2, (verticalTube_eq_deckInvolution_iff H hp hp'' hc hc' (one_add_ne_zero_of_norm_sub_one_lt H n1) (one_add_ne_zero_of_norm_sub_one_lt H n2)).1 h⟩
  · intro h
    have n1 : ‖p.2 - 1‖ < k.cutoffRadius := h.1
    have n2 : ‖p'.2 - 1‖ < k.cutoffRadius := h.2.1
    have hc := H.cutoffNearOne_eq_one _ n1.le
    have hc' := H.cutoffNearOne_eq_one _ n2.le
    exact (verticalTube_eq_deckInvolution_iff H hp hp'' hc hc' (one_add_ne_zero_of_norm_sub_one_lt H n1) (one_add_ne_zero_of_norm_sub_one_lt H n2)).2 ((isIndexTwoCorner_iff_of_cutoffNearOne_eq_one hc hc').1 h).2.2

lemma inversionSymmetry_eq_iff_of_mem_genericLocus (H : CornerHypotheses k) {u v : ComplexTwoSpace} (hu : u ∈ genericLocus) (hv : v ∈ genericLocus) : inversionSymmetry u = inversionSymmetry v ↔ u = v :=
  ⟨fun h => by rw [← (H.genericLocusSymmetries.involutive u hu).2.1, h, (H.genericLocusSymmetries.involutive v hv).2.1], fun h => h ▸ rfl⟩

lemma tubeChartsMeetAtCorners_verticalInv_verticalInvDeck (H : CornerHypotheses k) : k.TubeChartsMeetAtCorners .verticalInv .verticalInvDeck := by
  intro p hp p' hp'
  have hp1 : p ∈ TubeFace.chartDomain .vertical := hp
  have hp2 : p' ∈ TubeFace.chartDomain .vertical := hp'
  show inversionSymmetry (k.verticalTube p) = inversionSymmetry (deckInvolution (k.verticalTube p')) ↔ k.IsIndexTwoCorner p p'
  rw [inversionSymmetry_eq_iff_of_mem_genericLocus H (H.verticalTube_mem_genericLocus p hp1).1 (H.genericLocusSymmetries.mapsTo_genericLocus.1 (H.verticalTube_mem_genericLocus p' hp2).1)]
  exact tubeChartsMeetAtCorners_vertical_verticalDeck H p hp1 p' hp2

lemma verticalTube_fst_ne_inv (H : CornerHypotheses k) {p p' : ComplexTwoSpace} (hp : p ∈ TubeFace.chartDomain .vertical) (hp' : p' ∈ TubeFace.chartDomain .vertical) :
    (k.verticalTube p).1 ≠ ((k.verticalTube p').1)⁻¹ :=
  ne_inv_of_norm_lt_one _ _ (norm_verticalTube_fst_lt_one_and_ne_zero H hp).1 (norm_verticalTube_fst_lt_one_and_ne_zero H hp').1 (norm_verticalTube_fst_lt_one_and_ne_zero H hp').2

lemma tubeChartsMeetAtCorners_vertical_faces (H : CornerHypotheses k) : k.TubeChartsMeetAtCorners .vertical .verticalDeck ∧ k.TubeChartsMeetAtCorners .verticalInv .verticalInvDeck ∧
    k.TubeChartsMeetAtCorners .vertical .verticalInv ∧ k.TubeChartsMeetAtCorners .vertical .verticalInvDeck ∧ k.TubeChartsMeetAtCorners .verticalDeck .verticalInv ∧
    k.TubeChartsMeetAtCorners .verticalDeck .verticalInvDeck := by
  refine ⟨tubeChartsMeetAtCorners_vertical_verticalDeck H, tubeChartsMeetAtCorners_verticalInv_verticalInvDeck H, ?_, ?_, ?_, ?_⟩ <;> intro p hp p' hp' <;>
    refine ⟨fun h => (verticalTube_fst_ne_inv H (p := p) (p' := p') hp hp' (congrArg Prod.fst h)).elim,
      fun h => (h : False).elim⟩

end VerticalTubeCornerCompatibility

open VerticalTubeCornerCompatibility in
theorem verticalTubeCorners_holds [Fact BasicCutoffProperties] [Fact GenericLocusSymmetries] [Fact VerticalShearEstimates] [Fact VerticalTubeLocation] :
    EventuallyVerticalTubeCorners := by
  have hb : BasicCutoffProperties := Fact.out
  have hs : GenericLocusSymmetries := Fact.out
  filter_upwards [hb.eventually_isSmall (1 / 4) (by norm_num), (Fact.out : VerticalShearEstimates),
    (Fact.out : VerticalTubeLocation) (1 / 4) (by norm_num)] with k hk hsh hloc
  exact tubeChartsMeetAtCorners_vertical_faces ⟨hk.1, hk.2.1, hloc, hsh.2, fun w hw => hb.cutoffNearOne_eq_one k w hk.1 hw, hs⟩

instance instFactVerticalTubeCorners
    [Fact BasicCutoffProperties] [Fact GenericLocusSymmetries] [Fact VerticalShearEstimates] [Fact VerticalTubeLocation] : Fact EventuallyVerticalTubeCorners :=
  ⟨verticalTubeCorners_holds⟩

end FourManifoldQuotient
