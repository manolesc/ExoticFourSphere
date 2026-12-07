import MonopoleEquations.QuotientGluingModel.SmallTubeUnionOpen

open scoped Manifold ContDiff Topology
open Set Metric Filter FourManifoldQuotient MonopoleEquations.BubbleGluing

noncomputable section
namespace MonopoleEquations.TubeCompactness

lemma exists_mem_verticalTubeDomain_of_norm_fst_lt {k : Parameters} (hc0 : 0 < k.cutoffRadius) (hc4 : k.cutoffRadius < 1 / 4) (B : BasicCutoffProperties) (VT : VerticalTubeEqRescaledChart) {m η : ℝ}
    (hm : 0 < m)
    (hV : ∀ u ∈ genericLocus, ‖u.1‖ < η → ∃ p ∈ TubeFace.chartDomain .vertical, ‖p.1‖ < Real.exp (Real.log m + k.neckLength) ∧
      (k.verticalTube p = u ∨ deckInvolution (k.verticalTube p) = u)) :
    ∀ u ∈ genericLocus, ‖u.1‖ < η → ∃ p ∈ verticalTubeDomain k, relativeNormalSize k .vertical p < m ∧ (verticalTubeChart k p = u ∨ deckInvolution (verticalTubeChart k p) = u) := by
  intro u hu hx
  obtain ⟨p, hp, hlt, he⟩ := hV u hu hx
  have hf : p.2 ≠ 1 := hp.2.2.2
  have hL : 0 < Real.sqrt (k.interpolatedNorm p.2) := Real.sqrt_pos.2 (B.interpolatedNorm_pos k p.2 hc0 hc4 hf)
  have hr : 0 < Real.exp (-k.neckLength) * Real.sqrt (k.interpolatedNorm p.2) := mul_pos (Real.exp_pos _) hL
  have hq : p.1 * ((Real.exp (-k.neckLength) * Real.sqrt (k.interpolatedNorm p.2) : ℝ) : ℂ) /
      ((Real.exp (-k.neckLength) * Real.sqrt (k.interpolatedNorm p.2) : ℝ) : ℂ) = p.1 :=
    mul_div_cancel_right₀ _ (by exact_mod_cast hr.ne')
  obtain ⟨h1, h2⟩ := VT k hc0 hc4 (p.1 * ((Real.exp (-k.neckLength) * Real.sqrt (k.interpolatedNorm p.2) : ℝ) : ℂ), p.2) hf
  dsimp only at h1 h2
  rw [hq, Prod.mk.eta] at h1 h2
  refine ⟨_, h2.2 hp, ?_, ?_⟩
  · show ‖p.1 * ((Real.exp (-k.neckLength) * Real.sqrt (k.interpolatedNorm p.2) : ℝ) : ℂ)‖ / Real.sqrt (k.interpolatedNorm p.2) < m
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le, div_lt_iff₀ hL]
    have h3 := mul_lt_mul_of_pos_right hlt (Real.exp_pos (-k.neckLength))
    rw [Real.exp_add, Real.exp_log hm, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
      mul_one] at h3
    nlinarith
  · rw [h1]; exact he

lemma deckInvolution_deckInvolution_of_mem (S : IsOrderFourSymmetry) {u : ComplexTwoSpace} (hu : u ∈ genericLocus) : deckInvolution (deckInvolution u) = u := (S.sq_eq_deckInvolution u hu).2.2
lemma negInversionSymmetry_twice_eq_deckInvolution (S : IsOrderFourSymmetry) {u : ComplexTwoSpace} (hu : u ∈ genericLocus) : negInversionSymmetry (negInversionSymmetry u) = deckInvolution u := (S.sq_eq_deckInvolution u hu).1
lemma negInversionSymmetry_deckInvolution_comm (S : IsOrderFourSymmetry) {u : ComplexTwoSpace} (hu : u ∈ genericLocus) : negInversionSymmetry (deckInvolution u) = deckInvolution (negInversionSymmetry u) := (S.sq_eq_deckInvolution u hu).2.1

lemma mem_compactRegion_of_forall_le_relativeNormalSize {k : Parameters} {m η η' : ℝ} (S : IsOrderFourSymmetry) (A : GenericLocusSymmetries) (hη : 0 < η) (hη' : 0 < η')
    (hTV : MapsTo (verticalTubeChart k) (verticalTubeDomain k) genericLocus) (hTH : MapsTo (horizontalTubeChart k) (horizontalTubeDomain k) genericLocus)
    (hV : ∀ u ∈ genericLocus, ‖u.1‖ < η → ∃ p ∈ verticalTubeDomain k, relativeNormalSize k .vertical p < m ∧
      (verticalTubeChart k p = u ∨ deckInvolution (verticalTubeChart k p) = u))
    (hH : ∀ u ∈ genericLocus, η ≤ ‖u.1‖ → ‖u.1‖ ≤ η⁻¹ → ‖u.2 - 1‖ < η' →
      ∃ p ∈ horizontalTubeDomain k, relativeNormalSize k .horizontal p < m ∧ horizontalTubeChart k p = u)
    {u : ComplexTwoSpace} (hu : u ∈ genericLocus) (hS : ∀ D : TubeFace, ∀ p ∈ tubeDomain k D, tubeChart k D p = u → m ≤ relativeNormalSize k D p) :
    u ∈ compactRegion η η' := by
  have bad : ∀ D : TubeFace, ∀ p ∈ tubeDomain k D, tubeChart k D p = u → relativeNormalSize k D p < m → False :=
    fun D p hp he hlt => not_le.2 hlt (hS D p hp he)
  have hdu : deckInvolution u ∈ genericLocus := A.mapsTo_genericLocus.1 hu
  have hsu : negInversionSymmetry u ∈ genericLocus := S.mapsTo hu
  have hsdu : negInversionSymmetry (deckInvolution u) ∈ genericLocus := S.mapsTo hdu
  have h1 : η ≤ ‖u.1‖ := by
    by_contra h
    obtain ⟨p, hp, hlt, he | he⟩ := hV u hu (not_le.1 h)
    · exact bad .vertical p hp he hlt
    · exact bad .verticalDeck p hp he hlt
  have hx0 : 0 < ‖u.1‖ := lt_of_lt_of_le hη h1
  have hsx : ‖(negInversionSymmetry u).1‖ = ‖u.1‖⁻¹ := by rw [(S.fst_apply u).1, norm_neg, norm_inv]
  have hsdx : ‖(negInversionSymmetry (deckInvolution u)).1‖ = ‖u.1‖⁻¹ := by
    rw [(S.fst_apply (deckInvolution u)).1, norm_neg, norm_inv, (S.fst_apply u).2]
  have h2 : ‖u.1‖ ≤ η⁻¹ := by
    by_contra h
    have hi : ‖(negInversionSymmetry u).1‖ < η := by
      rw [hsx]; exact inv_lt_of_inv_lt₀ hη (not_le.1 h)
    obtain ⟨p, hp, hlt, he | he⟩ := hV (negInversionSymmetry u) hsu hi
    · refine bad .verticalInv p hp ?_ hlt
      show negInversionSymmetry (deckInvolution (verticalTubeChart k p)) = u
      rw [negInversionSymmetry_deckInvolution_comm S (hTV hp), he, negInversionSymmetry_twice_eq_deckInvolution S hu, deckInvolution_deckInvolution_of_mem S hu]
    · refine bad .verticalInvDeck p hp ?_ hlt
      show negInversionSymmetry (verticalTubeChart k p) = u
      rw [← deckInvolution_deckInvolution_of_mem S (S.mapsTo (hTV hp)), ← negInversionSymmetry_deckInvolution_comm S (hTV hp), he, negInversionSymmetry_twice_eq_deckInvolution S hu, deckInvolution_deckInvolution_of_mem S hu]
  have hlo : η ≤ ‖u.1‖⁻¹ := (le_inv_comm₀ hx0 hη).1 h2
  have hhi : ‖u.1‖⁻¹ ≤ η⁻¹ := inv_anti₀ hη h1
  have h3 : η' ≤ ‖u.2 - 1‖ := by
    by_contra h
    obtain ⟨p, hp, hlt, he⟩ := hH u hu h1 h2 (not_le.1 h)
    exact bad .horizontal p hp he hlt
  have h4 : η' ≤ ‖(deckInvolution u).2 - 1‖ := by
    by_contra h
    obtain ⟨p, hp, hlt, he⟩ := hH (deckInvolution u) hdu ((S.fst_apply u).2 ▸ h1) ((S.fst_apply u).2 ▸ h2) (not_le.1 h)
    refine bad .horizontalDeck p hp ?_ hlt
    show deckInvolution (horizontalTubeChart k p) = u
    rw [he, deckInvolution_deckInvolution_of_mem S hu]
  have h5 : η' ≤ ‖(negInversionSymmetry u).2 - 1‖ := by
    by_contra h
    obtain ⟨p, hp, hlt, he⟩ := hH (negInversionSymmetry u) hsu (hsx ▸ hlo) (hsx ▸ hhi) (not_le.1 h)
    refine bad .horizontalNeg p hp ?_ hlt
    show negInversionSymmetry (deckInvolution (horizontalTubeChart k p)) = u
    rw [negInversionSymmetry_deckInvolution_comm S (hTH hp), he, negInversionSymmetry_twice_eq_deckInvolution S hu, deckInvolution_deckInvolution_of_mem S hu]
  have h6 : η' ≤ ‖(negInversionSymmetry (deckInvolution u)).2 - 1‖ := by
    by_contra h
    obtain ⟨p, hp, hlt, he⟩ := hH (negInversionSymmetry (deckInvolution u)) hsdu (hsdx ▸ hlo) (hsdx ▸ hhi) (not_le.1 h)
    refine bad .horizontalNegDeck p hp ?_ hlt
    show negInversionSymmetry (horizontalTubeChart k p) = u
    rw [he, negInversionSymmetry_twice_eq_deckInvolution S hdu, deckInvolution_deckInvolution_of_mem S hu]
  have hc' : (1 + u.1) * u.2 - 1 ≠ 0 := sub_ne_zero.2 hu.2.2.2
  have hb' : u.1 * u.2 - 1 ≠ 0 := sub_ne_zero.2 hu.2.2.1
  have pc : 0 < ‖(1 + u.1) * u.2 - 1‖ := norm_pos_iff.2 hc'
  have pb : 0 < ‖u.1 * u.2 - 1‖ := norm_pos_iff.2 hb'
  have pa : 0 < ‖1 - u.2‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hu.2.1))
  rw [show (deckInvolution u).2 = u.2 / ((1 + u.1) * u.2 - 1) from rfl, div_sub_one_eq_neg_mul_sub_one_div _ _ hc',
    norm_div, norm_neg, le_div_iff₀ pc] at h4
  rw [negInversionSymmetry_snd_sub_one u hu.1 hu.2.2.1 hu.2.1, norm_div, le_div_iff₀ pa, norm_sub_rev 1] at h5
  rw [negInversionSymmetry_snd_sub_one (deckInvolution u) hdu.1 hdu.2.2.1 hdu.2.1,
    show (deckInvolution u).1 = u.1 from rfl, show (deckInvolution u).2 = u.2 / ((1 + u.1) * u.2 - 1) from rfl,
    sub_one_div_one_sub_eq_one_div_mul_sub_one _ _ hc', norm_div, norm_one, le_div_iff₀ pb] at h6
  exact ⟨h1, h2, h3, h4, h5, h6⟩

lemma isCompact_setOf_forall_le_relativeNormalSize {k : Parameters} {m η η' : ℝ} (S : IsOrderFourSymmetry) (A : GenericLocusSymmetries) (B : BasicCutoffProperties) (hc0 : 0 < k.cutoffRadius)
    (hc4 : k.cutoffRadius < 1 / 4) (hη : 0 < η) (hη' : 0 < η')
    (hTV : IsOpen (verticalTubeDomain k) ∧ MapsTo (verticalTubeChart k) (verticalTubeDomain k) genericLocus ∧
      InjOn (verticalTubeChart k) (verticalTubeDomain k) ∧ ∀ p ∈ verticalTubeDomain k, IsSmoothLocalDiffeomorphAt (verticalTubeChart k) p)
    (hTH : IsOpen (horizontalTubeDomain k) ∧ MapsTo (horizontalTubeChart k) (horizontalTubeDomain k) genericLocus ∧
      InjOn (horizontalTubeChart k) (horizontalTubeDomain k) ∧ ∀ p ∈ horizontalTubeDomain k, IsSmoothLocalDiffeomorphAt (horizontalTubeChart k) p)
    (hV : ∀ u ∈ genericLocus, ‖u.1‖ < η → ∃ p ∈ verticalTubeDomain k, relativeNormalSize k .vertical p < m ∧
      (verticalTubeChart k p = u ∨ deckInvolution (verticalTubeChart k p) = u))
    (hH : ∀ u ∈ genericLocus, η ≤ ‖u.1‖ → ‖u.1‖ ≤ η⁻¹ → ‖u.2 - 1‖ < η' →
      ∃ p ∈ horizontalTubeDomain k, relativeNormalSize k .horizontal p < m ∧ horizontalTubeChart k p = u) :
    IsCompact {u ∈ genericLocus | ∀ D : TubeFace, ∀ p ∈ tubeDomain k D, tubeChart k D p = u → m ≤ relativeNormalSize k D p} := by
  have e : {u ∈ genericLocus | ∀ D : TubeFace, ∀ p ∈ tubeDomain k D, tubeChart k D p = u → m ≤ relativeNormalSize k D p} =
      compactRegion η η' \ smallTubeUnion k m := by
    ext u; constructor
    · rintro ⟨hu, hS⟩
      refine ⟨mem_compactRegion_of_forall_le_relativeNormalSize S A hη hη' hTV.2.1 hTH.2.1 hV hH hu hS, ?_⟩
      intro ho
      obtain ⟨D, hD⟩ := mem_iUnion.1 ho
      obtain ⟨p, ⟨hp, hlt⟩, he⟩ := hD
      exact not_le.2 hlt (hS D p hp he)
    · rintro ⟨hK, ho⟩
      refine ⟨compactRegion_subset_genericLocus hη hη' hK, fun D p hp he => ?_⟩
      by_contra hlt
      exact ho (mem_iUnion.2 ⟨D, p, ⟨hp, not_le.1 hlt⟩, he⟩)
  rw [e]
  exact (isCompact_compactRegion hη hη').diff (isOpen_smallTubeUnion S A B hc0 hc4 hTV hTH)

end MonopoleEquations.TubeCompactness

namespace MonopoleEquations.BubbleGluing

theorem eventuallyComplementCompact [Fact IsOrderFourSymmetry] [Fact VerticalTubeEqRescaledChart] [Fact VerticalTubeIsChart] [Fact HorizontalTubeIsChart] [Fact EndNearOneInHorizontalTube]
    [Fact BasicCutoffProperties] [Fact GenericLocusSymmetries] [Fact VerticalTubesCoverZeroEnd] : EventuallyComplementCompact := by
  have S : IsOrderFourSymmetry := Fact.out
  have A : GenericLocusSymmetries := Fact.out
  have B : BasicCutoffProperties := Fact.out
  have VT : VerticalTubeEqRescaledChart := Fact.out
  filter_upwards [(Fact.out : VerticalTubeIsChart), (Fact.out : HorizontalTubeIsChart), (Fact.out : EndNearOneInHorizontalTube), (Fact.out : VerticalTubesCoverZeroEnd),
    B.eventually_isSmall (1 / 4) (by norm_num)] with k hTV hTH hEH hEV hsmall
  intro m hm hmd
  obtain ⟨hc0, hc4, -, -⟩ := hsmall
  have ht : Real.log m + k.neckLength < tubeRadialLength := by
    have h := Real.log_lt_log hm hmd
    rw [tubeRadius, Real.log_exp] at h
    linarith
  obtain ⟨η, hη, hV⟩ := hEV _ ht
  obtain ⟨η', hη', hH⟩ := hEH m hm hmd η hη
  exact MonopoleEquations.TubeCompactness.isCompact_setOf_forall_le_relativeNormalSize S A B hc0 hc4 hη hη' hTV hTH
    (MonopoleEquations.TubeCompactness.exists_mem_verticalTubeDomain_of_norm_fst_lt hc0 hc4 B VT hm hV) hH

instance instFactEventuallyComplementCompact
    [Fact IsOrderFourSymmetry] [Fact VerticalTubeEqRescaledChart] [Fact VerticalTubeIsChart] [Fact HorizontalTubeIsChart] [Fact EndNearOneInHorizontalTube] [Fact BasicCutoffProperties]
    [Fact GenericLocusSymmetries] [Fact VerticalTubesCoverZeroEnd] : Fact EventuallyComplementCompact := ⟨eventuallyComplementCompact⟩

end MonopoleEquations.BubbleGluing
