import MonopoleEquations.QuotientGluingModel.NormalHeightShift
open scoped Manifold ContDiff Topology
open Set Metric FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.FibrePushTubeChart
open MonopoleEquations.BubbleGluing

open Classical in
def tubeChartInverse (g : GluingData) (D : TubeFace) (u : ComplexTwoSpace) : ComplexTwoSpace :=
  if h : ∃ p ∈ g.normalizedTubeDomain D, g.normalizedTubeChart D p = u then h.choose else 0

lemma tubeChartInverse_normalizedTubeChart (g : GluingData) (hS : g.NormalizedTubeChartProperties) (D : TubeFace) (p : ComplexTwoSpace) (hp : p ∈ g.normalizedTubeDomain D) :
    tubeChartInverse g D (g.normalizedTubeChart D p) = p := by
  have h : ∃ q ∈ g.normalizedTubeDomain D, g.normalizedTubeChart D q = g.normalizedTubeChart D p := ⟨p, hp, rfl⟩
  unfold tubeChartInverse
  rw [dif_pos h, choose_eq_of_normalizedTubeChart_eq g hS D p hp h]

lemma isOpen_tube (g : GluingData) (hS : g.NormalizedTubeChartProperties) (D : TubeFace) : IsOpen (tube g.params D) := by
  rw [← hS.image_normalizedTubeChart D]
  exact hS.isOpen_image_normalizedTubeChart D _ (hS.isOpen_normalizedTubeDomain D) subset_rfl

lemma continuousOn_tubeChartInverse (g : GluingData) (hS : g.NormalizedTubeChartProperties) (D : TubeFace) : ContinuousOn (tubeChartInverse g D) (tube g.params D) := by
  rw [continuousOn_open_iff (isOpen_tube g hS D)]
  intro W hW
  have : tube g.params D ∩ tubeChartInverse g D ⁻¹' W = g.normalizedTubeChart D '' (W ∩ g.normalizedTubeDomain D) := by
    ext u
    constructor
    · rintro ⟨hu, hw⟩
      rw [← hS.image_normalizedTubeChart D] at hu
      obtain ⟨p, hp, rfl⟩ := hu
      rw [mem_preimage, tubeChartInverse_normalizedTubeChart g hS D p hp] at hw
      exact ⟨p, ⟨hw, hp⟩, rfl⟩
    · rintro ⟨p, ⟨hw, hp⟩, rfl⟩
      refine ⟨?_, ?_⟩
      · rw [← hS.image_normalizedTubeChart D]; exact mem_image_of_mem _ hp
      · rw [mem_preimage, tubeChartInverse_normalizedTubeChart g hS D p hp]; exact hw
  rw [this]
  exact hS.isOpen_image_normalizedTubeChart D _ (hW.inter (hS.isOpen_normalizedTubeDomain D)) inter_subset_right

lemma fibrePush_eq_self_of_not_mem_thinTubeImage (g : GluingData) (_hP : g.CutoffProfileProperties) (hN : g.FromNormalizedProperties) (hS : g.NormalizedTubeChartProperties) (hH : TruncatedHeightProperties) (hg : g.IsAdmissible)
    (D : TubeFace) (a s : ℝ) (ha : a ≤ 1) (u : ComplexTwoSpace)
    (hu : u ∉ tubeChart g.params D '' {q | q ∈ tubeDomain g.params D ∧ relativeNormalSize g.params D q ≤ Real.exp (-g.depth / 100)}) :
    g.fibrePush D a s u = u := by
  by_cases h : ∃ q ∈ g.normalizedTubeDomain D, g.normalizedTubeChart D q = u
  · obtain ⟨p, hp, rfl⟩ := h
    rw [fibrePush_normalizedTubeChart g hS D a s p hp]
    have hp1 := hN.fst_ne_zero_of_mem_normalizedTubeDomain D p hp
    have hgt : 2 < g.truncatedHeight D p := by
      by_contra hle'
      have hle := not_lt.1 hle'
      exact hu ⟨g.fromNormalized D p, ⟨hp.2.2, ((hH g hg D).1 p hp1 hp.1 hp.2.1 hle).2⟩, rfl⟩
    rw [max_eq_left (by linarith : a - g.truncatedHeight D p ≤ 0), mul_zero, normalHeightShift_zero]
  · exact fibrePush_eq_self_of_not_mem_normalTubeImage g D a s u h

lemma exp_neg_depth_div_lt_tubeRadius (g : GluingData) (hP : g.CutoffProfileProperties) : Real.exp (-g.depth / 100) < tubeRadius g.params :=
  lt_of_le_of_lt (Real.exp_le_exp.2 (by linarith [hP.depth_ge])) hP.tubeRadius_bounds.2.2.2

lemma continuousOn_fibrePush (g : GluingData) (hP : g.CutoffProfileProperties) (hN : g.FromNormalizedProperties) (hS : g.NormalizedTubeChartProperties) (hH : TruncatedHeightProperties) (hg : g.IsAdmissible) (D : TubeFace) :
    ContinuousOn (fun z : ℝ × ℝ × ComplexTwoSpace => g.fibrePush D z.1 z.2.1 z.2.2) (Iic 1 ×ˢ Icc 0 1 ×ˢ genericLocus) := by
  intro z hz
  have ha : z.1 ≤ 1 := hz.1
  have hs : z.2.1 ∈ Icc (0 : ℝ) 1 := hz.2.1
  have hzM : z.2.2 ∈ genericLocus := hz.2.2
  have h0 : ContinuousAt (fun z : ℝ × ℝ × ComplexTwoSpace => z.2.2) z := (continuous_snd.comp continuous_snd).continuousAt
  by_cases hu : z.2.2 ∈ tube g.params D
  · have hT := isOpen_tube g hS D
    have hiv : tubeChartInverse g D z.2.2 ∈ g.normalizedTubeDomain D := by
      have hu' := hu
      rw [← hS.image_normalizedTubeChart D] at hu'
      obtain ⟨p, hp, he⟩ := hu'
      rw [← he, tubeChartInverse_normalizedTubeChart g hS D p hp]; exact hp
    have h1 : ContinuousAt (fun z : ℝ × ℝ × ComplexTwoSpace => tubeChartInverse g D z.2.2) z :=
      ContinuousAt.comp (g := tubeChartInverse g D) (f := fun z : ℝ × ℝ × ComplexTwoSpace => z.2.2)
        ((continuousOn_tubeChartInverse g hS D).continuousAt (hT.mem_nhds hu)) h0
    have hsub : g.normalizedTubeDomain D ⊆ {p : ComplexTwoSpace | p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.2 ≠ 1} :=
      fun p hp => ⟨hN.fst_ne_zero_of_mem_normalizedTubeDomain D p hp, hp.1, hp.2.1⟩
    have hht : ContinuousAt (g.truncatedHeight D) (tubeChartInverse g D z.2.2) :=
      ((hH g hg D).2.1.mono hsub).continuousAt ((hS.isOpen_normalizedTubeDomain D).mem_nhds hiv)
    have h2 : ContinuousAt (fun z : ℝ × ℝ × ComplexTwoSpace => g.truncatedHeight D (tubeChartInverse g D z.2.2)) z :=
      ContinuousAt.comp (f := fun z : ℝ × ℝ × ComplexTwoSpace => tubeChartInverse g D z.2.2) hht h1
    have h3 : ContinuousAt (fun z : ℝ × ℝ × ComplexTwoSpace =>
        normalHeightShift g (z.2.1 * max 0 (z.1 - g.truncatedHeight D (tubeChartInverse g D z.2.2))) (tubeChartInverse g D z.2.2)) z := by
      unfold normalHeightShift
      have h4 : ContinuousAt (fun z : ℝ × ℝ × ComplexTwoSpace =>
          g.heightUnit * (z.2.1 * max 0 (z.1 - g.truncatedHeight D (tubeChartInverse g D z.2.2)))) z :=
        continuousAt_const.mul ((continuous_fst.comp continuous_snd).continuousAt.mul
          (continuousAt_const.max (continuous_fst.continuousAt.sub h2)))
      have h5 : ContinuousAt (fun z : ℝ × ℝ × ComplexTwoSpace =>
          ((Real.exp (g.heightUnit * (z.2.1 * max 0 (z.1 - g.truncatedHeight D (tubeChartInverse g D z.2.2)))) : ℝ) : ℂ)) z :=
        Complex.continuous_ofReal.continuousAt.comp (Real.continuous_exp.continuousAt.comp h4)
      exact ((continuous_fst.continuousAt.comp h1).mul h5).prodMk (continuous_snd.continuousAt.comp h1)
    have hmem := normalHeightShift_mem_normalizedTubeDomain g hP hN hH hg D z.1 z.2.1 ha hs _ hiv
    have h6 : ContinuousAt (fun z : ℝ × ℝ × ComplexTwoSpace =>
        g.normalizedTubeChart D (normalHeightShift g (z.2.1 * max 0 (z.1 - g.truncatedHeight D (tubeChartInverse g D z.2.2))) (tubeChartInverse g D z.2.2))) z :=
      ContinuousAt.comp (f := fun z : ℝ × ℝ × ComplexTwoSpace =>
        normalHeightShift g (z.2.1 * max 0 (z.1 - g.truncatedHeight D (tubeChartInverse g D z.2.2))) (tubeChartInverse g D z.2.2))
        ((hS.isSmoothLocalDiffeomorphAt_normalizedTubeChart D _ hmem).contMDiffAt.continuousAt) h3
    refine (h6.congr ?_).continuousWithinAt
    have hev : ∀ᶠ z' : ℝ × ℝ × ComplexTwoSpace in 𝓝 z, z'.2.2 ∈ tube g.params D :=
      h0.tendsto.eventually (hT.mem_nhds hu)
    filter_upwards [hev] with z' hz'
    rw [← hS.image_normalizedTubeChart D] at hz'
    obtain ⟨p, hp, he⟩ := hz'
    rw [← he, tubeChartInverse_normalizedTubeChart g hS D p hp, fibrePush_normalizedTubeChart g hS D _ _ p hp]
  · set C := tubeChart g.params D '' {q | q ∈ tubeDomain g.params D ∧ relativeNormalSize g.params D q ≤ Real.exp (-g.depth / 100)} with hCdef
    have hCT : C ⊆ tube g.params D := image_mono (fun q hq => hq.1)
    have hzC : z.2.2 ∉ C := fun h => hu (hCT h)
    have hcl := hg.1.smallTubesAreClosed D _ (exp_neg_depth_div_lt_tubeRadius g hP)
    have hC : ∀ᶠ v in 𝓝 z.2.2, v ∉ C := hcl z.2.2 hzM hzC
    have hev : ∀ᶠ z' in 𝓝[Iic 1 ×ˢ Icc 0 1 ×ˢ genericLocus] z, g.fibrePush D z'.1 z'.2.1 z'.2.2 = z'.2.2 := by
      have h7 : ∀ᶠ z' : ℝ × ℝ × ComplexTwoSpace in 𝓝 z, z'.2.2 ∉ C := h0.tendsto.eventually hC
      filter_upwards [nhdsWithin_le_nhds h7, self_mem_nhdsWithin] with z' h1 h2
      exact fibrePush_eq_self_of_not_mem_thinTubeImage g hP hN hS hH hg D _ _ h2.1 _ h1
    exact h0.continuousWithinAt.congr_of_eventuallyEq hev
      (fibrePush_eq_self_of_not_mem_thinTubeImage g hP hN hS hH hg D _ _ ha _ hzC)
end MonopoleEquations.FibrePushTubeChart

namespace MonopoleEquations.BubbleGluing
open MonopoleEquations.FibrePushTubeChart

theorem admissiblePushProperties_of_facts [Fact TruncatedHeightProperties] [Fact ParameterBoundsHold] [Fact NormalizationPropertiesHold] [Fact TubeStripPropertiesHold] : AdmissiblePushProperties := by
  intro g hg
  have hH : TruncatedHeightProperties := Fact.out
  have hP := (Fact.out : ParameterBoundsHold) g hg
  have hN := (Fact.out : NormalizationPropertiesHold) g hg
  have hS := (Fact.out : TubeStripPropertiesHold) g hg
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro D p h1 h2 h3 hle
    exact ((hH g hg D).1 p h1 h2 h3 hle).1
  · intro D
    exact continuousOn_fibrePush g hP hN hS hH hg D
  · intro D a s u ha hs hu
    by_cases h : ∃ q ∈ g.normalizedTubeDomain D, g.normalizedTubeChart D q = u
    · obtain ⟨p, hp, rfl⟩ := h
      rw [fibrePush_normalizedTubeChart g hS D a s p hp]
      exact hS.mapsTo_normalizedTubeChart D (normalHeightShift_mem_normalizedTubeDomain g hP hN hH hg D a s ha hs p hp)
    · rw [fibrePush_eq_self_of_not_mem_normalTubeImage g D a s u h]; exact hu
  · intro D a s u ha hfix
    by_cases h : ∃ q ∈ g.normalizedTubeDomain D, g.normalizedTubeChart D q = u
    · obtain ⟨p, hp, rfl⟩ := h
      rw [fibrePush_normalizedTubeChart g hS D a s p hp]
      have hd : s * max 0 (a - g.truncatedHeight D p) = 0 := by
        rcases hfix with rfl | hfix
        · ring
        · rw [cappedTubeHeight_normalizedTubeChart g hS D p hp] at hfix
          rw [max_eq_left (by linarith [min_le_left (g.truncatedHeight D p) 2])]; ring
      rw [hd, normalHeightShift_zero]
    · exact fibrePush_eq_self_of_not_mem_normalTubeImage g D a s u h
  · intro D a s u ha hs _hu
    by_cases h : ∃ q ∈ g.normalizedTubeDomain D, g.normalizedTubeChart D q = u
    · obtain ⟨p, hp, rfl⟩ := h
      have hmem := normalHeightShift_mem_normalizedTubeDomain g hP hN hH hg D a s ha hs p hp
      rw [fibrePush_normalizedTubeChart g hS D a s p hp, cappedTubeHeight_normalizedTubeChart g hS D _ hmem, cappedTubeHeight_normalizedTubeChart g hS D p hp,
        truncatedHeight_normalHeightShift g hP D _ p (hN.fst_ne_zero_of_mem_normalizedTubeDomain D p hp)]
      exact min_add_mul_max_zero_sub_two_eq a s _ ha hs
    · rw [fibrePush_eq_self_of_not_mem_normalTubeImage g D a s u h, cappedTubeHeight_eq_two_of_not_mem_image g D u h, max_eq_left (by linarith)]; ring

instance instFactAdmissiblePushProperties [Fact TruncatedHeightProperties] [Fact ParameterBoundsHold] [Fact NormalizationPropertiesHold]
    [Fact TubeStripPropertiesHold] : Fact AdmissiblePushProperties := ⟨admissiblePushProperties_of_facts⟩

end MonopoleEquations.BubbleGluing
