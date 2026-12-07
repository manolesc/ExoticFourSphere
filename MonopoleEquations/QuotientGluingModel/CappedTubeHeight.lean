import MonopoleEquations.QuotientGluingModel.TruncatedHeightContinuity
open scoped Manifold ContDiff Topology ComplexConjugate Real
open Set Metric Complex FourManifoldQuotient Filter
noncomputable section
namespace MonopoleEquations.TruncatedHeightFunction
open MonopoleEquations.BubbleGluing

lemma cappedTubeHeight_normalizedTubeChart (g : GluingData) (hS : g.NormalizedTubeChartProperties) (D : TubeFace) (p : ComplexTwoSpace) (hp : p ∈ g.normalizedTubeDomain D) :
    g.cappedTubeHeight D (g.normalizedTubeChart D p) = min (g.truncatedHeight D p) 2 := by
  have h : ∃ p' ∈ g.normalizedTubeDomain D, g.normalizedTubeChart D p' = g.normalizedTubeChart D p := ⟨p, hp, rfl⟩
  unfold GluingData.cappedTubeHeight
  rw [dif_pos h]
  have hc := h.choose_spec
  rw [hS.injOn_normalizedTubeChart D hc.1 hp hc.2]

lemma cappedTubeHeight_eq_two_of_not_mem_tube (g : GluingData) (hS : g.NormalizedTubeChartProperties) (D : TubeFace) (u : ComplexTwoSpace) (hu : u ∉ tube g.params D) :
    g.cappedTubeHeight D u = 2 := by
  unfold GluingData.cappedTubeHeight
  rw [dif_neg]
  rintro ⟨p, hp, rfl⟩
  exact hu (hS.image_normalizedTubeChart D ▸ mem_image_of_mem _ hp)

lemma normalizedTubeDomain_subset (g : GluingData) (hN : g.FromNormalizedProperties) (D : TubeFace) :
    g.normalizedTubeDomain D ⊆ {p | p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.2 ≠ 1} := fun p hp => ⟨hN.fst_ne_zero_of_mem_normalizedTubeDomain D p hp, hp.1, hp.2.1⟩

lemma continuousAt_cappedTubeHeight (g : GluingData) (hadm : g.IsAdmissible) (hP : g.CutoffProfileProperties) (hN : g.FromNormalizedProperties) (hS : g.NormalizedTubeChartProperties) (D : TubeFace)
    (u : ComplexTwoSpace) (hu : u ∈ genericLocus) : ContinuousAt (g.cappedTubeHeight D) u := by
  by_cases hA : ∃ p ∈ g.normalizedTubeDomain D, g.normalizedTubeChart D p = u
  · obtain ⟨p, hp, rfl⟩ := hA
    have hf : IsSmoothLocalDiffeomorphAt (g.normalizedTubeChart D) p := hS.isSmoothLocalDiffeomorphAt_normalizedTubeChart D p hp
    have hgc : ContinuousAt hf.localInverse (g.normalizedTubeChart D p) := hf.localInverse_contMDiffAt.continuousAt
    have hgu : hf.localInverse (g.normalizedTubeChart D p) = p := hf.localInverse_left_inv hf.localInverse_mem_target
    have hsrc : g.normalizedTubeChart D p ∈ hf.localInverse.source := hf.localInverse_mem_source
    have hev : ∀ᶠ y in 𝓝 (g.normalizedTubeChart D p), y ∈ hf.localInverse.source ∧ hf.localInverse y ∈ g.normalizedTubeDomain D := by
      filter_upwards [hf.localInverse.open_source.mem_nhds hsrc,
        hgc.eventually_mem ((hS.isOpen_normalizedTubeDomain D).mem_nhds (by rw [hgu]; exact hp))] with y hy1 hy2
      exact ⟨hy1, hy2⟩
    have hht : ContinuousAt (g.truncatedHeight D) p :=
      ((continuousOn_truncatedHeight g hP D).mono (normalizedTubeDomain_subset g hN D)).continuousAt ((hS.isOpen_normalizedTubeDomain D).mem_nhds hp)
    have hc : ContinuousAt (fun y => min (g.truncatedHeight D (hf.localInverse y)) 2) (g.normalizedTubeChart D p) :=
      (ContinuousAt.comp (g := g.truncatedHeight D) (by rw [hgu]; exact hht) hgc).min continuousAt_const
    refine hc.congr ?_
    filter_upwards [hev] with y hy
    have hr : g.normalizedTubeChart D (hf.localInverse y) = y := hf.localInverse_right_inv hy.1
    rw [← cappedTubeHeight_normalizedTubeChart g hS D _ hy.2, hr]
  · have hL := depth_pos g hP
    have hm : Real.exp (-g.depth / 100) < tubeRadius g.params := by
      have : Real.exp (-g.depth / 100) < Real.exp (-g.depth / 1000) := Real.exp_lt_exp.2 (by linarith)
      linarith [hP.tubeRadius_bounds.2.2.2]
    have hC := hadm.1.smallTubesAreClosed D _ hm
    have huT : u ∉ tube g.params D := by
      rw [← hS.image_normalizedTubeChart D]; rintro ⟨p, hp, rfl⟩; exact hA ⟨p, hp, rfl⟩
    have hu' : u ∉ tubeChart g.params D '' {p | p ∈ tubeDomain g.params D ∧ relativeNormalSize g.params D p ≤ Real.exp (-g.depth / 100)} := by
      rintro ⟨q, hq, rfl⟩; exact huT ⟨q, hq.1, rfl⟩
    refine (continuousAt_const (y := (2 : ℝ))).congr ?_
    filter_upwards [hC u hu hu'] with v hv
    unfold GluingData.cappedTubeHeight
    split_ifs with h
    · have hc := h.choose_spec
      set p' := h.choose
      by_contra hne
      have hlt : g.truncatedHeight D p' ≤ 2 := by
        by_contra hgt; push Not at hgt; exact hne (min_eq_right hgt.le).symm
      have hp' := hc.1
      obtain ⟨-, hrel⟩ := mem_normalizedTubeDomain_and_size_le_of_height_le g hP hN hS D p' (hN.fst_ne_zero_of_mem_normalizedTubeDomain D p' hp') hp'.1 hp'.2.1 hlt
      exact hv ⟨g.fromNormalized D p', ⟨hp'.2.2, hrel⟩, hc.2⟩
    · rfl

end MonopoleEquations.TruncatedHeightFunction

namespace MonopoleEquations.BubbleGluing
open MonopoleEquations.TruncatedHeightFunction

theorem truncatedHeightProperties_holds [Fact ParameterBoundsHold] [Fact NormalizationPropertiesHold] [Fact TubeStripPropertiesHold] : TruncatedHeightProperties := by
  intro g hadm D
  have hP : g.CutoffProfileProperties := (Fact.out : ParameterBoundsHold) g hadm
  have hN : g.FromNormalizedProperties := (Fact.out : NormalizationPropertiesHold) g hadm
  have hS : g.NormalizedTubeChartProperties := (Fact.out : TubeStripPropertiesHold) g hadm
  refine ⟨fun p h1 h2 h3 hht => mem_normalizedTubeDomain_and_size_le_of_height_le g hP hN hS D p h1 h2 h3 hht, continuousOn_truncatedHeight g hP D,
    fun p hp => cappedTubeHeight_normalizedTubeChart g hS D p hp, fun u hu => cappedTubeHeight_eq_two_of_not_mem_tube g hS D u hu, ?_⟩
  exact fun u hu => (continuousAt_cappedTubeHeight g hadm hP hN hS D u hu).continuousWithinAt

instance instFactTruncatedHeightProperties [Fact ParameterBoundsHold] [Fact NormalizationPropertiesHold] [Fact TubeStripPropertiesHold] :
    Fact TruncatedHeightProperties := ⟨truncatedHeightProperties_holds⟩

end MonopoleEquations.BubbleGluing
