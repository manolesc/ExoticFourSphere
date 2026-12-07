import MonopoleEquations.QuotientGluingModel.TubeStripOpen
open scoped Manifold ContDiff Topology ComplexConjugate Real
open Set Metric Complex Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.TubeStripOpenness
open MonopoleEquations.BubbleGluing

theorem isSmoothLocalDiffeomorphAt_comp {f g : ComplexTwoSpace → ComplexTwoSpace} {u : ComplexTwoSpace} (hf : IsSmoothLocalDiffeomorphAt f u) (hg : IsSmoothLocalDiffeomorphAt g (f u)) :
    IsSmoothLocalDiffeomorphAt (g ∘ f) u :=
  (hf : IsLocalDiffeomorphAt modelComplexTwoSpace modelComplexTwoSpace ∞ f u).comp (hg := hg)

theorem continuousAt_of_isSmoothLocalDiffeomorphAt {f : ComplexTwoSpace → ComplexTwoSpace} {u : ComplexTwoSpace} (h : IsSmoothLocalDiffeomorphAt f u) : ContinuousAt f u :=
  (h : IsLocalDiffeomorphAt modelComplexTwoSpace modelComplexTwoSpace ∞ f u).contMDiffAt.continuousAt

theorem isOpen_image_of_isSmoothLocalDiffeomorphAt (φ : ComplexTwoSpace → ComplexTwoSpace) (W : Set ComplexTwoSpace) (hW : IsOpen W) (h : ∀ p ∈ W, IsSmoothLocalDiffeomorphAt φ p) :
    IsOpen (φ '' W) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨Φ, h1, h2⟩ := h p hp
  have o : IsOpen (Φ.toOpenPartialHomeomorph '' (W ∩ Φ.source)) :=
    Φ.toOpenPartialHomeomorph.isOpen_image_of_subset_source (hW.inter Φ.open_source)
      inter_subset_right
  refine mem_of_superset (o.mem_nhds ⟨p, ⟨hp, h1⟩, (h2 h1).symm⟩) ?_
  rintro _ ⟨q, hq, rfl⟩
  exact ⟨q, hq.1, h2 hq.2⟩

def fromNormalizedBijDomain : Set ComplexTwoSpace := {p | p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.2 ≠ 1}

theorem isOpen_fromNormalizedBijDomain : IsOpen fromNormalizedBijDomain :=
  (isOpen_ne_fun continuous_fst continuous_const).inter
    ((isOpen_ne_fun continuous_snd continuous_const).inter
    (isOpen_ne_fun continuous_snd continuous_const))

variable {g : GluingData} (hg : g.IsAdmissible) (N : g.FromNormalizedProperties)
include hg N

theorem mem_fromNormalizedBijDomain_of_mem_normalizedTubeDomain (D : TubeFace) {p : ComplexTwoSpace} (hp : p ∈ g.normalizedTubeDomain D) : p ∈ fromNormalizedBijDomain := ⟨N.fst_ne_zero_of_mem_normalizedTubeDomain D p hp, hp.1, hp.2.1⟩

theorem normalizedTubeDomain_eq_inter_preimage (D : TubeFace) : g.normalizedTubeDomain D = fromNormalizedBijDomain ∩ g.fromNormalized D ⁻¹' tubeDomain g.params D := by
  ext p
  exact ⟨fun hp => ⟨mem_fromNormalizedBijDomain_of_mem_normalizedTubeDomain hg N D hp, hp.2.2⟩, fun hp => ⟨hp.1.2.1, hp.1.2.2, hp.2⟩⟩

theorem isOpen_normalizedTubeDomain (D : TubeFace) : IsOpen (g.normalizedTubeDomain D) := by
  rw [normalizedTubeDomain_eq_inter_preimage hg N D]
  exact ContinuousOn.isOpen_inter_preimage
    (fun p hp => (continuousAt_of_isSmoothLocalDiffeomorphAt (N.isSmoothLocalDiffeomorphAt_fromNormalized D p hp.1 hp.2.1 hp.2.2)).continuousWithinAt) isOpen_fromNormalizedBijDomain
    (hg.1.tubesAreOpenCharts D).1

theorem mapsTo_normalizedTubeChart (D : TubeFace) : MapsTo (g.normalizedTubeChart D) (g.normalizedTubeDomain D) genericLocus := fun _ hp =>
  (hg.1.tubesAreOpenCharts D).2.1 hp.2.2

theorem inj (D : TubeFace) : InjOn (g.normalizedTubeChart D) (g.normalizedTubeDomain D) := by
  intro p hp p' hp' e
  have := (hg.1.tubesAreOpenCharts D).2.2.1 hp.2.2 hp'.2.2 e
  exact (N.bijOn_fromNormalized D).injOn (mem_fromNormalizedBijDomain_of_mem_normalizedTubeDomain hg N D hp) (mem_fromNormalizedBijDomain_of_mem_normalizedTubeDomain hg N D hp') this

theorem isSmoothLocalDiffeomorphAt_normalizedTubeChart (D : TubeFace) (p : ComplexTwoSpace) (hp : p ∈ g.normalizedTubeDomain D) : IsSmoothLocalDiffeomorphAt (g.normalizedTubeChart D) p := by
  have h1 := N.isSmoothLocalDiffeomorphAt_fromNormalized D p (N.fst_ne_zero_of_mem_normalizedTubeDomain D p hp) hp.1 hp.2.1
  have h2 := (hg.1.tubesAreOpenCharts D).2.2.2 _ hp.2.2
  exact isSmoothLocalDiffeomorphAt_comp h1 h2

theorem image_normalizedTubeChart_eq_tube (D : TubeFace) : g.normalizedTubeChart D '' g.normalizedTubeDomain D = tube g.params D := by
  ext u
  constructor
  · rintro ⟨p, hp, rfl⟩; exact ⟨_, hp.2.2, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨p', hp', e⟩ := N.exists_fromNormalized_eq D p hp
    exact ⟨p', hp', by rw [← e]; rfl⟩

theorem truncLogRadius_normalizedTubeChart (D : TubeFace) (m : ℝ) (p : ComplexTwoSpace) (hp : p ∈ g.normalizedTubeDomain D) :
    g.truncLogRadius D m (g.normalizedTubeChart D p) = min (g.scaledLogNorm p.1) m := by
  have e : ∃ p' ∈ g.normalizedTubeDomain D, g.normalizedTubeChart D p' = g.normalizedTubeChart D p := ⟨p, hp, rfl⟩
  unfold GluingData.truncLogRadius
  rw [dif_pos e, inj hg N D e.choose_spec.1 hp e.choose_spec.2]

theorem truncLogRadius_of_not_mem_tube (D : TubeFace) (m : ℝ) (u : ComplexTwoSpace) (hu : u ∉ tube g.params D) : g.truncLogRadius D m u = m := by
  unfold GluingData.truncLogRadius
  rw [dif_neg]
  rintro ⟨p, hp, e⟩
  exact hu (image_normalizedTubeChart_eq_tube hg N D ▸ ⟨p, hp, e⟩)

theorem isOpen_image_normalizedTubeChart (D : TubeFace) (W : Set ComplexTwoSpace) (hW : IsOpen W) (hs : W ⊆ g.normalizedTubeDomain D) :
    IsOpen (g.normalizedTubeChart D '' W) := by
  have e : g.normalizedTubeChart D '' W = tubeChart g.params D '' (g.fromNormalized D '' W) := by
    rw [Set.image_image]; rfl
  rw [e]
  have o1 : IsOpen (g.fromNormalized D '' W) := isOpen_image_of_isSmoothLocalDiffeomorphAt _ W hW fun p hp =>
    have := mem_fromNormalizedBijDomain_of_mem_normalizedTubeDomain hg N D (hs hp); N.isSmoothLocalDiffeomorphAt_fromNormalized D p this.1 this.2.1 this.2.2
  refine isOpen_image_of_isSmoothLocalDiffeomorphAt _ _ o1 ?_
  rintro _ ⟨p, hp, rfl⟩
  exact (hg.1.tubesAreOpenCharts D).2.2.2 _ (hs hp).2.2

end MonopoleEquations.TubeStripOpenness

namespace MonopoleEquations.BubbleGluing
open MonopoleEquations.TubeStripOpenness

theorem tubeStripPropertiesHold [Fact ParameterBoundsHold] [Fact NormalizationPropertiesHold] : TubeStripPropertiesHold := fun g hg =>
  have P : g.CutoffProfileProperties := (Fact.out : ParameterBoundsHold) g hg
  have N : g.FromNormalizedProperties := (Fact.out : NormalizationPropertiesHold) g hg
  have hr : 100 ≤ g.heightUnit := by unfold GluingData.heightUnit; linarith [P.depth_ge]
  have hr0 : 0 < g.heightUnit := by linarith
  { isOpen_normalizedTubeDomain := isOpen_normalizedTubeDomain hg N
    mapsTo_normalizedTubeChart := mapsTo_normalizedTubeChart hg N
    injOn_normalizedTubeChart := inj hg N
    isSmoothLocalDiffeomorphAt_normalizedTubeChart := isSmoothLocalDiffeomorphAt_normalizedTubeChart hg N
    image_normalizedTubeChart := image_normalizedTubeChart_eq_tube hg N
    truncLogRadius_normalizedTubeChart := truncLogRadius_normalizedTubeChart hg N
    truncLogRadius_of_not_mem_tube := truncLogRadius_of_not_mem_tube hg N
    isOpen_image_normalizedTubeChart := isOpen_image_normalizedTubeChart hg N
    isOpen_tubeStrip := isOpen_tubeStrip g hr0
    eq_of_neighborOffset_lt := fun D i j w _ _ => eq_of_neighborOffset_lt g hr D i j w }

instance instFactStripProperties [Fact ParameterBoundsHold] [Fact NormalizationPropertiesHold] : Fact TubeStripPropertiesHold :=
  ⟨tubeStripPropertiesHold⟩

end MonopoleEquations.BubbleGluing
