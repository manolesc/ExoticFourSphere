import MonopoleEquations.SectionSpacesAndFibreAlgebras.VolumeRatioSmoothness
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
open Set MeasureTheory
noncomputable section
namespace MonopoleEquations
namespace VolumeRatio

variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X}
  {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {P : QuaternionicRepresentation r s V}
  {B : LiftedPrincipalBundle P 𝒜}

theorem isContinuous_mul {f g : 𝒜.LocalFamily ℝ} (hf : 𝒜.IsContinuous f) (hg : 𝒜.IsContinuous g) :
    𝒜.IsContinuous (fun a x => f a x * g a x) :=
  ⟨fun a b x hx => by simp only; rw [hf.1 a b x hx, hg.1 a b x hx], fun a => (hf.2 a).mul (hg.2 a)⟩

theorem isContinuous_const (c : ℝ) : 𝒜.IsContinuous (fun _ _ => c) :=
  ⟨fun _ _ _ _ => rfl, fun _ => continuousOn_const⟩

variable [T2Space X] [CompactSpace X] [IsManifold (𝓡 4) ∞ X]

theorem exists_pos_le_volumeRatio [Fact LocalIsometryNaturality] [Fact AtlasPropertiesHold] (𝒟 : DeformationPath B) (t : ℝ) :
    ∃ c > 0, ∀ a, ∀ x ∈ 𝒜.chartTarget a, c ≤ volumeRatio 𝒟 t a x := by
  by_cases h : ∃ a, ∃ x, x ∈ 𝒜.chartTarget a
  · obtain ⟨a, x, hx⟩ := h
    have hc : 𝒜.IsContinuous (fun a x => -volumeRatio 𝒟 t a x) :=
      ⟨fun a b x hx => by simp only [isCompatible_volumeRatio 𝒟 t a b x hx], fun a => ((isContinuous_volumeRatio 𝒟 t).2 a).neg⟩
    obtain ⟨b, y, hy, hmax⟩ := ((Fact.out (p := AtlasPropertiesHold)) 𝒜).exists_forall_le hc a x hx
    exact ⟨volumeRatio 𝒟 t b y, volumeRatio_pos 𝒟 t b hy, fun c z hz => neg_le_neg_iff.mp (hmax c z hz)⟩
  · push Not at h
    exact ⟨1, one_pos, fun a x hx => absurd hx (h a x)⟩

variable [MeasurableSpace X] [BorelSpace X]

theorem integral_volumeRatio_mul [Fact LocalIsometryNaturality] [Fact IntegralPropertiesHold] [Fact AtlasPropertiesHold] (𝒟 : DeformationPath B) (t : ℝ)
    {f : 𝒜.LocalFamily ℝ} (hf : 𝒜.IsContinuous f) :
    (𝒟.metric 0).frameGeometry.integral (fun a x => volumeRatio 𝒟 t a x * f a x) = (𝒟.metric t).frameGeometry.integral f := by
  have hA : 𝒜.IsAdmissible := (Fact.out (p := AtlasPropertiesHold)) 𝒜
  have h0 := (Fact.out (p := IntegralPropertiesHold)) (𝒟.metric 0).frameGeometry
  have h1 := (Fact.out (p := IntegralPropertiesHold)) (𝒟.metric t).frameGeometry
  obtain ⟨χ, hχ⟩ := hA.exists_isPartitionOfUnity
  rw [h0.integral_eq_sum_partitionOfUnity hχ (isContinuous_mul (isContinuous_volumeRatio 𝒟 t) hf), h1.integral_eq_sum_partitionOfUnity hχ hf]
  refine Finset.sum_congr rfl fun a _ => ?_
  refine setIntegral_congr_fun ((𝒟.metric 0).frame_isSmoothOn a).isOpen.measurableSet fun x hx => ?_
  have hp := ((𝒟.metric 0).frame_isSmoothOn a).volumeDensity_pos hx
  show χ a _ * (volumeRatio 𝒟 t a x * f a x) * ((𝒟.metric 0).frame a).volumeDensity x = χ a _ * f a x * ((𝒟.metric t).frame a).volumeDensity x
  simp only [volumeRatio]
  field_simp

end VolumeRatio
end MonopoleEquations
