import MonopoleEquations.LinearizationLimits.GaugeActionConnectionCoefficients
open scoped Quaternion RealInnerProductSpace ContDiff Topology Manifold
open Set Filter MeasureTheory Metric
noncomputable section
namespace MonopoleEquations
namespace GaugeActionIntegralConvergence
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜}
  {M : ℝ → CompatibleMetric B}

omit [MeasurableSpace X] [BorelSpace X] in
theorem atlasProperties [Fact AtlasPropertiesHold] (𝒜 : FiniteAtlas X) : 𝒜.IsAdmissible := (@Fact.out AtlasPropertiesHold _) 𝒜
theorem integralProperties [Fact IntegralPropertiesHold] (G : OrthonormalFrameMetric 𝒜) : G.IntegralProperties := (@Fact.out IntegralPropertiesHold _) G

omit [MeasurableSpace X] [BorelSpace X] in
theorem exists_compactShrinking_subset_compactPiece [Fact AtlasPropertiesHold] (a : Fin 𝒜.numCharts) {K : Set RealFourSpace} (hK : IsCompact K) (hKU : K ⊆ 𝒜.chartTarget a) :
    ∃ K' : CompactShrinking 𝒜, K ⊆ K'.compactPiece a := by
  obtain ⟨K0, h1, h2⟩ := (atlasProperties 𝒜).exists_compact_shrinking
  refine ⟨⟨fun b => K0 b ∪ if b = a then K else ∅, fun b => (h1 b).1.union ?_,
    fun b => union_subset (h1 b).2 ?_, fun p => ?_⟩, ?_⟩
  · split_ifs
    exacts [hK, isCompact_empty]
  · split_ifs with h
    exacts [h ▸ hKU, empty_subset _]
  · obtain ⟨b, hb, hb'⟩ := h2 p
    exact ⟨b, hb, interior_mono subset_union_left hb'⟩
  · simp

theorem exists_setIntegral_le_mul_integral [Fact AtlasPropertiesHold] [Fact IntegralOfCompatibleFamily] [Fact CurvatureVolumeBounded] [Fact IntegralPropertiesHold] (hP : P.IsQuaternionicUnitary) (hM : CompatibleMetric.IsSmoothFamily M)
    (a : Fin 𝒜.numCharts) {K : Set RealFourSpace} (hK : IsCompact K) (hKU : K ⊆ 𝒜.chartTarget a) :
    ∃ C, 0 ≤ C ∧ ∀ t ∈ Icc (-1 : ℝ) 2, ∀ h : 𝒜.LocalFamily ℝ, 𝒜.IsContinuous h → (∀ a, ∀ x ∈ 𝒜.chartTarget a, 0 ≤ h a x) →
      ∫ x in K, h a x ≤ C * (M t).frameGeometry.integral h := by
  obtain ⟨K', hK'⟩ := exists_compactShrinking_subset_compactPiece a hK hKU
  obtain ⟨C, hC, h1⟩ := ((@Fact.out IntegralOfCompatibleFamily _) X 𝒜 (M 0).frameGeometry).2.2.2 K'
  obtain ⟨D, hD, h2⟩ := (@Fact.out CurvatureVolumeBounded _) r s V X P 𝒜 B M hP hM
  refine ⟨C * D, by positivity, fun t ht h hh h0 => ?_⟩
  have nn : ∀ b, 0 ≤ᵐ[volume.restrict (K'.compactPiece b)] h b := fun b =>
    (ae_restrict_iff' (K'.isCompact b).measurableSet).mpr (Eventually.of_forall fun x hx => h0 b x (K'.subset_chartTarget b hx))
  calc ∫ x in K, h a x ≤ ∫ x in K'.compactPiece a, h a x :=
        setIntegral_mono_set (((hh.2 a).mono (K'.subset_chartTarget a)).integrableOn_compact (K'.isCompact a)) (nn a)
          hK'.eventuallyLE
    _ ≤ ∑ b, ∫ x in K'.compactPiece b, h b x :=
        Finset.single_le_sum (f := fun b => ∫ x in K'.compactPiece b, h b x) (fun b _ => integral_nonneg_of_ae (nn b))
          (Finset.mem_univ a)
    _ ≤ C * (M 0).frameGeometry.integral h := (h1 h hh.1 hh.2 h0).2
    _ ≤ C * (D * (M t).frameGeometry.integral h) :=
        mul_le_mul_of_nonneg_left ((h2 0 (by norm_num)).2.2.2 t ht h hh h0) hC.le
    _ = _ := by ring

theorem tendsto_integral_zero_of_tendsto_setIntegral [Fact AtlasPropertiesHold] [Fact IntegralOfCompatibleFamily] [Fact CurvatureVolumeBounded] [Fact IntegralPropertiesHold] (hP : P.IsQuaternionicUnitary)
    (hM : CompatibleMetric.IsSmoothFamily M) {ι : Type} {l : Filter ι} {tn : ι → ℝ} {h : ι → 𝒜.LocalFamily ℝ} {O Ω : Set X}
    (hO : IsOpen O) (hΩ : Oᶜ ⊆ Ω)
    (hh : ∀ᶠ n in l, tn n ∈ Icc (-1 : ℝ) 2 ∧ 𝒜.IsContinuous (h n) ∧ (∀ a, ∀ x ∈ 𝒜.chartTarget a, 0 ≤ h n a x) ∧
      ∀ a, ∀ x ∈ 𝒜.chartTargetOver O a, h n a x = 0)
    (hloc : ∀ a, ∀ K ⊆ 𝒜.chartTargetOver Ω a, IsCompact K → Tendsto (fun n => ∫ x in K, h n a x) l (𝓝 0)) :
    Tendsto (fun n => (M (tn n)).frameGeometry.integral (h n)) l (𝓝 0) := by
  obtain ⟨K0, h1, h2⟩ := (atlasProperties 𝒜).exists_compact_shrinking
  let K' : CompactShrinking 𝒜 := ⟨K0, fun a => (h1 a).1, fun a => (h1 a).2, h2⟩
  obtain ⟨C, hC, h1⟩ := ((@Fact.out IntegralOfCompatibleFamily _) X 𝒜 (M 0).frameGeometry).2.2.2 K'
  obtain ⟨D, hD, h2⟩ := (@Fact.out CurvatureVolumeBounded _) r s V X P 𝒜 B M hP hM
  have hc : ∀ a, IsCompact (K'.compactPiece a \ 𝒜.chartTargetOver O a) := fun a => (K'.isCompact a).diff ((atlasProperties 𝒜).isOpen_chartImage O hO a)
  have hs : ∀ a, K'.compactPiece a \ 𝒜.chartTargetOver O a ⊆ 𝒜.chartTargetOver Ω a := fun a x hx =>
    ⟨K'.subset_chartTarget a hx.1, hΩ fun h => hx.2 ⟨K'.subset_chartTarget a hx.1, h⟩⟩
  have ht : Tendsto (fun n => D * (C * ∑ a, ∫ x in K'.compactPiece a \ 𝒜.chartTargetOver O a, h n a x)) l (𝓝 0) := by
    have := ((tendsto_finsetSum Finset.univ fun a _ => hloc a _ (hs a) (hc a)).const_mul C).const_mul D
    simpa using this
  refine squeeze_zero' (hh.mono fun n hn => (integralProperties _).integral_nonneg hn.2.2.1) (hh.mono fun n hn => ?_) ht
  obtain ⟨a1, a2, a3, a4⟩ := hn
  refine ((h2 _ a1).2.2.2 0 (by norm_num) _ a2 a3).trans (mul_le_mul_of_nonneg_left
    ((h1 _ a2.1 a2.2 a3).1.trans (le_of_eq ?_)) hD.le)
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (K'.isCompact a).measurableSet sdiff_subset fun x hx => ?_
  by_contra hne
  exact hx.2 ⟨hx.1, fun hx' => hne (a4 a x hx')⟩

omit [T2Space X] [CompactSpace X] [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] in
theorem isContinuous_mul {f g : 𝒜.LocalFamily ℝ} (hf : 𝒜.IsContinuous f) (hg : 𝒜.IsContinuous g) :
    𝒜.IsContinuous (fun a x => f a x * g a x) :=
  ⟨fun a b x hx => by simp only; rw [hf.1 a b x hx, hg.1 a b x hx], fun a => (hf.2 a).mul (hg.2 a)⟩
omit [T2Space X] [CompactSpace X] [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] in
theorem isContinuous_add {f g : 𝒜.LocalFamily ℝ} (hf : 𝒜.IsContinuous f) (hg : 𝒜.IsContinuous g) :
    𝒜.IsContinuous (fun a x => f a x + g a x) :=
  ⟨fun a b x hx => by simp only; rw [hf.1 a b x hx, hg.1 a b x hx], fun a => (hf.2 a).add (hg.2 a)⟩
omit [T2Space X] [CompactSpace X] [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] in
theorem isContinuous_const (c : ℝ) : 𝒜.IsContinuous (fun _ _ => c) := ⟨fun _ _ _ _ => rfl, fun _ => continuousOn_const⟩

theorem abs_integral_le_integral_of_abs_le [Fact IntegralPropertiesHold] (G : OrthonormalFrameMetric 𝒜) {p q : 𝒜.LocalFamily ℝ} (hp : 𝒜.IsContinuous p) (hq : 𝒜.IsContinuous q)
    (h : ∀ a, ∀ x ∈ 𝒜.chartTarget a, |p a x| ≤ q a x) : |G.integral p| ≤ G.integral q := by
  refine abs_le.mpr ⟨?_, (integralProperties G).integral_mono hp hq fun a x hx => (abs_le.mp (h a x hx)).2⟩
  have := (integralProperties G).integral_mono (isContinuous_mul (isContinuous_const (-1)) hq) hp fun a x hx => by
    simpa using (abs_le.mp (h a x hx)).1
  rw [(integralProperties G).integral_const_mul] at this
  linarith

theorem tendsto_integral_zero_of_abs_le_mul_of_sq_tendsto_zero [Fact IntegralPropertiesHold] {ι : Type} {l : Filter ι} {G : ι → OrthonormalFrameMetric 𝒜} {p f g : ι → 𝒜.LocalFamily ℝ} {C : ℝ}
    (h : ∀ᶠ n in l, 𝒜.IsContinuous (p n) ∧ 𝒜.IsContinuous (f n) ∧ 𝒜.IsContinuous (g n) ∧
      (∀ a, ∀ x ∈ 𝒜.chartTarget a, |p n a x| ≤ f n a x * g n a x) ∧ (G n).integral (fun a x => f n a x ^ 2) ≤ C)
    (hg : Tendsto (fun n => (G n).integral fun a x => g n a x ^ 2) l (𝓝 0)) :
    Tendsto (fun n => (G n).integral (p n)) l (𝓝 0) := by
  have h1 : Tendsto (fun n => √(C * (G n).integral fun a x => g n a x ^ 2)) l (𝓝 0) := by
    simpa using (hg.const_mul C).sqrt
  refine squeeze_zero_norm' (h.mono fun n hn => ?_) h1
  obtain ⟨a1, a2, a3, a4, a5⟩ := hn
  refine (abs_integral_le_integral_of_abs_le (G n) a1 (isContinuous_mul a2 a3) a4).trans ((le_abs_self _).trans (Real.abs_le_sqrt ?_))
  exact ((integralProperties (G n)).integral_mul_sq_le_mul_integral_sq a2 a3).trans
    (mul_le_mul_of_nonneg_right a5 ((integralProperties (G n)).integral_nonneg fun _ _ _ => sq_nonneg _))

omit [FiniteDimensional ℝ V] [T2Space X] [CompactSpace X] [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X]
  [BorelSpace X] in
theorem isMetricConnection_of_equivalentOffFinite_metric {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {κ : TransitionCocycle 𝒜 W}
    {Γ : Fin 𝒜.numCharts → Connection W} (B' : B.EquivalentOffFinite) (t : ℝ) (h : κ.IsMetricConnection (B'.metric M t).frameGeometry Γ) :
    κ.IsMetricConnection (M t).frameGeometry Γ := by
  refine ⟨h.isMetricOn, fun a b => ⟨(h.isParallel_pullback a b).contDiffOn, fun x hx i => ?_⟩⟩
  have hO : SpinGaugeMonoid.frameChange (B'.1.liftedTransition a b) x = SpinGaugeMonoid.frameChange (B.liftedTransition a b) x := by
    simp only [SpinGaugeMonoid.frameChange, (B'.2.1 a b x hx).1, (B'.2.1 a b x hx).2]
  have := (h.isParallel_pullback a b).frameDeriv_add_comp_eq_comp x hx i
  simp only [Connection.pullback, CompatibleMetric.frameGeometry] at this ⊢
  rw [← hO]
  exact this

end GaugeActionIntegralConvergence
end MonopoleEquations
