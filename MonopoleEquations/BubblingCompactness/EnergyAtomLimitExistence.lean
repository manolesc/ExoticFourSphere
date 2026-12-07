import MonopoleEquations.BubblingCompactness.FrameGeometryIntegral
open scoped ContDiff Topology RealInnerProductSpace Manifold
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace OffFiniteEquivalenceConvergence

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [T2Space X] [CompactSpace X]
  [IsManifold (𝓡 4) ∞ X] {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}

theorem exists_isIsoOver_of_gaugeEquivalentOffFinite {B B' : LiftedPrincipalBundle P 𝒜} (h : GaugeEquivalentOffFinite B B') :
    ∃ S0 : Finset X, ∃ g, IsIsoOver B B' (↑S0)ᶜ g := by
  obtain ⟨_, S0, g, hg, hi⟩ := h
  exact ⟨S0, g, ⟨fun a => ⟨(hg a).1, (hg a).2⟩, hi⟩⟩

theorem hasSameSpinAndCocycleDefect_of_gaugeEquivalentOffFinite [Fact IsoOverProperties] (hP : P.IsQuaternionicUnitary) {B B' : LiftedPrincipalBundle P 𝒜} (h : GaugeEquivalentOffFinite B B') : HasSameSpinAndCocycleDefect B B' := by
  obtain ⟨S0, g, hg⟩ := exists_isIsoOver_of_gaugeEquivalentOffFinite h
  exact ((Fact.out : IsoOverProperties) X r s V P 𝒜 B B' B' hP).2.2.2.2.2.1 (↑S0) g S0.finite_toSet h.1 hg

theorem gaugeEquivalentOffFinite_of_isIsoOver [Fact IsoOverProperties] (hP : P.IsQuaternionicUnitary) {B B1 B2 : LiftedPrincipalBundle P 𝒜} (h1 : GaugeEquivalentOffFinite B B1)
    (hs : HasSameSpinTransitions B B2) {S : Finset X} {h : 𝒜.LocalFamily (GaugeAmbientAlgebra r s)} (h2 : IsIsoOver B1 B2 (↑S)ᶜ h) :
    GaugeEquivalentOffFinite B B2 := by
  classical
  obtain ⟨S0, g, hg⟩ := exists_isIsoOver_of_gaugeEquivalentOffFinite h1
  have hc := ((Fact.out : IsoOverProperties) X r s V P 𝒜 B B1 B2 hP).2.2.2.1 _ _ g h hg h2
  have he : ((↑S0 : Set X)ᶜ ∩ (↑S : Set X)ᶜ) = (↑(S0 ∪ S) : Set X)ᶜ := by
    rw [Finset.coe_union, compl_union]
  rw [he] at hc
  exact ⟨hs, S0 ∪ S, _, fun a => ⟨(hc.isSmoothUnitaryOn a).contDiffOn, (hc.isSmoothUnitaryOn a).mem_unitary⟩, hc.intertwines_transition⟩

end

end OffFiniteEquivalenceConvergence

open OffFiniteEquivalenceConvergence in
theorem existsLimitWithEnergyAtoms_of_energyLossQuantized [Fact ExistsChartwiseLimitOffFinite] [Fact EnergyLossQuantizedAtFinitePoints] [Fact IsoOverProperties] [Fact TendstoSmoothLocallyProperties]
    [Fact UniformContDiffBoundComp] [Fact AtlasPropertiesHold] : ExistsLimitWithEnergyAtoms := by
  intro X _ _ _ _ _ _ _ r s V _ _ _ P 𝒜 B M ι l Bn tn t' c S hP hstar hM ht hcfg hjet hpunct hball
  have hA := @Fact.out AtlasPropertiesHold _
  have hadm : 𝒜.IsAdmissible := hA 𝒜
  have hfr : ∀ a, TendstoSmoothLocally (l : Filter ι) (𝒜.chartTarget a) (fun n => ((Bn n).metric M (tn n)).frame a) ((M t').frame a) :=
    fun a => tendstoSmoothLocally_comp_tendsto (hadm.isOpen_chartTarget a) (fun z : ℝ × RealFourSpace => (M z.1).frame a z.2) (hM a) tn t' ht
  obtain ⟨B'', g, c', hchart, hSib, hTC, hCfg, hIso⟩ := (Fact.out : ExistsChartwiseLimitOffFinite) X r s V P 𝒜 B ι l (M t')
    (fun n => (Bn n).1) (fun n => (Bn n).metric M (tn n)) c hP (↑S : Set X) S.finite_toSet hstar
    ⟨hfr, hcfg.mono fun n hn => ⟨hasSameSpinAndCocycleDefect_of_gaugeEquivalentOffFinite hP (Bn n).2, hn⟩⟩ hjet hpunct
  obtain ⟨n0, h0, hi0⟩ := hIso.exists
  have hOff : GaugeEquivalentOffFinite B B'' := gaugeEquivalentOffFinite_of_isIsoOver hP (Bn n0).2 hSib.spin_eq hi0
  let B' : B.EquivalentOffFinite := ⟨B'', hOff⟩
  obtain ⟨m, hmR, hmC, hmL, hmLev⟩ := (Fact.out : EnergyLossQuantizedAtFinitePoints) X r s V P 𝒜 B ι l (M t')
    (fun n => (Bn n).1) (fun n => (Bn n).metric M (tn n)) c hP S g c' B'' (B'.metric M t') hchart rfl
    (hCfg _ rfl) hball
  have key : ∀ n, ((Bn n).metric M (tn n)).frameGeometry.integral = (M (tn n)).frameGeometry.integral :=
    fun n => metric_frameGeometry_integral (Bn n) M (tn n)
  have key' : (B'.metric M t').frameGeometry.integral = (M t').frameGeometry.integral := metric_frameGeometry_integral B' M t'
  have hL : ∀ φ : X → ℝ, Continuous φ → ∀ f,
      Tendsto (fun n => (M (tn n)).frameGeometry.integral fun a x =>
        𝒜.localize φ a x * factorNormSq f (selfDualFieldStrength ((M (tn n)).frame a) ((c n).potential a) x)) l
        (𝓝 ((M t').frameGeometry.integral fun a x => 𝒜.localize φ a x * factorNormSq f (selfDualFieldStrength ((M t').frame a) (c'.potential a) x))) ∧
      Tendsto (fun n => (M (tn n)).frameGeometry.integral fun a x =>
        𝒜.localize φ a x * factorNormSq f (antiSelfDualFieldStrength ((M (tn n)).frame a) ((c n).potential a) x)) l
        (𝓝 (((M t').frameGeometry.integral fun a x => 𝒜.localize φ a x * factorNormSq f (antiSelfDualFieldStrength ((M t').frame a) (c'.potential a) x)) +
          ∑ x ∈ S, 8 * Real.pi ^ 2 * m x f * φ x)) := by
    intro φ hφ f
    have := hmL φ hφ f
    simp only [key, key', metric_frame] at this
    exact this
  refine ⟨B', c', g, m, ⟨ht, hCfg _ (metric_frame B' M t'), fun a => (hchart.convergesAfterGauge a).eventuallyUnitaryLocally,
    fun a => (hchart.convergesAfterGauge a).tendsto_potential, fun a => (hchart.convergesAfterGauge a).tendsto_spinor, hTC⟩, fun a => hchart.convergesAfterGauge a, hmR, hmC,
    fun hne => ⟨hne, hL⟩, ⟨fun x hx => (Finset.mem_filter.1 hx).2, fun φ hφ f => ⟨(hL φ hφ f).1, ?_⟩⟩,
    hmLev⟩
  have hs : (∑ x ∈ S.filter (fun p => m p ≠ 0), 8 * Real.pi ^ 2 * (m x f : ℝ) * φ x) =
      ∑ x ∈ S, 8 * Real.pi ^ 2 * (m x f : ℝ) * φ x := by
    refine Finset.sum_filter_of_ne fun x _ hx hm => hx ?_
    simp [hm]
  rw [hs]
  exact (hL φ hφ f).2

instance instFactExistsLimitWithEnergyAtoms
    [Fact ExistsChartwiseLimitOffFinite] [Fact EnergyLossQuantizedAtFinitePoints] [Fact IsoOverProperties] [Fact TendstoSmoothLocallyProperties] [Fact UniformContDiffBoundComp]
    [Fact AtlasPropertiesHold] : Fact ExistsLimitWithEnergyAtoms := ⟨existsLimitWithEnergyAtoms_of_energyLossQuantized⟩

end MonopoleEquations
