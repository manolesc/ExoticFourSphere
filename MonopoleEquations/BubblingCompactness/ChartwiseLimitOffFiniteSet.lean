import MonopoleEquations.BubblingCompactness.LimitBundleStatements
open scoped ContDiff Topology RealInnerProductSpace Manifold
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace ChartTargetComplement
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X}

theorem chartTarget_diff_chartTargetOver (S : Set X) (a : Fin 𝒜.numCharts) : 𝒜.chartTarget a \ 𝒜.chartTargetOver S a = 𝒜.chartTargetOver Sᶜ a := by
  ext x
  exact ⟨fun h => ⟨h.1, fun hs => h.2 ⟨h.1, hs⟩⟩, fun h => ⟨h.1, fun hs => h.2 hs.2⟩⟩

theorem chartTargetOver_finite {S : Set X} (hS : S.Finite) (a : Fin 𝒜.numCharts) : (𝒜.chartTargetOver S a).Finite := by
  refine (hS.image (𝒜.chart a)).subset fun x hx => ?_
  exact ⟨(𝒜.chart a).symm x, hx.2, (𝒜.chart a).right_inv hx.1⟩

theorem tendstoSmoothLocally_mono {ι E W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup W]
    [NormedSpace ℝ W] {l : Filter ι} {U U' : Set E} {f : ι → E → W} {g : E → W} (h : TendstoSmoothLocally l U f g)
    (hU : U' ⊆ U) (ho : IsOpen U') : TendstoSmoothLocally l U' f g :=
  ⟨ho, h.contDiffOn.mono hU, fun x hx k => h.tendsto_iteratedFDeriv x (hU hx) k⟩
end ChartTargetComplement

open ChartTargetComplement in
theorem existsChartwiseLimitOffFinite_of_gaugeLimitOffFiniteSet [Fact GaugeLimitOffFiniteSet] [Fact ExistsLimitBundle] [Fact NearbyBundlesGaugeIsomorphic] [Fact IsoExtendsOffFiniteSet]
    [Fact IsoOverProperties] : ExistsChartwiseLimitOffFinite := by
  intro X _ _ _ _ _ _ _ r s V _ _ _ P 𝒜 B ι l M' Bn M c hP S hS hconv hfam hjet hpunct
  have hSc : ∀ a, IsOpen (𝒜.chartTarget a \ 𝒜.chartTargetOver S a) := fun a =>
    ((hfam.tendsto_frame a).isOpen).sdiff (chartTargetOver_finite hS a).isClosed
  have hloc : ∀ a, ∃ (g : ι → RealFourSpace → GaugeAmbientAlgebra r s) (A' : GaugePotential r s) (Φ' : RealFourSpace → V),
      ContDiffOn ℝ ∞ A' (𝒜.chartTarget a) ∧ ContDiffOn ℝ ∞ Φ' (𝒜.chartTarget a) ∧
      ConvergesAfterGauge P l (fun n => (M n).localConfiguration (c n) a) g ⟨𝒜.chartTargetOver Sᶜ a, M'.frame a, A', Φ'⟩ := by
    intro a
    have hok : EventuallySmoothLocally (l : Filter ι) (fun n => (M n).localConfiguration (c n) a) (𝒜.chartTarget a \ 𝒜.chartTargetOver S a) := by
      intro x hx
      obtain ⟨ρ, hρ, hb⟩ := Metric.isOpen_iff.1 (hfam.tendsto_frame a).isOpen x hx.1
      refine ⟨ρ, hρ, ?_⟩
      filter_upwards [hfam.eventually_sameSpin_isSmoothConfiguration] with n hn
      exact ⟨⟨isOpen_ball, ((M n).frame_isSmoothOn a).contDiffOn.mono hb, fun y hy => ((M n).frame_isSmoothOn a).isInvertible y (hb hy)⟩,
        (hn.2.isConnection.smooth a).mono hb, (hn.2.isSmoothSection.1 a).mono hb⟩
    have hm := (Fact.out : GaugeLimitOffFiniteSet) r s V P 0 hP ι l
      (fun n => (M n).localConfiguration (c n) a) (𝒜.chartTarget a) (𝒜.chartTargetOver S a) (M'.frame a) (hconv a) (chartTargetOver_finite hS a)
      (M'.frame_isSmoothOn a) hok (tendstoSmoothLocally_mono (hfam.tendsto_frame a) sdiff_subset (hSc a))
      (by rw [chartTarget_diff_chartTargetOver]; exact hjet a)
      (by
        have he : 𝒜.chartTargetOver S a ∩ 𝒜.chartTarget a = 𝒜.chartTargetOver S a := inter_eq_left.2 inter_subset_left
        rw [he]; exact hpunct a)
    obtain ⟨g, A', Φ', h1, h2, h3⟩ := hm
    rw [chartTarget_diff_chartTargetOver] at h3
    exact ⟨g, A', Φ', h1, h2, h3⟩
  choose g A' Φ' h1 h2 h3 using hloc
  let g' : ι → 𝒜.LocalFamily (GaugeAmbientAlgebra r s) := fun n a => g a n
  let c' : Configuration 𝒜 r s V := ⟨A', Φ'⟩
  have hchart : ConvergesChartwiseOff (l : Filter ι) M' M c S g' c' := ⟨hfam, hS, h1, h2, h3⟩
  obtain ⟨B', hsib, htr, hcfg⟩ := (Fact.out : ExistsLimitBundle) X r s V P 𝒜 B ι l M' Bn M c hP S g' c' hchart
  refine ⟨B', g', c', hchart, hsib, htr, hcfg, ?_⟩
  obtain ⟨Ω, hΩ, hcl, hext⟩ := (Fact.out : IsoExtendsOffFiniteSet) X r s V P 𝒜 S hP hS
  have hev : ∀ᶠ n in (l : Filter ι), HasSameSpinAndCocycleDefect B (Bn n) := hfam.eventually_sameSpin_isSmoothConfiguration.mono fun n h => h.1
  obtain ⟨u, hu, -⟩ := (Fact.out : NearbyBundlesGaugeIsomorphic) X r s V P 𝒜 B ι l M' Bn M c hP S g' B' hS hev hsib
    (fun a => (h3 a).eventuallyUnitaryLocally) htr Ω hΩ hcl
  filter_upwards [hev, hu] with n hn hun
  have hA := (Fact.out : IsoOverProperties) X r s V P 𝒜 (Bn n) B B' hP
  have hn' : HasSameSpinAndCocycleDefect (Bn n) B := ((Fact.out : IsoOverProperties) X r s V P 𝒜 B (Bn n) B hP).2.1 hn
  exact hext (Bn n) B' (u n) (hA.2.2.1 hn' hsib) hun

instance instFactExistsChartwiseLimitOffFinite
    [Fact GaugeLimitOffFiniteSet] [Fact ExistsLimitBundle] [Fact NearbyBundlesGaugeIsomorphic] [Fact IsoExtendsOffFiniteSet] [Fact IsoOverProperties] :
    Fact ExistsChartwiseLimitOffFinite := ⟨existsChartwiseLimitOffFinite_of_gaugeLimitOffFiniteSet⟩

end MonopoleEquations
