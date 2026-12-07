import MonopoleEquations.ThinTubeGluing.NearbyModelGaugeEquivalence
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open Filter Set Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations DeckPeriodicTubeSolutions
namespace OpenBoxGaugeCover

theorem tube_mono {J J' : ℝ} (h : J ≤ J') : tube J ⊆ tube J' := fun _ hx => lt_of_lt_of_le hx h

theorem isGaugeNearModel_of_le {J J' r : ℝ} {c : RealFourSpace → FieldSpace} {z : ℂ → FieldSpace} (h : J ≤ J') (hc : IsGaugeNearModel J' r c z) :
    IsGaugeNearModel J r c z := by
  obtain ⟨g, hg, r', hr', hb⟩ := hc
  exact ⟨g, isSmoothUnitaryOn_mono hg (tube_mono h), r', hr', fun x hx =>
    hb x ⟨hx.1, hx.2.1, hx.2.2.trans (by linarith)⟩⟩

theorem isGaugeNearModel_mono {J r r' : ℝ} {c : RealFourSpace → FieldSpace} {z : ℂ → FieldSpace} (h : r ≤ r') (hc : IsGaugeNearModel J r c z) :
    IsGaugeNearModel J r' c z := by
  obtain ⟨g, hg, r'', hr'', hb⟩ := hc
  exact ⟨g, hg, r'', hr''.trans_le h, hb⟩

end OpenBoxGaugeCover
open OpenBoxGaugeCover

theorem modelSolutionsSeparated [Fact GaugeTransformLimitRegularity] [Fact StabilizerInIneffectiveKernel] [Fact DeformationOperatorCalculus] [Fact PlaneLiftCompatibility] [Fact CoverCoordinateDeckProperties] : ModelSolutionsSeparated := by
  obtain ⟨δ, hδ, hS⟩ := (Fact.out : StabilizerInIneffectiveKernel)
  refine ⟨δ, hδ, ?_⟩
  intro I _ z hz hinj hu
  have hpair : ∀ p : I × I, ∀ᶠ J in atTop, ∃ r > 0, ∀ c : RealFourSpace → FieldSpace, ContDiffOn ℝ ∞ c (tube J) →
      IsGaugeNearModel J r c (z p.1) → IsGaugeNearModel J r c (z p.2) → p.1 = p.2 := by
    rintro ⟨i, j⟩
    by_cases hij : i = j
    · exact Eventually.of_forall fun J => ⟨1, one_pos, fun _ _ _ _ => hij⟩
    by_contra hcon
    rw [Filter.not_eventually, frequently_atTop] at hcon
    have hbad : ∀ n : ℕ, ∃ c : RealFourSpace → FieldSpace, ContDiffOn ℝ ∞ c (tube n) ∧
        IsGaugeNearModel n (1 / ((n : ℝ) + 1)) c (z i) ∧ IsGaugeNearModel n (1 / ((n : ℝ) + 1)) c (z j) := by
      intro n
      obtain ⟨J, hJ, hnot⟩ := hcon n
      push_neg at hnot
      obtain ⟨c, hc, h1, h2, -⟩ := hnot (1 / ((n : ℝ) + 1)) (by positivity)
      exact ⟨c, hc.mono (tube_mono hJ), isGaugeNearModel_of_le hJ h1, isGaugeNearModel_of_le hJ h2⟩
    choose c hc hci hcj using hbad
    have hG : ∀ n : ℕ, ∃ G, IsSmoothUnitaryOn G (tube n) ∧ ∀ x ∈ box 1 ((n : ℝ) - 1),
        ‖fieldGaugeTransform branchedCoverMetric.orthonormalFrame G (pullback (z i)) x - pullback (z j) x‖ ≤ 2 / ((n : ℝ) + 1) := by
      intro n
      obtain ⟨G, hGU, hb⟩ := exists_isSmoothUnitaryOn_norm_sub_le (hc n) (hci n) (hcj n)
      exact ⟨G, hGU, fun x hx => (hb x hx).trans (le_of_eq (by ring))⟩
    choose G hGU hGb using hG
    obtain ⟨u, hu'⟩ := hu j
    exact false_of_not_gaugeEquivalent_of_norm_le hS (hz i) (hz j) (fun h => hij (hinj i j h)) hu' G hGU hGb
  obtain ⟨J₀, hJ₀⟩ := eventually_atTop.1 (Filter.eventually_all.2 hpair)
  refine ⟨J₀, fun J hJ => ?_⟩
  have hev : ∀ p : I × I, ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ c : RealFourSpace → FieldSpace, ContDiffOn ℝ ∞ c (tube J) →
      IsGaugeNearModel J r c (z p.1) → IsGaugeNearModel J r c (z p.2) → p.1 = p.2 := by
    intro p
    obtain ⟨r, hr, hq⟩ := hJ₀ J hJ p
    filter_upwards [Ioo_mem_nhdsGT hr] with r' hr' c hc h1 h2
    exact hq c hc (isGaugeNearModel_mono hr'.2.le h1) (isGaugeNearModel_mono hr'.2.le h2)
  obtain ⟨r, hq, hr⟩ := ((Filter.eventually_all.2 hev).and self_mem_nhdsWithin).exists
  exact ⟨r, hr, fun c i j hc h1 h2 => hq (i, j) c hc h1 h2⟩

instance instFactModelSolutionsSeparated
    [Fact GaugeTransformLimitRegularity] [Fact StabilizerInIneffectiveKernel] [Fact DeformationOperatorCalculus] [Fact PlaneLiftCompatibility] [Fact CoverCoordinateDeckProperties] : Fact ModelSolutionsSeparated :=
  ⟨modelSolutionsSeparated⟩

end MonopoleEquations
