import MonopoleEquations.BubblingCompactness.IntegralLimitWithAtoms
open scoped ContDiff Topology
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace IntegralLimitAtoms
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {ι : Type}

theorem fieldStrengthNormSq_nonneg (D : LocalConfiguration r s V) (x : RealFourSpace) : 0 ≤ D.fieldStrengthNormSq x := by
  unfold LocalConfiguration.fieldStrengthNormSq; positivity

theorem isSmoothOn_mono {e : Frame} {U U' : Set RealFourSpace} (h : e.IsSmoothOn U) (hU' : IsOpen U')
    (hsub : U' ⊆ U) : e.IsSmoothOn U' :=
  ⟨hU', h.contDiffOn.mono hsub, fun x hx => h.isInvertible x (hsub hx)⟩

theorem tendstoSmoothLocally_mono {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {l : Filter ι}
    {U U' : Set RealFourSpace} {f : ι → RealFourSpace → W} {g : RealFourSpace → W} (h : TendstoSmoothLocally l U f g) (hU' : IsOpen U')
    (hsub : U' ⊆ U) : TendstoSmoothLocally l U' f g :=
  ⟨hU', h.contDiffOn.mono hsub, fun x hx k => h.tendsto_iteratedFDeriv x (hsub hx) k⟩

theorem tendstoSmoothLocally_const {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {l : Filter ι}
    {U : Set RealFourSpace} (hU : IsOpen U) (c : W) : TendstoSmoothLocally l U (fun _ _ => c) (fun _ => c) :=
  ⟨hU, contDiffOn_const, fun _ _ _ => ⟨1, one_pos, fun ε hε =>
    Eventually.of_forall fun _ => ⟨contDiffOn_const, fun j _ y _ => by simp [hε.le]⟩⟩⟩

theorem boundedEnergyOnBall_mono_radius {l : Filter ι} {D : ι → LocalConfiguration r s V} {z : RealFourSpace} {R R' : ℝ} {e' : Frame}
    {κ E : ℝ} (h : BoundedEnergyOnBall l D z R e' κ E) (hR' : 0 < R') (hle : R' ≤ R) :
    BoundedEnergyOnBall l D z R' e' κ E where
  radius_pos := hR'
  frame_isSmoothOn := isSmoothOn_mono h.frame_isSmoothOn isOpen_ball (ball_subset_ball hle)
  tendsto_frame := tendstoSmoothLocally_mono h.tendsto_frame isOpen_ball (ball_subset_ball hle)
  eventually_isSmooth_and_bounded := by
    filter_upwards [h.eventually_isSmooth_and_bounded] with n hn
    obtain ⟨hok, hκ, hint, hE⟩ := hn
    have sub : ball z R' ⊆ ball z R := ball_subset_ball hle
    refine ⟨⟨isSmoothOn_mono hok.frame_isSmoothOn isOpen_ball sub, hok.potential_contDiffOn.mono sub, hok.spinor_contDiffOn.mono sub⟩,
      fun y hy => hκ y (sub hy), hint.mono_set sub, le_trans ?_ hE⟩
    exact setIntegral_mono_set hint (ae_of_all _ fun y => fieldStrengthNormSq_nonneg _ y) sub.eventuallyLE

theorem exists_radius_separated_balls_subset (U : Set RealFourSpace) (hU : IsOpen U) (S : Finset RealFourSpace) (R : RealFourSpace → ℝ)
    (hS : ∀ z ∈ S, z ∈ U ∧ 0 < R z) : ∃ ρ > 0, ∀ z ∈ S, 3 * ρ ≤ R z ∧ ball z (3 * ρ) ⊆ U ∧
      ∀ w ∈ S, z ≠ w → 6 * ρ ≤ dist z w := by
  have h1 : ∀ a : ℝ, 0 < a → ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ρ ≤ a := fun a ha =>
    Eventually.filter_mono nhdsWithin_le_nhds (eventually_le_nhds ha)
  have hw : ∀ z ∈ S, ∀ w ∈ S, ∀ᶠ ρ in 𝓝[>] (0 : ℝ), z ≠ w → 6 * ρ ≤ dist z w := by
    intro z _ w _
    by_cases hzw : z = w
    · exact Eventually.of_forall fun _ h => absurd hzw h
    · filter_upwards [h1 (dist z w / 6) (by have := dist_pos.2 hzw; positivity)] with ρ hρ _
      linarith
  have hev : ∀ z ∈ S, ∀ᶠ ρ in 𝓝[>] (0 : ℝ), 3 * ρ ≤ R z ∧ ball z (3 * ρ) ⊆ U ∧
      ∀ w ∈ S, z ≠ w → 6 * ρ ≤ dist z w := by
    intro z hz
    obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 hU z (hS z hz).1
    filter_upwards [h1 (R z / 3) (by linarith [(hS z hz).2]), h1 (ε / 3) (by positivity),
      (eventually_all_finset S).2 (hw z hz)] with ρ r1 r2 r3
    exact ⟨by linarith, (ball_subset_ball (by linarith)).trans hεU, r3⟩
  obtain ⟨ρ, hρ, hρ'⟩ := (((eventually_all_finset S).2 hev).and self_mem_nhdsWithin).exists
  exact ⟨ρ, hρ', hρ⟩

end IntegralLimitAtoms

open IntegralLimitAtoms in
theorem energyMeasureFiniteAtoms_holds [Fact EnergyLossQuantizedInBall] [Fact GaugeInvariantsConverge] [Fact EquationsPassToSmoothLimit] [Fact TendstoSmoothLocallyProperties] :
    EnergyMeasureFiniteAtoms := by
  intro r s V _ _ _ P τ hP ι l D g U S e' A' Φ' he' hA' hG hS
  classical
  have hGI := (Fact.out : GaugeInvariantsConverge) r s V P τ hP ι l D g _ hG
  have hU : IsOpen U := he'.isOpen
  choose hSU R κ E hB using hS
  obtain ⟨ρ, hρ, hρS⟩ := exists_radius_separated_balls_subset U hU S (fun z => if h : z ∈ S then R z h else 1)
    (fun z hz => ⟨hSU z hz, by simp only [dif_pos hz]; exact (hB z hz).radius_pos⟩)
  have hB3 : ∀ z (hz : z ∈ S), BoundedEnergyOnBall (l : Filter ι) D z (3 * ρ) e' (κ z hz) (E z hz) :=
    fun z hz => boundedEnergyOnBall_mono_radius (hB z hz) (by positivity)
      (by have := (hρS z hz).1; simpa only [dif_pos hz] using this)
  have hsubS : ∀ z ∈ S, ball z (3 * ρ) \ {z} ⊆ U \ ↑S := by
    intro z hz y hy
    obtain ⟨hy1, hy2⟩ := hy
    refine ⟨(hρS z hz).2.1 hy1, fun hyS => ?_⟩
    have h6 := (hρS z hz).2.2 y hyS (fun h => hy2 (h ▸ rfl))
    rw [mem_ball, dist_comm] at hy1
    linarith
  have hAt : ∀ z (hz : z ∈ S), ∃ m : GaugeFactor r s → ℕ, (∀ f, f.isRight → m f = 0) ∧
      ((∀ f, m f = 0) → ∀ ε > 0, ∃ ρ' ∈ Ioo 0 (3 * ρ), ∀ᶠ n in (l : Filter ι),
        (∫ y in ball z ρ', (D n).fieldStrengthNormSq y) ≤ ε) ∧
      ∀ φ : RealFourSpace → ℝ, ContinuousOn φ (ball z (3 * ρ)) → ∀ K ⊆ ball z (3 * ρ), IsCompact K →
        (∀ y ∈ ball z (3 * ρ) \ K, φ y = 0) → ∀ f,
        Tendsto (fun n => ∫ y in ball z (3 * ρ), φ y * (factorNormSq f (selfDualFieldStrength (D n).frame (D n).potential y) *
            (D n).frame.volumeDensity y)) l (𝓝 (∫ y in ball z (3 * ρ), φ y * (factorNormSq f (selfDualFieldStrength e' A' y) * e'.volumeDensity y))) ∧
          Tendsto (fun n => ∫ y in ball z (3 * ρ), φ y * (factorNormSq f (antiSelfDualFieldStrength (D n).frame (D n).potential y) *
            (D n).frame.volumeDensity y)) l
            (𝓝 ((∫ y in ball z (3 * ρ), φ y * (factorNormSq f (antiSelfDualFieldStrength e' A' y) * e'.volumeDensity y)) +
              8 * Real.pi ^ 2 * m f * φ z)) := fun z hz =>
    (Fact.out : EnergyLossQuantizedInBall) r s V P τ hP ι l D g z (3 * ρ) e' (κ z hz) (E z hz) A' Φ' (hB3 z hz)
      (hA'.mono (hρS z hz).2.1)
      (hGI.2.2.1 _ (hsubS z hz) (isOpen_ball.sdiff isClosed_singleton))
  choose mz hmz using hAt
  let m : RealFourSpace → GaugeFactor r s → ℕ := fun z => if h : z ∈ S then mz z h else 0
  have hm : ∀ z (hz : z ∈ S), m z = mz z hz := fun z hz => dif_pos hz
  have hvol : TendstoSmoothLocally (l : Filter ι) (U \ ↑S) (fun n => (D n).frame.volumeDensity) e'.volumeDensity :=
    ((Fact.out : EquationsPassToSmoothLimit) r s V P τ hP ι l (fun n => (⟨U \ ↑S, (D n).frame, 0, 0⟩ : LocalConfiguration r s V))
      ⟨U \ ↑S, e', 0, 0⟩ hG.frame_isSmoothOn hG.tendsto_frame (tendstoSmoothLocally_const hG.tendsto_frame.isOpen 0)
      (tendstoSmoothLocally_const hG.tendsto_frame.isOpen 0)).2.2.2.2.2.1
  have hreg : ∀ (a : ι → RealFourSpace → ℝ) (α : RealFourSpace → ℝ), TendstoSmoothLocally (l : Filter ι) (U \ ↑S) a α →
      ∀ K ⊆ U \ ↑S, IsCompact K →
      TendstoUniformlyOn (fun n y => a n y * (D n).frame.volumeDensity y) (fun y => α y * e'.volumeDensity y)
        (l : Filter ι) K ∧
      ∀ᶠ n in (l : Filter ι), ∃ O, IsOpen O ∧ K ⊆ O ∧
        ContinuousOn (fun y => a n y * (D n).frame.volumeDensity y) O := by
    intro a α ha K hK hKc
    have c1 := (((Fact.out : TendstoSmoothLocallyProperties) ι RealFourSpace ℝ (U \ ↑S) a α).1 l ha).2.2.2.1 K hK hKc
    have c2 := (((Fact.out : TendstoSmoothLocallyProperties) ι RealFourSpace ℝ (U \ ↑S) _ _).1 l hvol).2.2.2.1 K hK hKc
    refine ⟨tendstoUniformlyOn_mul hKc (ha.contDiffOn.continuousOn.mono hK) (hvol.contDiffOn.continuousOn.mono hK)
      c1.1 c2.1, ?_⟩
    filter_upwards [c1.2, c2.2] with n h1 h2
    obtain ⟨O1, o1, k1, s1⟩ := h1
    obtain ⟨O2, o2, k2, s2⟩ := h2
    exact ⟨O1 ∩ O2, o1.inter o2, subset_inter k1 k2,
      (s1.continuousOn.mono inter_subset_left).mul (s2.continuousOn.mono inter_subset_right)⟩
  refine ⟨m, ?_, ?_, ?_⟩
  · intro z f hf
    by_cases h : z ∈ S
    · rw [hm z h]; exact (hmz z h).1 f hf
    · simp [m, h]
  · intro z hz hm0 hconc
    have hm' : ∀ f, mz z hz f = 0 := fun f => by rw [← hm z hz, hm0]; rfl
    obtain ⟨_, ε, hε, hev⟩ := hconc
    obtain ⟨ρ0, ⟨hρ0, hρ0R⟩, hsmall⟩ := (hmz z hz).2.1 hm' (ε / 2) (by positivity)
    obtain ⟨ρ1, hρ1, hρ1'⟩ := (hev.and (Ioo_mem_nhdsGT hρ0)).exists
    obtain ⟨n, h1, h2, h3⟩ := (hρ1.and (hsmall.and (hB3 z hz).eventually_isSmooth_and_bounded)).exists
    obtain ⟨_, _, hint, _⟩ := h3
    have h1' : ε < ∫ y in ball z ρ1, (D n).fieldStrengthNormSq y := h1
    have hmono : (∫ y in ball z ρ1, (D n).fieldStrengthNormSq y) ≤ ∫ y in ball z ρ0, (D n).fieldStrengthNormSq y :=
      setIntegral_mono_set (hint.mono_set (ball_subset_ball hρ0R.le))
        (ae_of_all _ fun y => fieldStrengthNormSq_nonneg _ y) (ball_subset_ball hρ1'.2.le).eventuallyLE
    linarith
  · intro φ hφ hφc hφU f
    have hsF := hGI.2.2.2.2.2.1 f
    have hsep := fun z hz => (hρS z hz).2.2
    have hSU3 := fun z hz => (hρS z hz).2.1
    constructor
    · have := tendsto_integral_mul_add_sum_atoms l hU S hρ hSU3 hsep
        (fun n y => factorNormSq f (selfDualFieldStrength (D n).frame (D n).potential y) * (D n).frame.volumeDensity y)
        (fun y => factorNormSq f (selfDualFieldStrength e' A' y) * e'.volumeDensity y) (fun _ => 0)
        ((continuousOn_factorNormSq_selfDualFieldStrength f he' hA').mul (continuousOn_volumeDensity he'))
        (fun z hz => by
          filter_upwards [(hB3 z hz).eventually_isSmooth_and_bounded] with n hn
          exact (continuousOn_factorNormSq_selfDualFieldStrength f hn.1.frame_isSmoothOn hn.1.potential_contDiffOn).mul (continuousOn_volumeDensity hn.1.frame_isSmoothOn))
        (fun z hz φ' hφ' K hK hKc h0 => by
          simp only [zero_mul, add_zero]; exact ((hmz z hz).2.2 φ' hφ' K hK hKc h0 f).1)
        (hreg _ _ hsF.1) φ hφ hφc hφU
      simp only [zero_mul, Finset.sum_const_zero, add_zero] at this
      exact this
    · exact tendsto_integral_mul_add_sum_atoms l hU S hρ hSU3 hsep
        (fun n y => factorNormSq f (antiSelfDualFieldStrength (D n).frame (D n).potential y) * (D n).frame.volumeDensity y)
        (fun y => factorNormSq f (antiSelfDualFieldStrength e' A' y) * e'.volumeDensity y) (fun z => 8 * Real.pi ^ 2 * (m z f : ℝ))
        ((continuousOn_factorNormSq_antiSelfDualFieldStrength f he' hA').mul (continuousOn_volumeDensity he'))
        (fun z hz => by
          filter_upwards [(hB3 z hz).eventually_isSmooth_and_bounded] with n hn
          exact (continuousOn_factorNormSq_antiSelfDualFieldStrength f hn.1.frame_isSmoothOn hn.1.potential_contDiffOn).mul (continuousOn_volumeDensity hn.1.frame_isSmoothOn))
        (fun z hz φ' hφ' K hK hKc h0 => by
          simp only [hm z hz]; exact ((hmz z hz).2.2 φ' hφ' K hK hKc h0 f).2)
        (hreg _ _ hsF.2) φ hφ hφc hφU

instance instFactEnergyAtomsAtFiniteSet
    [Fact EnergyLossQuantizedInBall] [Fact GaugeInvariantsConverge] [Fact EquationsPassToSmoothLimit] [Fact TendstoSmoothLocallyProperties] : Fact EnergyMeasureFiniteAtoms :=
  ⟨energyMeasureFiniteAtoms_holds⟩

end MonopoleEquations
