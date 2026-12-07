import MonopoleEquations.NeckSplicingLimits.RescaledEnergyDecay
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace BubbleEnergyQuantization
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem ball_subset_ball_zero_norm_add (w : RealFourSpace) {ρ R : ℝ} (h : ρ ≤ R) : ball w ρ ⊆ ball (0 : RealFourSpace) (‖w‖ + R) :=
  ball_subset_ball' (by rw [dist_zero_right]; linarith)

theorem exists_rescaled_limit_energy_quantized [Fact ConcentrationEnergyLowerBound] [Fact ConcentrationSetLocallyFinite] [Fact AntiSelfDualPunctureBound] [Fact NeckDecayUnderJetControl] [Fact AnnulusIntegralSmall]
    [Fact BubbleLimitWithEnergyAtoms] [Fact CoordinatePotentialComparison] [Fact TendstoSmoothLocallyProperties] [FiniteDimensional ℝ V] {P : QuaternionicRepresentation r s V}
    (τ : GaugeFactor r s → ℝ) (hP : P.IsQuaternionicUnitary) {ι : Type} {l : Ultrafilter ι} {C : ℕ → ℝ → ℝ} {K : ℕ → ℝ}
    {e : ι → Frame} {A : ι → GaugePotential r s} {j : ι → ℕ → RealFourSpace → ℝ} {x₀ : RealFourSpace} {R₀ : ℝ} {e' : Frame}
    (hL : ControlledFamilyOnBall (l : Filter ι) C K e A j x₀ R₀ e') {z : ι → RealFourSpace} {lam : ι → ℝ} {pq : ℍ × ℍ}
    (hS : IsBlowUpSequenceAt (l : Filter ι) z lam pq x₀)
    (D : ι → LocalConfiguration r s V) (hD : ∀ n, D n = blowUpConfiguration (e n) (A n) (ball x₀ R₀) (z n) (lam n) pq)
    (j' : ι → ℕ → RealFourSpace → ℝ)
    (hj' : ∀ n k y, j' n k y = lam n ^ (2 * k + 4) * j n k (rescalingMap (e n) (z n) (lam n) pq y))
    (hsmooth : EventuallySmoothLocally (l : Filter ι) D univ) (hBF : JetDensityFamily C (l : Filter ι) (fun n => (D n).frame) j' univ Frame.flat)
    (E : ℝ) (hE : ∀ R ε : ℝ, 0 < ε → ∀ᶠ n in (l : Filter ι), IntegrableOn (j' n 0) (ball 0 R) ∧
      (∫ y in ball (0 : RealFourSpace) R, j' n 0 y) ≤ E ∧ (∫ y in ball (0 : RealFourSpace) R, (j' n 0 y - (D n).fieldStrengthNormSq y)) ≤ ε ∧
      ContinuousOn (D n).fieldStrengthNormSq (ball 0 R) ∧ FrameBoundedOn (D n).frame (ball 0 R) 2 2 ∧ ∀ y ∈ ball (0 : RealFourSpace) R,
        ‖selfDualFieldStrength (D n).frame (D n).potential y‖ ≤ ε ∧ (∀ k, (D n).jetNormSq P k y ≤ j' n k y) ∧ (D n).fieldStrengthNormSq y ≤ j' n 0 y ∧
        antiSelfDualEnergyDensity (D n).frame (D n).potential y = lam n ^ 4 * antiSelfDualEnergyDensity (e n) (A n) (rescalingMap (e n) (z n) (lam n) pq y)) :
    ∃ (g : ι → RealFourSpace → GaugeAmbientAlgebra r s) (v : TwoChartConnection r s) (S : Finset RealFourSpace) (N : RealFourSpace → ℕ) (μ : ℕ), v.IsSmoothAntiSelfDual ∧
      TendstoRescaledPotentialAwayFrom (l : Filter ι) e A z lam pq g ↑S v.potential ∧ RescaledWeightedBoundedAwayFrom (l : Filter ι) e j z lam pq ↑S ∧
      v.energy = 8 * Real.pi ^ 2 * μ ∧ (∀ w ∈ S, 0 < N w) ∧
      TendstoDensityAddAtoms (l : Filter ι) (fun n y => lam n ^ 4 * antiSelfDualEnergyDensity (e n) (A n) (rescalingMap (e n) (z n) (lam n) pq y)) v.energyDensity S
        fun w => 8 * Real.pi ^ 2 * N w := by
  have hR0 : 0 < R₀ := hL.radius_pos_and_le_one.1
  obtain ⟨hShr, -, -, hmaps, -⟩ := (Fact.out : CoordinatePotentialComparison).2 r s V P τ hP ι l (ball x₀ R₀) e e' A z lam pq x₀
    hL.smoothOn_limitFrame (mem_ball_self hR0) hL.tendstoSmoothLocally_frames (hL.eventually_controlled.mono fun n h => h.contDiffOn) hS
  have hnn : ∀ R, ∀ᶠ n in (l : Filter ι), ∀ y ∈ ball (0 : RealFourSpace) R, 0 ≤ j' n 0 y := by
    intro R
    filter_upwards [hmaps R₀ hR0 R, hL.eventually_controlled] with n hm hc y hy
    rw [hj']
    exact mul_nonneg (pow_nonneg (hS.scale_pos n).le _) ((hc.jetDensityInequalities 0).nonneg 0 _ (hm.2 hy))
  set S0 := concentrationSet (l : Filter ι) (fun n => j' n 0) univ with hS0
  obtain ⟨εc, -, hCU⟩ := (Fact.out : ConcentrationEnergyLowerBound) 2 C
  have hfin : S0.Finite := by
    refine (hCU ι l (fun n => (D n).frame) j' univ Frame.flat hBF ?_).2 ⟨E, ?_⟩
    · intro x _
      refine ⟨1, one_pos, ?_⟩
      filter_upwards [hE (‖x‖ + 1) 1 one_pos] with n hn
      obtain ⟨-, -, -, -, hfb, -⟩ := hn
      intro y hy
      exact hfb y (ball_subset_ball_zero_norm_add x le_rfl hy)
    · intro Q _ hQ
      obtain ⟨R, hR⟩ := hQ.isBounded.subset_ball (0 : RealFourSpace)
      filter_upwards [hE R 1 one_pos, hnn R] with n hn hnn'
      obtain ⟨hint, hle, -⟩ := hn
      calc (∫ y in Q, j' n 0 y) ≤ ∫ y in ball (0 : RealFourSpace) R, j' n 0 y :=
            setIntegral_mono_set hint ((ae_restrict_iff' measurableSet_ball).2 (ae_of_all _ hnn'))
              hR.eventuallyLE
        _ ≤ E := hle
  have hCS := (Fact.out : ConcentrationSetLocallyFinite) ι l C (fun n => (D n).frame) j' univ Frame.flat hBF
  have hjd : ∀ R, ∀ᶠ n in (l : Filter ι), ∀ y ∈ ball (0 : RealFourSpace) R, ∀ k, (D n).jetNormSq P k y ≤ j' n k y :=
    fun R => (hE R 1 one_pos).mono fun n hn y hy => (hn.2.2.2.2.2 y hy).2.1
  have hΦ : ∀ n, (D n).spinor = 0 := fun n => by rw [hD]; rfl
  have hJet : EventuallyJetBoundedLocally P (l : Filter ι) D S0ᶜ := by
    refine jetLocallyBounded_of_le_locallyBounded P (jj := j') hΦ fun x hx => ?_
    obtain ⟨ρ, hρ, hM⟩ := hCS.2.2 x ⟨mem_univ _, hx⟩
    exact ⟨ρ, hρ, hM, (hjd (‖x‖ + ρ)).mono fun n hn y hy => hn y (ball_subset_ball_zero_norm_add x le_rfl hy)⟩
  have hSC : ∀ U' : Set RealFourSpace, IsOpen U' → TendstoSmoothLocally (l : Filter ι) U' (fun n => (D n).frame) Frame.flat :=
    fun U' hU' => (((Fact.out : TendstoSmoothLocallyProperties) ι RealFourSpace (RealFourSpace →L[ℝ] RealFourSpace) univ (fun n => (D n).frame)
      Frame.flat).1 l hBF.frame_tendstoSmoothLocally).2.2.2.2 U' (subset_univ _) hU'
  have hPJ : EventuallyJetBoundedPunctured P (l : Filter ι) D S0 := by
    intro w hw
    obtain ⟨ρi, hρi, -, hiso⟩ := hCS.1 w (mem_univ _)
    obtain ⟨R₁, hR₁, δ, hδ, M, hpb⟩ :=
      exists_rescaled_energy_le_mul_norm_sub_rpow hR0 hL.eventually_controlled hS.scale_pos hS.tendsto_scale_zero hS.tendsto_center hShr.tendsto_linearPart hShr.isInvertible_limitLinearPart w
    have hR : 0 < min ρi R₁ := lt_min hρi hR₁
    have hsubc : ball w (min ρi R₁) \ {w} ⊆ S0ᶜ := fun y hy hyS =>
      hy.2 (hiso ⟨ball_subset_ball (min_le_left _ _) hy.1, hyS⟩)
    refine (Fact.out : AntiSelfDualPunctureBound) r s V P τ hP ι l D w (min ρi R₁) δ (|M|) hR hδ hΦ
      (fun y _ => hsmooth y (mem_univ _)) (hSC _ (isOpen_ball.sdiff isClosed_singleton))
      (fun y hy => hJet y (hsubc hy)) ?_ w (mem_singleton w)
    intro y hy
    have hyR : y ∈ ball (0 : RealFourSpace) (‖w‖ + min ρi R₁) := ball_subset_ball_zero_norm_add w le_rfl hy.1
    refine ⟨tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun n => ha.trans_le (norm_nonneg _),
      fun a ha => ?_⟩, ?_⟩
    · filter_upwards [hE (‖w‖ + min ρi R₁) (a / 2) (by positivity)] with n hn
      exact ((hn.2.2.2.2.2 y hyR).1).trans_lt (by linarith)
    · filter_upwards [hE (‖w‖ + min ρi R₁) 1 one_pos,
        hpb y ⟨ball_subset_ball (min_le_right _ _) hy.1, hy.2⟩] with n hn hb
      have h1 := (hn.2.2.2.2.2 y hyR).2.2.1
      rw [hj'] at h1
      calc (D n).fieldStrengthNormSq y ≤ _ := h1
        _ = lam n ^ 4 * j n 0 (z n + lam n • frameLeftRightMulConj (e n) (z n) pq y) := rfl
        _ ≤ M * ‖y - w‖ ^ (δ - 4) := hb
        _ ≤ |M| * ‖y - w‖ ^ (δ - 4) := mul_le_mul_of_nonneg_right (le_abs_self M) (by positivity)
  have hbd : ∀ R ε : ℝ, 0 < ε → ∀ᶠ n in (l : Filter ι),
      (∀ y ∈ ball (0 : RealFourSpace) R, ‖selfDualFieldStrength (D n).frame (D n).potential y‖ ≤ ε) ∧ (∫ y in ball (0 : RealFourSpace) R, (D n).fieldStrengthNormSq y) ≤ E := by
    intro R ε hε
    filter_upwards [hE R ε hε] with n hn
    obtain ⟨hint, hle, -, -, -, hpt⟩ := hn
    refine ⟨fun y hy => (hpt y hy).1, ?_⟩
    calc (∫ y in ball (0 : RealFourSpace) R, (D n).fieldStrengthNormSq y) ≤ ∫ y in ball (0 : RealFourSpace) R, j' n 0 y :=
          integral_mono_of_nonneg (ae_of_all _ fun y => fieldStrengthNormSq_nonneg _ y) hint
            ((ae_restrict_iff' measurableSet_ball).2 (ae_of_all _ fun y hy => (hpt y hy).2.2.1))
      _ ≤ E := hle
  obtain ⟨v, u, Φ', m, μ, hv, -, hG, -, -, hmass, hm0, hmeas⟩ := (Fact.out : BubbleLimitWithEnergyAtoms) r s V P τ hP ι l D
    hfin.toFinset E hsmooth hBF.frame_tendstoSmoothLocally (by rw [hfin.coe_toFinset]; exact hJet)
    (by rw [hfin.coe_toFinset]; exact hPJ) hbd
  have hconcF : ∀ w ∈ S0, w ∈ concentrationSet (l : Filter ι) (fun n => (D n).fieldStrengthNormSq) univ := by
    intro w hw
    obtain ⟨-, ε₀, hε₀, hev⟩ := hw
    refine ⟨mem_univ _, ε₀ / 2, by positivity, ?_⟩
    have h1 : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ρ < 1 := nhdsWithin_le_nhds (Iio_mem_nhds one_pos)
    filter_upwards [hev, h1] with ρ hρ hρ1
    filter_upwards [hρ, hE (‖w‖ + 1) (ε₀ / 2) (by positivity)] with n hn hEn
    obtain ⟨hint, -, hdiff, hcont, -, hpt⟩ := hEn
    have hsub : ball w ρ ⊆ ball (0 : RealFourSpace) (‖w‖ + 1) := ball_subset_ball_zero_norm_add w hρ1.le
    have hFi : IntegrableOn (D n).fieldStrengthNormSq (ball (0 : RealFourSpace) (‖w‖ + 1)) :=
      Integrable.mono' hint (hcont.aestronglyMeasurable measurableSet_ball)
        ((ae_restrict_iff' measurableSet_ball).2 (ae_of_all _ fun y hy => by
          rw [Real.norm_eq_abs, abs_of_nonneg (fieldStrengthNormSq_nonneg _ y)]; exact (hpt y hy).2.2.1))
    have hdi : IntegrableOn (fun y => j' n 0 y - (D n).fieldStrengthNormSq y) (ball (0 : RealFourSpace) (‖w‖ + 1)) := hint.sub hFi
    have h2 : (∫ y in ball w ρ, (j' n 0 y - (D n).fieldStrengthNormSq y)) ≤
        ∫ y in ball (0 : RealFourSpace) (‖w‖ + 1), (j' n 0 y - (D n).fieldStrengthNormSq y) :=
      setIntegral_mono_set hdi ((ae_restrict_iff' measurableSet_ball).2
        (ae_of_all _ fun y hy => sub_nonneg.2 (hpt y hy).2.2.1)) hsub.eventuallyLE
    have h3 : (∫ y in ball w ρ, (j' n 0 y - (D n).fieldStrengthNormSq y)) =
        (∫ y in ball w ρ, j' n 0 y) - ∫ y in ball w ρ, (D n).fieldStrengthNormSq y :=
      integral_sub (hint.mono_set hsub) (hFi.mono_set hsub)
    linarith
  refine ⟨u, v, hfin.toFinset, fun w => ∑ f, m w f, ∑ f, μ f, hv, ⟨hG.eventuallyUnitaryLocally, ?_⟩, ?_, ?_, ?_, ?_⟩
  · have hA := hG.tendsto_potential
    have : (fun n => ((D n).applyGaugeTransform P (u n)).potential) = fun n =>
        gaugeTransform (rescaledFrame (e n) (z n) (lam n) pq) (u n) (rescaledPotential (e n) (A n) (z n) (lam n) pq) :=
      funext fun n => by rw [hD]; rfl
    rw [this] at hA
    exact hA
  · intro y hy
    rw [hfin.coe_toFinset] at hy
    obtain ⟨ρ, hρ, hM⟩ := hCS.2.2 y ⟨mem_univ _, hy⟩
    refine ⟨ρ, hρ, fun k => ?_⟩
    obtain ⟨M, hM⟩ := hM k
    exact ⟨M, hM.mono fun n hn y' hy' => by rw [← hj']; exact hn y' hy'⟩
  · rw [hmass]; push_cast; ring
  · intro w hw
    have hw' := hfin.mem_toFinset.1 hw
    by_contra h
    have h0 : ∑ f, m w f = 0 := Nat.eq_zero_of_not_pos h
    have hmw : m w = 0 := funext fun f => Finset.sum_eq_zero_iff.1 h0 f (Finset.mem_univ f)
    exact hm0 w hw hmw (hconcF w hw')
  · intro φ hφ hφc
    obtain ⟨R, hR⟩ := hφc.isCompact.isBounded.subset_ball (0 : RealFourSpace)
    have h := hmeas φ hφ hφc
    have hlim : ((∫ y, φ y * v.energyDensity y) + ∑ z ∈ hfin.toFinset, (8 * Real.pi ^ 2 * ∑ f, (m z f : ℝ)) * φ z) =
        (∫ y, φ y * v.energyDensity y) + ∑ w ∈ hfin.toFinset, 8 * Real.pi ^ 2 * ((∑ f, m w f : ℕ) : ℝ) * φ w := by
      push_cast; rfl
    rw [hlim] at h
    refine h.congr' ?_
    filter_upwards [hE R 1 one_pos] with n hn
    congr 1
    funext y
    by_cases hy : y ∈ ball (0 : RealFourSpace) R
    · rw [(hn.2.2.2.2.2 y hy).2.2.2]
    · have : φ y = 0 := by
        by_contra h'
        exact hy (hR (subset_tsupport φ h'))
      simp [this]

end BubbleEnergyQuantization
end MonopoleEquations
