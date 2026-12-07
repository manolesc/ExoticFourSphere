import MonopoleEquations.BubblingCompactness.TopologicalChargeNearInteger
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace EnergyAtomQuantization

variable {r s : ℕ}

theorem exists_atom_tendsto_integral_factorNormSq [Fact LimitMeasureSingleAtom] [Fact GaugeInvariantsConverge] [Fact PuncturedBallCharacteristicIntegralNearInteger] [Fact FieldStrengthPullbackNaturality] [Fact EquationsPassToSmoothLimit]
    [Fact TendstoSmoothLocallyProperties] [Fact TopologicalChargeDensityFormulas] {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (P : QuaternionicRepresentation r s V) (τ : GaugeFactor r s → ℝ) (hP : P.IsQuaternionicUnitary) {ι : Type}
    (l : Ultrafilter ι) (D : ι → LocalConfiguration r s V) (g : ι → RealFourSpace → GaugeAmbientAlgebra r s) (z : RealFourSpace) (R : ℝ) (e' : Frame)
    (κ E : ℝ) (A' : GaugePotential r s) (Φ' : RealFourSpace → V) (hB : BoundedEnergyOnBall (l : Filter ι) D z R e' κ E)
    (hA' : ContDiffOn ℝ ∞ A' (ball z R)) (hG : ConvergesAfterGauge P l D g ⟨ball z R \ {z}, e', A', Φ'⟩)
    (f : GaugeFactor r s) :
    ∃ (k : ℕ) (mM : ℝ), (f.isRight → k = 0) ∧ mM = 8 * Real.pi ^ 2 * k ∧
    (∀ ρ ∈ Ioo 0 R, Tendsto (fun n => ∫ y in ball z ρ, factorNormSq f (selfDualFieldStrength (D n).frame (D n).potential y) * (D n).frame.volumeDensity y)
      (l : Filter ι) (𝓝 (∫ y in ball z ρ, factorNormSq f (selfDualFieldStrength e' A' y) * e'.volumeDensity y))) ∧
    (∀ ρ ∈ Ioo 0 R, Tendsto (fun n => ∫ y in ball z ρ, factorNormSq f (antiSelfDualFieldStrength (D n).frame (D n).potential y) * (D n).frame.volumeDensity y)
      (l : Filter ι) (𝓝 ((∫ y in ball z ρ, factorNormSq f (antiSelfDualFieldStrength e' A' y) * e'.volumeDensity y) + mM))) ∧
    (∀ φ : RealFourSpace → ℝ, ContinuousOn φ (ball z R) → ∀ K ⊆ ball z R, IsCompact K →
      (∀ y ∈ ball z R \ K, φ y = 0) →
      Tendsto (fun n => ∫ y in ball z R, φ y * (factorNormSq f (selfDualFieldStrength (D n).frame (D n).potential y) * (D n).frame.volumeDensity y))
        (l : Filter ι) (𝓝 (∫ y in ball z R, φ y * (factorNormSq f (selfDualFieldStrength e' A' y) * e'.volumeDensity y))) ∧
      Tendsto (fun n => ∫ y in ball z R, φ y * (factorNormSq f (antiSelfDualFieldStrength (D n).frame (D n).potential y) * (D n).frame.volumeDensity y))
        (l : Filter ι) (𝓝 ((∫ y in ball z R, φ y * (factorNormSq f (antiSelfDualFieldStrength e' A' y) * e'.volumeDensity y)) + mM * φ z))) := by
  have hR := hB.radius_pos
  have he' := hB.frame_isSmoothOn
  obtain ⟨hvol, hco⟩ := tendstoSmoothLocally_volumeDensity_and_coframe P hP l (ball z R) (fun n => (D n).frame) e' he' hB.tendsto_frame
  have GI := (Fact.out : GaugeInvariantsConverge) r s V P τ hP ι l D g _ hG
  have hfac := GI.2.2.2.2.2.1
  have hok := hB.eventually_isSmooth_and_bounded
  have hnP : ∀ᶠ n in (l : Filter ι), ContinuousOn (fun y => factorNormSq f (selfDualFieldStrength (D n).frame (D n).potential y)) (ball z R) ∧
      ContinuousOn (D n).frame.volumeDensity (ball z R) ∧ (∀ y ∈ ball z R, 0 ≤ factorNormSq f (selfDualFieldStrength (D n).frame (D n).potential y) ∧
        factorNormSq f (selfDualFieldStrength (D n).frame (D n).potential y) ≤ (D n).fieldStrengthNormSq y) ∧ IntegrableOn (D n).fieldStrengthNormSq (ball z R) ∧
      (∫ y in ball z R, (D n).fieldStrengthNormSq y) ≤ E := by
    filter_upwards [hok] with n hn
    obtain ⟨hn1, -, hn3, hn4⟩ := hn
    have hen : (D n).frame.IsSmoothOn (ball z R) := hn1.frame_isSmoothOn
    have hAn : ContDiffOn ℝ ∞ (D n).potential (ball z R) := hn1.potential_contDiffOn
    exact ⟨continuousOn_factorNormSq_selfDualFieldStrength f hen hAn, continuousOn_volumeDensity hen, fun y _ => ⟨factorNormSq_nonneg _ _, factorNormSq_selfDualFieldStrength_le f _ _ y⟩,
      hn3, hn4⟩
  have hnM : ∀ᶠ n in (l : Filter ι), ContinuousOn (fun y => factorNormSq f (antiSelfDualFieldStrength (D n).frame (D n).potential y)) (ball z R) ∧
      ContinuousOn (D n).frame.volumeDensity (ball z R) ∧ (∀ y ∈ ball z R, 0 ≤ factorNormSq f (antiSelfDualFieldStrength (D n).frame (D n).potential y) ∧
        factorNormSq f (antiSelfDualFieldStrength (D n).frame (D n).potential y) ≤ (D n).fieldStrengthNormSq y) ∧ IntegrableOn (D n).fieldStrengthNormSq (ball z R) ∧
      (∫ y in ball z R, (D n).fieldStrengthNormSq y) ≤ E := by
    filter_upwards [hok] with n hn
    obtain ⟨hn1, -, hn3, hn4⟩ := hn
    have hen : (D n).frame.IsSmoothOn (ball z R) := hn1.frame_isSmoothOn
    have hAn : ContDiffOn ℝ ∞ (D n).potential (ball z R) := hn1.potential_contDiffOn
    exact ⟨continuousOn_factorNormSq_antiSelfDualFieldStrength f hen hAn, continuousOn_volumeDensity hen, fun y _ => ⟨factorNormSq_nonneg _ _, factorNormSq_antiSelfDualFieldStrength_le f _ _ y⟩,
      hn3, hn4⟩
  have hcP' := continuousOn_factorNormSq_selfDualFieldStrength f he' hA'
  have hcM' := continuousOn_factorNormSq_antiSelfDualFieldStrength f he' hA'
  have hv' := continuousOn_volumeDensity he'
  obtain ⟨mP, hP1, hselfAtom⟩ := exists_atom_tendsto_integral_mul l hR (fun n y => factorNormSq f (selfDualFieldStrength (D n).frame (D n).potential y))
    (fun n => (D n).fieldStrengthNormSq) (fun n => (D n).frame.volumeDensity) (fun y => factorNormSq f (selfDualFieldStrength e' A' y)) e'.volumeDensity E hcP' hv'
    (hfac f).1 hvol hnP
  obtain ⟨mM, hM1, hantiAtom⟩ := exists_atom_tendsto_integral_mul l hR (fun n y => factorNormSq f (antiSelfDualFieldStrength (D n).frame (D n).potential y))
    (fun n => (D n).fieldStrengthNormSq) (fun n => (D n).frame.volumeDensity) (fun y => factorNormSq f (antiSelfDualFieldStrength e' A' y)) e'.volumeDensity E hcM' hv'
    (hfac f).2 hvol hnM
  have hρ0 : 0 < R / 2 := by positivity
  have hK0 : IsCompact (closedBall z (R / 2)) := isCompact_closedBall z (R / 2)
  have hK0U : closedBall z (R / 2) ⊆ ball z R := closedBall_subset_ball (by linarith)
  obtain ⟨Cv, hCv0, hCv⟩ := exists_abs_le_of_continuousOn_isCompact hK0 (hv'.mono hK0U)
  obtain ⟨CwP, hCwP0, hCwP⟩ := exists_abs_le_of_continuousOn_isCompact hK0 (hcP'.mono hK0U)
  obtain ⟨CwM, hCwM0, hCwM⟩ := exists_abs_le_of_continuousOn_isCompact hK0 (hcM'.mono hK0U)
  obtain ⟨Cc, hCc⟩ := hK0.exists_bound_of_continuousOn ((continuousOn_coframe he').mono hK0U)
  have hCc0 : 0 ≤ Cc := (norm_nonneg _).trans (hCc z (mem_closedBall_self hρ0.le))
  choose CP hCP0 hCP using fun f' : GaugeFactor r s => exists_abs_le_of_continuousOn_isCompact hK0 ((continuousOn_factorNormSq_selfDualFieldStrength f' he' hA').mono hK0U)
  choose CM hCM0 hCM using fun f' : GaugeFactor r s => exists_abs_le_of_continuousOn_isCompact hK0 ((continuousOn_factorNormSq_antiSelfDualFieldStrength f' he' hA').mono hK0U)
  set M := ∑ f', (CP f' + 1 + (CM f' + 1)) with hMdef
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun f' _ => by linarith [hCP0 f', hCM0 f']
  set B := 16 * ((Cc + 1) ^ 2 * (M + 1)) with hBdef
  have hB0 : 0 ≤ B := by positivity
  have hvolK0 := eventually_abs_le_add_one_of_tendstoUniformlyOn (tendstoUniformlyOn_of_tendstoSmoothLocally hvol hK0U hK0) hCv
  have hcoK0 := eventually_norm_sub_lt_of_tendstoUniformlyOn (tendstoUniformlyOn_of_tendstoSmoothLocally hco hK0U hK0) one_pos
  have hmP : mP = 0 := by
    have key : |mP| ≤ 0 := le_of_forall_le_add_mul_pow_four hρ0 (C := (κ ^ 2 * (Cv + 1) + CwP * Cv) * unitBallVolume) fun ρ hρ => by
      have hρR : ρ ∈ Ioo 0 R := ⟨hρ.1, by linarith [hρ.2]⟩
      have hbK : ball z ρ ⊆ closedBall z (R / 2) :=
        ball_subset_closedBall.trans (closedBall_subset_closedBall hρ.2.le)
      have hL : |(∫ y in ball z ρ, factorNormSq f (selfDualFieldStrength e' A' y) * e'.volumeDensity y) + mP| ≤
          κ ^ 2 * (Cv + 1) * (ρ ^ 4 * unitBallVolume) := by
        refine le_of_tendsto (hP1 ρ hρR).abs ?_
        filter_upwards [hok, hvolK0] with n hn hvn
        refine abs_integral_ball_le hρ.1.le fun y hy => ?_
        rw [abs_mul, abs_of_nonneg (factorNormSq_nonneg _ _)]
        have h1 : factorNormSq f (selfDualFieldStrength (D n).frame (D n).potential y) ≤ κ ^ 2 :=
          (factorNormSq_le_norm_sq _ _).trans (pow_le_pow_left₀ (norm_nonneg _) (hn.2.1 y (hK0U (hbK hy))) 2)
        exact mul_le_mul h1 (hvn y (hbK hy)) (abs_nonneg _) (sq_nonneg _)
      have hL2 : |∫ y in ball z ρ, factorNormSq f (selfDualFieldStrength e' A' y) * e'.volumeDensity y| ≤ CwP * Cv * (ρ ^ 4 * unitBallVolume) :=
        abs_integral_ball_le hρ.1.le fun y hy => by
          rw [abs_mul]; exact mul_le_mul (hCwP y (hbK hy)) (hCv y (hbK hy)) (abs_nonneg _) hCwP0
      have h3 := abs_sub ((∫ y in ball z ρ, factorNormSq f (selfDualFieldStrength e' A' y) * e'.volumeDensity y) + mP)
        (∫ y in ball z ρ, factorNormSq f (selfDualFieldStrength e' A' y) * e'.volumeDensity y)
      rw [add_sub_cancel_left] at h3
      calc |mP| ≤ κ ^ 2 * (Cv + 1) * (ρ ^ 4 * unitBallVolume) + CwP * Cv * (ρ ^ 4 * unitBallVolume) := by linarith
        _ = 0 + (κ ^ 2 * (Cv + 1) + CwP * Cv) * unitBallVolume * ρ ^ 4 := by ring
    exact abs_nonpos_iff.1 key
  have hmM0 : 0 ≤ mM := by
    refine le_of_forall_le_add_mul_pow_four hρ0 (C := CwM * Cv * unitBallVolume) fun ρ hρ => ?_
    have hρR : ρ ∈ Ioo 0 R := ⟨hρ.1, by linarith [hρ.2]⟩
    have hbK : ball z ρ ⊆ closedBall z (R / 2) :=
      ball_subset_closedBall.trans (closedBall_subset_closedBall hρ.2.le)
    have hL : 0 ≤ (∫ y in ball z ρ, factorNormSq f (antiSelfDualFieldStrength e' A' y) * e'.volumeDensity y) + mM :=
      ge_of_tendsto' (hM1 ρ hρR) fun n => setIntegral_nonneg measurableSet_ball fun y _ =>
        mul_nonneg (factorNormSq_nonneg _ _) (volumeDensity_nonneg _ _)
    have hL2 : |∫ y in ball z ρ, factorNormSq f (antiSelfDualFieldStrength e' A' y) * e'.volumeDensity y| ≤ CwM * Cv * (ρ ^ 4 * unitBallVolume) :=
      abs_integral_ball_le hρ.1.le fun y hy => by
        rw [abs_mul]; exact mul_le_mul (hCwM y (hbK hy)) (hCv y (hbK hy)) (abs_nonneg _) hCwM0
    have h4 := le_abs_self (∫ y in ball z ρ, factorNormSq f (antiSelfDualFieldStrength e' A' y) * e'.volumeDensity y)
    calc (0 : ℝ) ≤ CwM * Cv * (ρ ^ 4 * unitBallVolume) + mM := by linarith
      _ = mM + CwM * Cv * unitBallVolume * ρ ^ 4 := by ring
  obtain ⟨CE, εE, hCE, hεE, hEnd⟩ := exists_int_near_integral_topologicalChargeDensity r s
  have hint : ∀ η > 0, ∃ k : ℤ, (f.isRight → k = 0) ∧ |(-mM) - 8 * Real.pi ^ 2 * k| ≤ η := by
    intro η hη
    obtain ⟨ρ, hρ, hδ, hKρ⟩ := exists_radius_mul_sq_le_and_mul_pow_four_le (ρ0 := R / 4) (B := B)
      (K := CE * B ^ 2 + 2 + (CwP + CwM) * Cv * unitBallVolume) (by positivity) hεE hη
    have hρpos := hρ.1
    have h2ρ : 2 * ρ < R / 2 := by linarith [hρ.2]
    have hρR : ρ ∈ Ioo 0 R := ⟨hρpos, by linarith⟩
    have hbK : ball z ρ ⊆ closedBall z (R / 2) :=
      ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))
    have hKann : IsCompact (closedBall z (2 * ρ) \ ball z (ρ / 2)) :=
      (isCompact_closedBall _ _).diff isOpen_ball
    have hKannK0 : closedBall z (2 * ρ) \ ball z (ρ / 2) ⊆ closedBall z (R / 2) :=
      sdiff_subset.trans (closedBall_subset_closedBall h2ρ.le)
    have hKannU0 : closedBall z (2 * ρ) \ ball z (ρ / 2) ⊆ ball z R \ {z} := fun y hy =>
      ⟨hK0U (hKannK0 hy), fun h => by
        rw [mem_singleton_iff] at h; subst h; exact hy.2 (mem_ball_self (by positivity))⟩
    have hbdP : ∀ᶠ n in (l : Filter ι), ∀ f', ∀ x ∈ closedBall z (2 * ρ) \ ball z (ρ / 2),
        |factorNormSq f' (selfDualFieldStrength (D n).frame (D n).potential x)| ≤ CP f' + 1 :=
      eventually_all.2 fun f' => eventually_abs_le_add_one_of_tendstoUniformlyOn (tendstoUniformlyOn_of_tendstoSmoothLocally (hfac f').1 hKannU0 hKann) fun x hx =>
        hCP f' x (hKannK0 hx)
    have hbdM : ∀ᶠ n in (l : Filter ι), ∀ f', ∀ x ∈ closedBall z (2 * ρ) \ ball z (ρ / 2),
        |factorNormSq f' (antiSelfDualFieldStrength (D n).frame (D n).potential x)| ≤ CM f' + 1 :=
      eventually_all.2 fun f' => eventually_abs_le_add_one_of_tendstoUniformlyOn (tendstoUniformlyOn_of_tendstoSmoothLocally (hfac f').2 hKannU0 hKann) fun x hx =>
        hCM f' x (hKannK0 hx)
    have eP := Metric.tendsto_nhds.1 (hP1 ρ hρR) (ρ ^ 4) (by positivity)
    have eM := Metric.tendsto_nhds.1 (hM1 ρ hρR) (ρ ^ 4) (by positivity)
    obtain ⟨n, hn, hbP, hbM, hcn, hdP, hdM⟩ :=
      (hok.and (hbdP.and (hbdM.and (hcoK0.and (eP.and eM))))).exists
    have hen : (D n).frame.IsSmoothOn (ball z R) := hn.1.frame_isSmoothOn
    have hAn : ContDiffOn ℝ ∞ (D n).potential (ball z R) := hn.1.potential_contDiffOn
    have hbd : ∀ x ∈ annulus z (ρ / 2) (2 * ρ), ∀ a b,
        ‖fieldStrength Frame.flat (coordinatePotential (D n).frame (D n).potential) x a b‖ ≤ B := by
      intro x hx a b
      have hxK : x ∈ closedBall z (2 * ρ) \ ball z (ρ / 2) :=
        ⟨ball_subset_closedBall hx.1, fun h => hx.2 (ball_subset_closedBall h)⟩
      have hxU : x ∈ ball z R := hK0U (hKannK0 hxK)
      have hco' : ‖(D n).frame.coframe x‖ ≤ Cc + 1 := by
        have h1 := hcn x (hKannK0 hxK)
        have h2 := hCc x (hKannK0 hxK)
        calc ‖(D n).frame.coframe x‖ = ‖((D n).frame.coframe x - e'.coframe x) + e'.coframe x‖ := by rw [sub_add_cancel]
          _ ≤ ‖(D n).frame.coframe x - e'.coframe x‖ + ‖e'.coframe x‖ := norm_add_le _ _
          _ ≤ Cc + 1 := by linarith
      have hfs : ∑ i, ∑ j, ‖fieldStrength (D n).frame (D n).potential x i j‖ ^ 2 ≤ M := by
        rw [sum_norm_sq_fieldStrength_eq_sum_factorNormSq]
        exact Finset.sum_le_sum fun f' _ => add_le_add ((le_abs_self _).trans (hbP f' x hxK))
          ((le_abs_self _).trans (hbM f' x hxK))
      have hF : ∀ m k, ‖fieldStrength (D n).frame (D n).potential x m k‖ ≤ M + 1 := by
        intro m k
        have := (norm_sq_fieldStrength_le_sum _ _ x m k).trans hfs
        nlinarith [norm_nonneg (fieldStrength (D n).frame (D n).potential x m k)]
      exact norm_fieldStrength_coordinatePotential_le hen hAn hxU hco' hF a b
    obtain ⟨k, hkR, hk⟩ := hEnd f (D n).frame (D n).potential z R ρ B hen hAn hρpos (by linarith) hδ hbd
    refine ⟨k, hkR, ?_⟩
    rw [Real.dist_eq] at hdP hdM
    have hL2P : |∫ y in ball z ρ, factorNormSq f (selfDualFieldStrength e' A' y) * e'.volumeDensity y| ≤ CwP * Cv * (ρ ^ 4 * unitBallVolume) :=
      abs_integral_ball_le hρpos.le fun y hy => by
        rw [abs_mul]; exact mul_le_mul (hCwP y (hbK hy)) (hCv y (hbK hy)) (abs_nonneg _) hCwP0
    have hL2M : |∫ y in ball z ρ, factorNormSq f (antiSelfDualFieldStrength e' A' y) * e'.volumeDensity y| ≤ CwM * Cv * (ρ ^ 4 * unitBallVolume) :=
      abs_integral_ball_le hρpos.le fun y hy => by
        rw [abs_mul]; exact mul_le_mul (hCwM y (hbK hy)) (hCv y (hbK hy)) (abs_nonneg _) hCwM0
    rw [hmP, add_zero] at hdP
    have e1 : CE * (B * ρ ^ 2) ^ 2 = CE * B ^ 2 * ρ ^ 4 := by ring
    rw [e1] at hk
    rw [abs_le] at hk hL2P hL2M ⊢
    rw [abs_lt] at hdP hdM
    constructor <;> linarith [hk.1, hk.2, hL2P.1, hL2P.2, hL2M.1, hL2M.2, hdP.1, hdP.2, hdM.1, hdM.2]
  obtain ⟨k0, hk0R, hk0⟩ := exists_int_eq_mul_of_forall_abs_sub_le (by positivity : (0 : ℝ) < 8 * Real.pi ^ 2) hint
  have hk0' : k0 ≤ 0 := by
    by_contra h
    push_neg at h
    have h1 : (1 : ℝ) ≤ k0 := by exact_mod_cast h
    have : 0 < 8 * Real.pi ^ 2 * (k0 : ℝ) := mul_pos (by positivity) (by linarith)
    linarith
  refine ⟨(-k0).toNat, mM, fun h => by simp [hk0R h], ?_, ?_, hM1, ?_⟩
  · rw [show (((-k0).toNat : ℕ) : ℝ) = (((-k0).toNat : ℤ) : ℝ) from (Int.cast_natCast _).symm,
      Int.toNat_of_nonneg (by omega), Int.cast_neg]
    linarith
  · intro ρ hρ
    have := hP1 ρ hρ
    rwa [hmP, add_zero] at this
  · intro φ hφ K hK hKc hφ0
    refine ⟨?_, hantiAtom φ hφ K hK hKc hφ0⟩
    have := hselfAtom φ hφ K hK hKc hφ0
    rwa [hmP, zero_mul, add_zero] at this

end EnergyAtomQuantization
end MonopoleEquations
