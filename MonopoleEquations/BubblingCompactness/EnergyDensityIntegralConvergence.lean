import MonopoleEquations.BubblingCompactness.AntiSelfDualEnergyDensityContinuity
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace EnergyDensityLimit

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {ι : Type}

theorem fieldStrengthNormSq_nonneg (D : LocalConfiguration r s V) (x : RealFourSpace) : 0 ≤ D.fieldStrengthNormSq x := by
  unfold LocalConfiguration.fieldStrengthNormSq; positivity

theorem tendstoSmoothLocally_mono {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {l : Filter ι}
    {U U' : Set RealFourSpace} {f : ι → RealFourSpace → W} {g : RealFourSpace → W} (h : TendstoSmoothLocally l U f g) (hU' : IsOpen U')
    (hsub : U' ⊆ U) : TendstoSmoothLocally l U' f g :=
  ⟨hU', h.contDiffOn.mono hsub, fun x hx k => h.tendsto_iteratedFDeriv x (hsub hx) k⟩

theorem eventually_forall_mem_exists_isSmooth_restrict {l : Filter ι} {D : ι → LocalConfiguration r s V} (hok : EventuallySmoothLocally l D univ) {K : Set RealFourSpace}
    (hK : IsCompact K) : ∀ᶠ n in l, ∀ y ∈ K, ∃ U, IsOpen U ∧ y ∈ U ∧ ((D n).restrict U).IsSmooth := by
  choose ρ hρ hev using fun x => hok x (mem_univ x)
  obtain ⟨t, -, ht⟩ := hK.elim_nhds_subcover (fun x => ball x (ρ x))
    (fun x _ => ball_mem_nhds x (hρ x))
  filter_upwards [(eventually_all_finset t).2 fun x _ => hev x] with n hn y hy
  obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 (ht hy)
  exact ⟨_, isOpen_ball, hyx, hn x hx⟩

theorem eventually_continuousOn_energyDensities {l : Filter ι} {D : ι → LocalConfiguration r s V} (hok : EventuallySmoothLocally l D univ) {K : Set RealFourSpace}
    (hK : IsCompact K) : ∀ᶠ n in l, ContinuousOn (D n).fieldStrengthNormSq K ∧
      (∀ f, ContinuousOn (fun y => factorNormSq f (antiSelfDualFieldStrength (D n).frame (D n).potential y)) K) ∧
      ContinuousOn (D n).frame.volumeDensity K := by
  filter_upwards [eventually_forall_mem_exists_isSmooth_restrict hok hK] with n hn
  have key : ∀ {g : RealFourSpace → ℝ}, (∀ U, IsOpen U → ((D n).restrict U).IsSmooth → ContinuousOn g U) →
      ContinuousOn g K := by
    intro g hg y hy
    obtain ⟨U, hU, hyU, h⟩ := hn y hy
    exact ((hg U hU h).continuousAt (hU.mem_nhds hyU)).continuousWithinAt
  exact ⟨key fun U _ h => continuousOn_sum_norm_fieldStrength_sq h.frame_isSmoothOn h.potential_contDiffOn, fun f => key fun U _ h => continuousOn_factorNormSq_antiSelfDualFieldStrength f h.frame_isSmoothOn h.potential_contDiffOn,
    key fun U _ h => continuousOn_volumeDensity h.frame_isSmoothOn⟩

theorem integrable_mul_of_hasCompactSupport {φ g : RealFourSpace → ℝ} (hφ : Continuous φ) (hs : HasCompactSupport φ)
    (hg : ContinuousOn g (tsupport φ)) : Integrable (fun y => φ y * g y) := by
  have h1 : IntegrableOn (fun y => φ y * g y) (tsupport φ) :=
    (hφ.continuousOn.mul hg).integrableOn_compact hs
  refine h1.integrable_of_forall_notMem_eq_zero fun y hy => ?_
  simp [image_eq_zero_of_notMem_tsupport hy]

theorem integrable_abs_mul_of_hasCompactSupport {φ g : RealFourSpace → ℝ} (hφ : Continuous φ) (hs : HasCompactSupport φ)
    (hg : ContinuousOn g (tsupport φ)) : Integrable (fun y => |φ y| * g y) := by
  have h1 : IntegrableOn (fun y => |φ y| * g y) (tsupport φ) :=
    (hφ.abs.continuousOn.mul hg).integrableOn_compact hs
  refine h1.integrable_of_forall_notMem_eq_zero fun y hy => ?_
  simp [image_eq_zero_of_notMem_tsupport hy]

theorem eventually_integrableOn_ball {l : Filter ι} {D : ι → LocalConfiguration r s V} (hok : EventuallySmoothLocally l D univ) (z : RealFourSpace) (R : ℝ) :
    ∀ᶠ n in l, IntegrableOn (D n).fieldStrengthNormSq (ball z R) := by
  filter_upwards [eventually_continuousOn_energyDensities hok (isCompact_closedBall z R)] with n hn
  exact (hn.1.integrableOn_compact (isCompact_closedBall z R)).mono_set ball_subset_closedBall

theorem eventually_integrableOn_and_integral_le {l : Filter ι} {D : ι → LocalConfiguration r s V} {E : ℝ} (hok : EventuallySmoothLocally l D univ)
    (hbd : ∀ R ε : ℝ, 0 < ε → ∀ᶠ n in l, (∀ y ∈ ball (0 : RealFourSpace) R, ‖selfDualFieldStrength (D n).frame (D n).potential y‖ ≤ ε) ∧
      (∫ y in ball (0 : RealFourSpace) R, (D n).fieldStrengthNormSq y) ≤ E) {Q : Set RealFourSpace} {R : ℝ} (hQ : Q ⊆ ball 0 R) :
    ∀ᶠ n in l, IntegrableOn (D n).fieldStrengthNormSq Q ∧ (∫ y in Q, (D n).fieldStrengthNormSq y) ≤ E := by
  filter_upwards [eventually_integrableOn_ball hok 0 R, hbd R 1 one_pos] with n hn h2
  exact ⟨hn.mono_set hQ,
    (setIntegral_mono_set hn (ae_of_all _ fun y => fieldStrengthNormSq_nonneg _ y) hQ.eventuallyLE).trans h2.2⟩

theorem tendstoUniformlyOn_volumeDensity_one {l : Filter ι} {e : ι → Frame} (he : TendstoSmoothLocally l univ e Frame.flat) {K : Set RealFourSpace}
    (hK : IsCompact K) : TendstoUniformlyOn (fun n y => (e n).volumeDensity y) (fun _ => 1) l K := by
  have hu := (he.tendstoUniformlyOn_and_eventually_contDiffOn (subset_univ K) hK).1
  have h3 : |(ContinuousLinearMap.id ℝ RealFourSpace).det|⁻¹ = 1 := by simp [ContinuousLinearMap.det]
  have hc : ContinuousAt (fun L : RealFourSpace →L[ℝ] RealFourSpace => |L.det|⁻¹) (ContinuousLinearMap.id ℝ RealFourSpace) :=
    (ContinuousLinearMap.continuous_det.abs.continuousAt).inv₀ (by simp [ContinuousLinearMap.det])
  rw [Metric.tendstoUniformlyOn_iff] at hu ⊢
  intro ε hε
  obtain ⟨δ, hδ, hδε⟩ := Metric.continuousAt_iff.1 hc ε hε
  filter_upwards [hu δ hδ] with n hn y hy
  have h1 : dist (e n y) (ContinuousLinearMap.id ℝ RealFourSpace) < δ := by rw [dist_comm]; exact hn y hy
  have h2 := hδε h1
  rw [h3, dist_comm] at h2
  exact h2

theorem tendsto_integral_mul_of_tendstoUniformlyOn_one {l : Filter ι} {h v : ι → RealFourSpace → ℝ} {φ : RealFourSpace → ℝ} {L c : ℝ}
    (hint : ∀ᶠ n in l, Integrable (fun y => φ y * h n y) ∧
      Integrable (fun y => φ y * (h n y * v n y)) ∧ Integrable (fun y => |φ y| * (h n y * v n y)))
    (hh : ∀ᶠ n in l, ∀ y, 0 ≤ h n y)
    (hv : TendstoUniformlyOn v (fun _ => 1) l (tsupport φ))
    (h1 : Tendsto (fun n => ∫ y, φ y * (h n y * v n y)) l (𝓝 L))
    (h2 : Tendsto (fun n => ∫ y, |φ y| * (h n y * v n y)) l (𝓝 c)) :
    Tendsto (fun n => ∫ y, φ y * h n y) l (𝓝 L) := by
  rw [Metric.tendsto_nhds] at h1 ⊢
  intro ε hε
  set C := |c| + 1 with hC
  have hC0 : 0 < C := by positivity
  set δ := min (1 / 2) (ε / (4 * C)) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 / 2 := min_le_left _ _
  have hδ2 : δ ≤ ε / (4 * C) := min_le_right _ _
  have hc : ∀ᶠ n in l, (∫ y, |φ y| * (h n y * v n y)) < C :=
    h2.eventually (eventually_lt_nhds (by rw [hC]; linarith [le_abs_self c]))
  filter_upwards [hint, hh, Metric.tendstoUniformlyOn_iff.1 hv δ hδ0, h1 (ε / 2) (half_pos hε), hc]
    with n hi hn hvn h1n hcn
  obtain ⟨i1, i2, i3⟩ := hi
  have hpt : ∀ y, ‖φ y * h n y - φ y * (h n y * v n y)‖ ≤
      (2 * δ) * (|φ y| * (h n y * v n y)) := by
    intro y
    by_cases hy : y ∈ tsupport φ
    · have hd := hvn y hy
      rw [Real.dist_eq] at hd
      have hvlo : 1 / 2 ≤ v n y := by linarith [(abs_lt.1 hd).2]
      have e1 : φ y * h n y - φ y * (h n y * v n y) = φ y * h n y * (1 - v n y) := by ring
      rw [e1, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hn y)]
      have hφh : 0 ≤ |φ y| * h n y := mul_nonneg (abs_nonneg _) (hn y)
      have hb : |1 - v n y| ≤ 2 * δ * v n y := by nlinarith
      calc |φ y| * h n y * |1 - v n y| ≤ |φ y| * h n y * (2 * δ * v n y) :=
            mul_le_mul_of_nonneg_left hb hφh
        _ = _ := by ring
    · simp [image_eq_zero_of_notMem_tsupport hy]
  have hdiff : ‖(∫ y, φ y * h n y) - ∫ y, φ y * (h n y * v n y)‖ ≤ 2 * δ * C := by
    rw [← integral_sub i1 i2]
    refine (norm_integral_le_of_norm_le (i3.const_mul (2 * δ)) (ae_of_all _ hpt)).trans ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hcn.le (by positivity)
  have hδC : 2 * δ * C ≤ ε / 2 := by
    calc 2 * δ * C ≤ 2 * (ε / (4 * C)) * C := by gcongr
      _ = ε / 2 := by field_simp; ring
  rw [Real.dist_eq] at h1n ⊢
  rw [Real.norm_eq_abs] at hdiff
  have := abs_sub_le (∫ y, φ y * h n y) (∫ y, φ y * (h n y * v n y)) L
  linarith

end EnergyDensityLimit
end MonopoleEquations
