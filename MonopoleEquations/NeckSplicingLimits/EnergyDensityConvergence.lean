import MonopoleEquations.NeckSplicingLimits.NeckWeightRescaling
open scoped ContDiff Topology Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace EnergyConcentrationBounds

theorem norm_iteratedFDeriv_zero_sub {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] (f g : RealFourSpace → W) (y : RealFourSpace) :
    ‖iteratedFDeriv ℝ 0 f y - iteratedFDeriv ℝ 0 g y‖ = ‖f y - g y‖ := by
  rw [iteratedFDeriv_zero_eq_comp, iteratedFDeriv_zero_eq_comp]
  simp only [Function.comp_apply]
  rw [← map_sub, LinearIsometryEquiv.norm_map]

theorem exists_ball_abs_volumeDensity_sub_lt {ι : Type} {l : Filter ι} {U : Set RealFourSpace} {e : ι → Frame} {e' : Frame} {x₀ : RealFourSpace}
    (hc : TendstoSmoothLocally l U e e') (he' : e'.IsSmoothOn U) (hx : x₀ ∈ U) :
    ∀ ε > 0, ∃ ρ > 0, ∀ᶠ n in l, ∀ w ∈ ball x₀ ρ, |(e n).volumeDensity w - e'.volumeDensity x₀| < ε := by
  intro ε hε
  have hF : ContinuousAt (fun M : RealFourSpace →L[ℝ] RealFourSpace => |M.det|⁻¹) (e' x₀) := by
    refine ((ContinuousLinearMap.continuous_det).abs.continuousAt).inv₀ ?_
    simpa using det_ne_zero_of_isInvertible (he'.isInvertible x₀ hx)
  obtain ⟨η, hη, hFη⟩ := Metric.continuousAt_iff.1 hF ε hε
  have he'c : ContinuousAt e' x₀ :=
    (he'.contDiffOn.continuousOn.continuousAt (he'.isOpen.mem_nhds hx))
  obtain ⟨ρ1, hρ1, h1⟩ := Metric.continuousAt_iff.1 he'c (η / 2) (by positivity)
  obtain ⟨ρ2, hρ2, h2⟩ := hc.tendsto_iteratedFDeriv x₀ hx 0
  refine ⟨min ρ1 ρ2, lt_min hρ1 hρ2, ?_⟩
  filter_upwards [h2 (η / 2) (by positivity)] with n hn' w hw
  have hw1 : dist w x₀ < ρ1 := lt_of_lt_of_le (mem_ball.1 hw) (min_le_left _ _)
  have hw2 : w ∈ ball x₀ ρ2 := mem_ball.2 (lt_of_lt_of_le (mem_ball.1 hw) (min_le_right _ _))
  have a1 := hn'.2 0 le_rfl w hw2
  rw [norm_iteratedFDeriv_zero_sub] at a1
  have a2 := h1 hw1
  have : dist (e n w) (e' x₀) < η := by
    rw [dist_eq_norm] at a2 ⊢
    calc ‖e n w - e' x₀‖ ≤ ‖e n w - e' w‖ + ‖e' w - e' x₀‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ < η := by linarith
  have := hFη this
  rw [Real.dist_eq] at this
  simpa [Frame.volumeDensity] using this

theorem tendstoUniformlyOn_mul_of_tendsto {ι : Type} {l : Filter ι} {S : Set RealFourSpace} {c : ι → ℝ} {c₀ g₀ : ℝ} {g : ι → RealFourSpace → ℝ}
    (hc : Tendsto c l (𝓝 c₀)) (hg : ∀ ε > 0, ∀ᶠ n in l, ∀ y ∈ S, |g n y - g₀| < ε) :
    TendstoUniformlyOn (fun n y => c n * g n y) (fun _ => c₀ * g₀) l S := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hm : ContinuousAt (fun p : ℝ × ℝ => p.1 * p.2) (c₀, g₀) := continuous_mul.continuousAt
  obtain ⟨δ, hδ, hδm⟩ := Metric.continuousAt_iff.1 hm ε hε
  have hc' := (Metric.tendsto_nhds.1 hc) δ hδ
  filter_upwards [hc', hg δ hδ] with n hn1 hn2 y hy
  have : dist (c n, g n y) (c₀, g₀) < δ := by
    rw [Prod.dist_eq, max_lt_iff]
    exact ⟨hn1, by rw [Real.dist_eq]; exact hn2 y hy⟩
  rw [dist_comm]
  exact hδm this

theorem integrableOn_of_norm_le {f g : RealFourSpace → ℝ} {U : Set RealFourSpace} (hU : IsOpen U) (hf : ContinuousOn f U)
    (hg : IntegrableOn g U) (hle : ∀ x ∈ U, ‖f x‖ ≤ g x) : IntegrableOn f U :=
  Integrable.mono' hg (hf.aestronglyMeasurable hU.measurableSet)
    ((ae_restrict_iff' hU.measurableSet).2 (Eventually.of_forall hle))

theorem integral_antiSelfDualEnergyDensity_le_of_integral_le {r s : ℕ} {C : ℕ → ℝ → ℝ} {K : ℕ → ℝ} {e : Frame} {A : GaugePotential r s} {U : Set RealFourSpace}
    {j : ℕ → RealFourSpace → ℝ} {Cv ε : ℝ} (hc : JetDensityControl C K e A U j) (hCv : 0 < Cv)
    (hbd : ∀ x ∈ U, antiSelfDualEnergyDensity e A x ≤ j 0 x ∧ antiSelfDualEnergyDensity e A x ≤ Cv * antiSelfDualEnergyCoordDensity e A x ∧ antiSelfDualEnergyCoordDensity e A x ≤ Cv * j 0 x)
    {T S : Set RealFourSpace} (hT : MeasurableSet T) (hTS : T ⊆ S) (hSU : S ⊆ U)
    (hint : (∫ x in S, antiSelfDualEnergyCoordDensity e A x) ≤ ε) : (∫ x in T, antiSelfDualEnergyDensity e A x) ≤ Cv * ε := by
  have he := (hc.jetDensityInequalities 0).frame_isSmoothOn
  have hU := he.isOpen
  have hj := hc.integrableOn_and_integral_le.1
  have hdU : IntegrableOn (antiSelfDualEnergyCoordDensity e A) U := integrableOn_of_norm_le hU (continuousOn_antiSelfDualEnergyCoordDensity he hc.contDiffOn)
    (hj.const_mul Cv) fun x hx => by
      rw [Real.norm_eq_abs, abs_of_nonneg (antiSelfDualEnergyCoordDensity_nonneg e A x)]; exact (hbd x hx).2.2
  have heU : IntegrableOn (antiSelfDualEnergyDensity e A) U := integrableOn_of_norm_le hU (continuousOn_antiSelfDualEnergyDensity he hc.contDiffOn) hj
    fun x hx => by
      rw [Real.norm_eq_abs, abs_of_nonneg (antiSelfDualEnergyDensity_nonneg e A x)]; exact (hbd x hx).1
  have hdS : IntegrableOn (fun x => Cv * antiSelfDualEnergyCoordDensity e A x) S := (hdU.mono_set hSU).const_mul Cv
  calc (∫ x in T, antiSelfDualEnergyDensity e A x) ≤ ∫ x in T, Cv * antiSelfDualEnergyCoordDensity e A x :=
        setIntegral_mono_on (heU.mono_set (hTS.trans hSU)) (hdS.mono_set hTS) hT
          fun x hx => (hbd x (hSU (hTS hx))).2.1
    _ ≤ ∫ x in S, Cv * antiSelfDualEnergyCoordDensity e A x :=
        setIntegral_mono_set hdS (Eventually.of_forall fun x => by
          have := antiSelfDualEnergyCoordDensity_nonneg e A x; positivity) hTS.eventuallyLE
    _ = Cv * ∫ x in S, antiSelfDualEnergyCoordDensity e A x := integral_const_mul _ _
    _ ≤ Cv * ε := by gcongr

theorem tendsto_zero_of_div_tendsto_zero {ι : Type} {l : Filter ι} {f ρ : ι → ℝ} (hf : ∀ᶠ n in l, 0 ≤ f n)
    (hρ : ∀ᶠ n in l, 0 < ρ n ∧ ρ n ≤ 1) (h : Tendsto (fun n => f n / ρ n) l (𝓝 0)) :
    Tendsto f l (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h hf ?_
  filter_upwards [hf, hρ] with n h1 h2
  rw [le_div_iff₀ h2.1]
  nlinarith

theorem eventually_lt_mul_of_tendsto_div_zero {ι : Type} {l : Filter ι} {f ρ : ι → ℝ} {c : ℝ} (hc : 0 < c)
    (hρ : ∀ᶠ n in l, 0 < ρ n ∧ ρ n ≤ 1) (h : Tendsto (fun n => f n / ρ n) l (𝓝 0)) :
    ∀ᶠ n in l, f n < c * ρ n := by
  filter_upwards [h.eventually (gt_mem_nhds hc), hρ] with n h1 h2
  rwa [div_lt_iff₀ h2.1] at h1

theorem continuous_rescalingMap (e : Frame) (z : RealFourSpace) (lam : ℝ) (pq : ℍ × ℍ) : Continuous (rescalingMap e z lam pq) := by
  unfold rescalingMap
  have h : Continuous fun y => (e z) ((leftRightMulCLM (star pq.1) (star pq.2)) y) :=
    (e z).continuous.comp (leftRightMulCLM (star pq.1) (star pq.2)).continuous
  exact continuous_const.add (h.const_smul lam)

end EnergyConcentrationBounds
end MonopoleEquations
