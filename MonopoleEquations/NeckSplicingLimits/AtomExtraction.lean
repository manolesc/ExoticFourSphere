import MonopoleEquations.NeckSplicingLimits.CoordinateDensityAtomConvergence
open scoped ContDiff Topology Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
open EnergyConcentrationBounds

theorem existsResolvingNode [Fact ExistsConcentrationScale] [Fact NeckDecayUnderJetControl] [Fact RescaledBubbleLimitAtPoint] [Fact ChartLimitMassIdentity] [Fact WeakLimitAffineReparametrization]
    [Fact NeckEstimates] [Fact CoordinatePotentialComparison] [Fact EnergyDensityProperties] : ExistsResolvingNode := by
  intro r s V _ _ _ P τ hP ι l C K e A j x₀ R₀ e' hL a ha
  set U := ball x₀ R₀ with hU
  have hR₀ := hL.radius_pos_and_le_one
  have hctl := hL.eventually_controlled
  obtain ⟨Cv, hCv, hbd⟩ := exists_bounds_of_jetDensityControl r s K
  obtain ⟨ε₀, θ, C', hε₀, hθ, hC', hneck⟩ := (Fact.out : NeckDecayUnderJetControl) r s C K
  have hpos : EventuallyContinuousNonnegOn (l : Filter ι) (fun n => antiSelfDualEnergyCoordDensity (e n) (A n)) U := by
    filter_upwards [hctl] with n hn
    exact ⟨continuousOn_antiSelfDualEnergyCoordDensity (hn.jetDensityInequalities 0).frame_isSmoothOn hn.contDiffOn, fun x _ => antiSelfDualEnergyCoordDensity_nonneg _ _ _⟩
  set ε := min (ε₀ / Cv) 1 with hεdef
  have hε : 0 < ε := lt_min (div_pos hε₀ hCv) one_pos
  have hN1 : (1 : ℝ) ≤ a.charge := Nat.one_le_cast.2 ha.charge_pos
  have h4ε : 4 * ε ≤ 8 * Real.pi ^ 2 * a.charge := by
    have h1 : ε ≤ 1 := min_le_right _ _
    have h2 : (1 : ℝ) ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
    nlinarith
  set δ₁ := min ε₀ (R₀ / 2) with hδ₁def
  have hδ₁ : 0 < δ₁ := lt_min hε₀ (by linarith [hR₀.1])
  obtain ⟨δ, ⟨hδ0, hδ1⟩, z, lam, hlam, hratio, hnear, hev⟩ := (Fact.out : ExistsConcentrationScale) ι l
    (fun n => antiSelfDualEnergyCoordDensity (e n) (A n)) x₀ R₀ a.center a.scale (8 * Real.pi ^ 2 * a.charge) ε δ₁ hR₀.1 hpos ha.tendsto_center ha.eventually_scale_mem_Ioc
    ha.massConcentratesAt hε h4ε hδ₁
  have hδε : δ ≤ ε₀ := hδ1.trans (min_le_left _ _)
  have hδR : δ ≤ R₀ / 2 := hδ1.trans (min_le_right _ _)
  have hlam0 : Tendsto lam (l : Filter ι) (𝓝 0) :=
    tendsto_zero_of_div_tendsto_zero (Eventually.of_forall fun n => (hlam n).le) ha.eventually_scale_mem_Ioc hratio
  have hzy0 : Tendsto (fun n => ‖z n - a.center n‖) (l : Filter ι) (𝓝 0) :=
    tendsto_zero_of_div_tendsto_zero (Eventually.of_forall fun n => norm_nonneg _) ha.eventually_scale_mem_Ioc hnear
  have hz : Tendsto z (l : Filter ι) (𝓝 x₀) := by
    have : Tendsto (fun n => (z n - a.center n) + a.center n) (l : Filter ι) (𝓝 (0 + x₀)) :=
      (tendsto_zero_iff_norm_tendsto_zero.2 hzy0).add ha.tendsto_center
    simpa using this
  have hscl : IsBlowUpSequenceAt (l : Filter ι) z lam (1, 1) x₀ := ⟨hlam, hlam0, hz, by simp⟩
  obtain ⟨g, v, S, N, μ, hok, hvc, hjbd, hmass, hNpos, hmeas⟩ :=
    (Fact.out : RescaledBubbleLimitAtPoint) r s V P τ hP ι l C K e A j x₀ R₀ e' hL z lam (1, 1) hscl
  have hsm : ∀ᶠ n in (l : Filter ι), ContDiffOn ℝ ∞ (A n) U := by
    filter_upwards [hctl] with n hn; exact hn.contDiffOn
  obtain ⟨hShr, hdet, -, hmaps, -⟩ := (Fact.out : CoordinatePotentialComparison).2 r s V P τ hP ι l U e e' A z lam (1, 1) x₀
    hL.smoothOn_limitFrame (mem_ball_self hR₀.1) hL.tendstoSmoothLocally_frames hsm hscl
  have hyx : ∀ᶠ n in (l : Filter ι), dist (a.center n) x₀ < R₀ / 2 :=
    (Metric.tendsto_nhds.1 ha.tendsto_center) _ (by linarith [hR₀.1])
  have hzx : ∀ᶠ n in (l : Filter ι), dist (z n) x₀ < R₀ / 2 :=
    (Metric.tendsto_nhds.1 hz) _ (by linarith [hR₀.1])
  have hzy : ∀ᶠ n in (l : Filter ι), ‖z n - a.center n‖ < δ / 2 * a.scale n :=
    eventually_lt_mul_of_tendsto_div_zero (by positivity) ha.eventually_scale_mem_Ioc hnear
  have hNeck : NeckPointwiseDecay (l : Filter ι) (fun n x => √(j n 0 x)) z lam a.scale := by
    refine neckPointwiseDecay_sqrt_of_le hθ hC' hδ0 ?_
    filter_upwards [hctl, hev, hyx, hzx, hzy, ha.eventually_scale_mem_Ioc] with n hc hevn hyxn hzxn hzyn hρn
    refine ⟨hlam n, hρn.1, ?_⟩
    have hb : δ * a.scale n / 2 ≤ ε₀ := by nlinarith [hρn.1, hρn.2]
    have hδρ : δ * a.scale n ≤ R₀ / 2 := by nlinarith [hρn.1, hρn.2]
    have hball : ball (z n) (2 * (δ * a.scale n / 2)) ⊆ U :=
      ball_subset_ball' (by linarith)
    have hann : annulus (z n) (lam n) (δ * a.scale n / 2) ⊆ ball (a.center n) (δ * a.scale n) \ ball (z n) (lam n) := by
      intro x hx
      simp only [annulus, Set.mem_sdiff, mem_ball, mem_closedBall, not_le] at hx ⊢
      refine ⟨?_, hx.2.le.not_gt⟩
      calc dist x (a.center n) ≤ dist x (z n) + dist (z n) (a.center n) := dist_triangle _ _ _
        _ < δ * a.scale n / 2 + δ / 2 * a.scale n := by rw [dist_eq_norm (z n)]; linarith [hx.1]
        _ = δ * a.scale n := by ring
    have hSU : ball (a.center n) (δ * a.scale n) \ ball (z n) (lam n) ⊆ U :=
      sdiff_subset.trans (ball_subset_ball' (by linarith))
    have hint := integral_antiSelfDualEnergyDensity_le_of_integral_le hc hCv (fun x hx => ⟨(hbd C _ _ _ _ hc x hx).1,
      (hbd C _ _ _ _ hc x hx).2.2.2.1, (hbd C _ _ _ _ hc x hx).2.2.2.2⟩)
      (isOpen_ball.sdiff isClosed_closedBall).measurableSet hann hSU hevn.2.1
    have hint' : (∫ y in annulus (z n) (lam n) (δ * a.scale n / 2), antiSelfDualEnergyDensity (e n) (A n) y) ≤ ε₀ := by
      refine hint.trans ?_
      have : ε ≤ ε₀ / Cv := min_le_left _ _
      rw [le_div_iff₀ hCv] at this
      linarith
    exact hneck (e n) (A n) U (j n) (z n) (lam n) (δ * a.scale n / 2) hc (hlam n) hb hball hint'
  have hlr : ∀ᶠ n in (l : Filter ι), 0 < lam n ∧ 0 < a.scale n := by
    filter_upwards [ha.eventually_scale_mem_Ioc] with n hn; exact ⟨hlam n, hn.1⟩
  have hNL1 : NeckMassVanishes (l : Filter ι) (fun n => antiSelfDualEnergyCoordDensity (e n) (A n)) z lam a.scale := by
    refine ((Fact.out : NeckEstimates) ι l _ z lam a.scale hlr hNeck).2.1 (fun n x => √(j n 0 x))
      (fun n => antiSelfDualEnergyCoordDensity (e n) (A n)) x₀ Cv R₀ hR₀.1 hNeck hz ?_
    filter_upwards [hctl, ha.eventually_scale_mem_Ioc] with n hc hρn
    refine ⟨hρn.2, continuousOn_antiSelfDualEnergyCoordDensity (hc.jetDensityInequalities 0).frame_isSmoothOn hc.contDiffOn, fun x hx => ⟨Real.sqrt_nonneg _,
      Real.sqrt_nonneg _, ?_⟩⟩
    rw [abs_of_nonneg (antiSelfDualEnergyCoordDensity_nonneg _ _ _), mul_assoc,
      Real.mul_self_sqrt ((hc.jetDensityInequalities 0).nonneg 0 x hx)]
    exact (hbd C _ _ _ _ hc x hx).2.2.2.2
  obtain ⟨-, hvcd, -, -, -, -, hvint, -⟩ := (Fact.out : EnergyDensityProperties) r s V P τ hP v hok
  have hmc := tendstoDensityAddAtoms_coordDensity_of_energyDensity (l := (l : Filter ι)) hR₀.1 hvcd.continuous hmeas
    (by filter_upwards [hctl] with n hn; exact ⟨(hn.jetDensityInequalities 0).frame_isSmoothOn, hn.contDiffOn⟩)
    (fun ρ hρ R => by filter_upwards [hmaps ρ hρ R] with n hn; exact hn.2) hL.tendstoSmoothLocally_frames hL.smoothOn_limitFrame hShr.tendsto_linearPart hdet
  have hMI := (Fact.out : ChartLimitMassIdentity) ι l (fun n => antiSelfDualEnergyCoordDensity (e n) (A n)) z lam
    (fun n => frameLeftRightMulConj (e n) (z n) (1, 1)) x₀ (frameLeftRightMulConj e' x₀ (1, 1)) R₀ v.energyDensity S (fun w => 8 * Real.pi ^ 2 * N w)
    hR₀.1 hpos hShr hvcd.continuous hvint hmc
  obtain ⟨hM1, hsmall⟩ := hMI.2 a.center a.scale (8 * Real.pi ^ 2 * a.charge) ha.eventually_scale_mem_Ioc hratio hnear
  have hid : 8 * Real.pi ^ 2 * a.charge = v.energy + ∑ w ∈ S, 8 * Real.pi ^ 2 * N w := hM1 ha.massConcentratesAt hNL1
  have hlt : ∀ w ∈ S, N w < a.charge := by
    intro w hw
    have h := hsmall δ ε hδ0 hδR hε (by
      filter_upwards [hev] with n hn; exact ⟨hn.1, hn.2.2⟩) w hw
    have hp : (0 : ℝ) < 8 * Real.pi ^ 2 := by positivity
    exact_mod_cast lt_of_mul_lt_mul_left h hp.le
  refine ⟨⟨z, lam, (1, 1), g, v, S, N⟩, ⟨hscl, hratio, hnear, hok, hvc, hjbd, hNeck, hmeas,
    fun w hw => ⟨hNpos w hw, hlt w hw⟩, ⟨μ, hmass⟩, ?_⟩, rfl⟩
  intro h0
  by_contra hne
  push Not at hne
  have hp : (0 : ℝ) < 8 * Real.pi ^ 2 := by positivity
  rcases S.eq_empty_or_nonempty with hS | ⟨w, hw⟩
  · simp only [hS, Finset.sum_empty] at hid
    have : (0 : ℝ) < 8 * Real.pi ^ 2 * a.charge := by positivity
    linarith
  · have hS : S = {w} := Finset.eq_singleton_iff_unique_mem.2 ⟨hw, fun w' hw' => hne w' hw' w hw⟩
    rw [hS, Finset.sum_singleton] at hid
    have h1 : (N w : ℝ) < a.charge := by exact_mod_cast hlt w hw
    have : 8 * Real.pi ^ 2 * (N w : ℝ) < 8 * Real.pi ^ 2 * a.charge := mul_lt_mul_of_pos_left h1 hp
    linarith

instance instFactAtomExtraction
    [Fact ExistsConcentrationScale] [Fact NeckDecayUnderJetControl] [Fact RescaledBubbleLimitAtPoint] [Fact ChartLimitMassIdentity] [Fact WeakLimitAffineReparametrization]
    [Fact NeckEstimates] [Fact CoordinatePotentialComparison] [Fact EnergyDensityProperties] : Fact ExistsResolvingNode := ⟨existsResolvingNode⟩

end MonopoleEquations
