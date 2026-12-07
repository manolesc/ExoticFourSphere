import MonopoleEquations.NeckSplicingLimits.AnnulusTransitionApproximation
open scoped ContDiff Topology
open Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace AffineRescaleGaugeConvergence

theorem neckWeight_nonneg_and_le_two {θ a b t : ℝ} (hθ : 0 < θ) (ha : 0 < a) (h1 : a < t) (h2 : t < b) :
    0 ≤ neckWeight θ a b t ∧ neckWeight θ a b t ≤ 2 := by
  have ht : 0 < t := ha.trans h1
  have hb : 0 < b := ht.trans h2
  have a1 := Real.rpow_le_one (x := a / t) (by positivity) ((div_le_one ht).2 h1.le) hθ.le
  have a2 := Real.rpow_le_one (x := t / b) (by positivity) ((div_le_one hb).2 h2.le) hθ.le
  unfold neckWeight
  exact ⟨by positivity, by linarith⟩

theorem mul_neckWeight_div_le_div {θ a b t a' κ ε : ℝ} (hθ : 0 < θ) (ha : 0 < a) (h1 : a < t) (h2 : t < b) (ha' : 0 < a')
    (h3 : a' < t) (hκ : 0 ≤ κ) (hε : 2 * κ ≤ ε) : κ * neckWeight θ a b t / t ≤ ε / a' := by
  obtain ⟨o1, o2⟩ := neckWeight_nonneg_and_le_two hθ ha h1 h2
  have : κ * neckWeight θ a b t ≤ ε := by nlinarith
  exact div_le_div₀ (by linarith) this ha' h3.le

end AffineRescaleGaugeConvergence
open AffineRescaleGaugeConvergence

theorem existsNeckGaugeOfDecay [Fact ExistsDecayingRadialGaugeOnAnnulus] [Fact AnnulusTransitionOscillationBound] [Fact AffinePullbackPropertiesHold] [Fact NeckEstimates] [Fact CurvatureGaugeCovariant]
    [Fact FactorwiseNormalizeIsSmoothRetraction] [Fact TendstoSmoothLocallyProperties] : ExistsNeckGaugeOfDecay := by
  intro r s ι l U A z lam L L₀ z' ρ L' L₀' W att g g' v A' K K' hE hv hK hK' hg hg' hA' hN
  obtain ⟨θ₀, hθ₀, hdec⟩ := ((Fact.out : NeckEstimates) ι l _ z lam ρ
    (hE.eventually_scale_pos.mono fun n h => ⟨h.1, h.2.1⟩) hN).1
  have hθ : 0 < min θ₀ 1 := lt_min hθ₀ one_pos
  obtain ⟨C, ε₀, hC, hε₀, hNG⟩ := (Fact.out : ExistsDecayingRadialGaugeOnAnnulus) r s _ hθ (min_le_right _ _)
  replace hdec := hdec _ ⟨hθ, min_le_left _ _⟩
  generalize min θ₀ 1 = θ at hθ hNG hdec
  refine ⟨θ, hθ, fun η hη Λ hΛ R₀ δ₀ hδ₀ => ?_⟩
  obtain ⟨M₀, hM₀⟩ := exists_eventually_isBoundedInvertible_of_tendsto hE.tendsto_linear_isInvertible.1 hE.tendsto_linear_isInvertible.2.1
  have hG := hM₀ (max M₀ 1) (le_max_left _ _)
  have hM : 0 < max M₀ 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  obtain ⟨ε₁, hε₁, R₁, hin⟩ := exists_inner_annulus_transition_near_clutchingMap hv hK hg hM Λ hη
  obtain ⟨ε₂, hε₂, δ₁, hδ₁, hout⟩ := exists_outer_annulus_transition_near_unitary hE hK' hg' hA' hΛ (half_pos hη)
  obtain ⟨κ, hκ, k0, k1, k2, k3⟩ : ∃ κ > 0, κ ≤ ε₀ ∧ C * κ ≤ η ∧ 2 * (C * κ) ≤ ε₁ ∧
      2 * (C * κ) ≤ ε₂ := by
    refine ⟨min ε₀ (min η (min (ε₁ / 2) (ε₂ / 2)) / C), by positivity, min_le_left _ _, ?_⟩
    have h : C * min ε₀ (min η (min (ε₁ / 2) (ε₂ / 2)) / C) ≤ min η (min (ε₁ / 2) (ε₂ / 2)) := by
      rw [mul_comm, ← le_div_iff₀ hC]; exact min_le_right _ _
    simp only [le_min_iff] at h
    exact ⟨h.1, by linarith [h.2.1], by linarith [h.2.2]⟩
  obtain ⟨R₂, hR₂, δ₂, hδ₂, hdec⟩ := hdec κ hκ
  obtain ⟨R, r0, r1, r2⟩ : ∃ R, R₀ ≤ R ∧ R₁ ≤ R ∧ R₂ ≤ R :=
    ⟨max R₀ (max R₁ R₂), by simp, by simp, by simp⟩
  obtain ⟨δ, hδ, d0, d1, d2⟩ : ∃ δ > 0, δ ≤ δ₀ ∧ δ ≤ δ₁ ∧ δ ≤ δ₂ :=
    ⟨min δ₀ (min δ₁ δ₂), by positivity, by simp, by simp, by simp⟩
  have hR : 0 < R := hR₂.trans_le r2
  have hΛ0 : 0 < Λ := by linarith
  refine ⟨R, r0, δ, ⟨hδ, d0⟩, ?_⟩
  have main : ∀ᶠ n in (l : Filter ι), ∃ c : GaugeAmbientAlgebra r s, c ∈ unitary (GaugeAmbientAlgebra r s) ∧
      ∃ σ : RealFourSpace → GaugeAmbientAlgebra r s, IsSmoothUnitaryOn σ (annulus (z n) (R * lam n) (δ * ρ n)) ∧
      (∀ x ∈ annulus (z n) (R * lam n) (δ * ρ n), ‖gaugeTransform Frame.flat σ (A n) x‖ ≤
        η * neckWeight θ (R * lam n) (δ * ρ n) ‖x - z n‖ / ‖x - z n‖) ∧
      (∀ y, affineRescale (z n) (lam n) (L n) y ∈ annulus (z n) (R * lam n) (Λ * R * lam n) →
        ‖g n y * star (σ (affineRescale (z n) (lam n) (L n) y)) - v.clutchingMap y‖ ≤ η) ∧
      ∀ y, affineRescale (z' n) (ρ n) (L' n) y ∈ annulus (z n) (δ * ρ n / Λ) (δ * ρ n) →
        ‖g' n y * star (σ (affineRescale (z' n) (ρ n) (L' n) y)) - c‖ ≤ η / 2 := by
    filter_upwards [hin R r1, hout δ ⟨hδ, d1⟩, hdec R r2 δ ⟨hδ, d2⟩, hG, hE.eventually_scale_pos,
      hE.tendsto_scale_ratio_zero.eventually (gt_mem_nhds (show 0 < δ / (4 * Λ * R) by positivity))]
      with n hi ho hd hL hp hr
    obtain ⟨hl, hρ, -⟩ := hp
    rw [div_lt_div_iff₀ hρ (by positivity)] at hr
    have ha : 0 < R * lam n := by positivity
    have hΛa : R * lam n ≤ Λ * (R * lam n) := le_mul_of_one_le_left ha.le hΛ
    have hr' : 4 * (Λ * (R * lam n)) < δ * ρ n := by linarith
    have hsm : ContDiffOn ℝ ∞ (A n) (annulus (z n) (R * lam n) (δ * ρ n)) := ho.1.mono sdiff_subset
    obtain ⟨σ₀, hσ₀, -, b₀⟩ := hNG (A n) (z n) _ _ κ ha (by linarith) k0 hsm fun x hx i j =>
      ((PiLp.norm_apply_le _ j).trans (PiLp.norm_apply_le _ i)).trans (hd x hx)
    have s1 : annulus (z n) (R * lam n) (Λ * (R * lam n)) ⊆ annulus (z n) (R * lam n) (δ * ρ n) :=
      fun x hx => mem_annulus.2 ⟨(mem_annulus.1 hx).1, by linarith [(mem_annulus.1 hx).2]⟩
    have hlt : R * lam n < δ * ρ n / Λ := by rw [lt_div_iff₀ hΛ0]; linarith
    have s2 : annulus (z n) (δ * ρ n / Λ) (δ * ρ n) ⊆ annulus (z n) (R * lam n) (δ * ρ n) :=
      fun x hx => mem_annulus.2 ⟨hlt.trans (mem_annulus.1 hx).1, (mem_annulus.1 hx).2⟩
    obtain ⟨c, hc, b₁⟩ := hi hl hL (hsm.mono s1) σ₀ (isSmoothUnitaryOn_mono hσ₀ s1) fun x hx => (b₀ x (s1 hx)).trans
      (mul_neckWeight_div_le_div hθ ha (mem_annulus.1 hx).1 (mem_annulus.1 (s1 hx)).2 ha (mem_annulus.1 hx).1 (by positivity) k2)
    have hσ : IsSmoothUnitaryOn (fun x => c * σ₀ x) (annulus (z n) (R * lam n) (δ * ρ n)) :=
      isSmoothUnitaryOn_mul ⟨contDiffOn_const, fun _ _ => hc⟩ hσ₀
    have b : ∀ x ∈ annulus (z n) (R * lam n) (δ * ρ n), ‖gaugeTransform Frame.flat (fun x => c * σ₀ x) (A n) x‖ ≤
        C * κ * neckWeight θ (R * lam n) (δ * ρ n) ‖x - z n‖ / ‖x - z n‖ := fun x hx => by
      rw [norm_gaugeTransform_const_mul hc (isOpen_annulus _ _ _) hsm hσ₀ hx]; exact b₀ x hx
    obtain ⟨c', hc', b₂⟩ := ho.2 _ (isSmoothUnitaryOn_mono hσ s2) fun x hx => (b x (s2 hx)).trans
      (mul_neckWeight_div_le_div hθ ha (mem_annulus.1 (s2 hx)).1 (mem_annulus.1 hx).2 (ha.trans hlt) (mem_annulus.1 hx).1
        (by positivity) k3)
    refine ⟨c', hc', _, hσ, fun x hx => (b x hx).trans ?_, fun y hy => b₁ y (by rwa [← mul_assoc]), b₂⟩
    have := (neckWeight_nonneg_and_le_two hθ ha (mem_annulus.1 hx).1 (mem_annulus.1 hx).2).1
    gcongr
  obtain ⟨c, hc⟩ := main.choice
  obtain ⟨ι₀, hι, hlim⟩ := ((Fact.out : FactorwiseNormalizeIsSmoothRetraction) r s).1.ultrafilter_le_nhds (l.map c)
    (le_principal_iff.2 (hc.mono fun n h => h.1))
  have hlim' : Tendsto c l (𝓝 ι₀) := hlim
  refine ⟨ι₀, hι, ?_⟩
  filter_upwards [hc, hlim'.eventually (ball_mem_nhds ι₀ (half_pos hη))] with n hn hb
  obtain ⟨-, σ, h1, h2, h3, h4⟩ := hn
  refine ⟨σ, h1, h2, h3, fun y hy => ?_⟩
  rw [← norm_star, star_sub, star_mul, star_star, star_star]
  rw [dist_eq_norm] at hb
  linarith [h4 y hy, norm_sub_le_norm_sub_add_norm_sub
    (g' n y * star (σ (affineRescale (z' n) (ρ n) (L' n) y))) (c n) ι₀]

instance instFactExistsNeckGaugeOfDecay
    [Fact ExistsDecayingRadialGaugeOnAnnulus] [Fact AnnulusTransitionOscillationBound] [Fact AffinePullbackPropertiesHold] [Fact NeckEstimates] [Fact CurvatureGaugeCovariant]
    [Fact FactorwiseNormalizeIsSmoothRetraction] [Fact TendstoSmoothLocallyProperties] : Fact ExistsNeckGaugeOfDecay := ⟨existsNeckGaugeOfDecay⟩

end MonopoleEquations
