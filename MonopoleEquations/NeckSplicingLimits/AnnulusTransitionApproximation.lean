import MonopoleEquations.NeckSplicingLimits.AffineRescaleGaugeTransform
open scoped ContDiff Topology
open Metric Filter Set
noncomputable section
namespace MonopoleEquations.AffineRescaleGaugeConvergence
variable {r s : ℕ} {ι : Type} {l : Filter ι} {A : ι → GaugePotential r s} {z z' : ι → RealFourSpace} {lam ρ : ι → ℝ}
  {L L' : ι → RealFourSpace →L[ℝ] RealFourSpace} {g g' : ι → RealFourSpace → GaugeAmbientAlgebra r s}

theorem eventually_norm_gaugeTransform_affinePullback_sub_le [Fact TendstoSmoothLocallyProperties] {W Q : Set RealFourSpace} {A' : GaugePotential r s} (h : TendstoGaugedAffinePullback l A z lam L g W A')
    (hQ : IsCompact Q) (hW : Q ⊆ W) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n in l, IsSmoothUnitaryOn (g n) Q ∧ ∀ y ∈ Q,
      ‖gaugeTransform Frame.flat (g n) (affinePullback (A n) (z n) (lam n) (L n)) y - A' y‖ ≤ ε := by
  have h1 := ((((Fact.out : TendstoSmoothLocallyProperties) ι RealFourSpace _ W _ A').1 l h.2).2.2.2.1 Q hW hQ).1
  filter_upwards [eventually_isSmoothUnitaryOn_of_isCompact h.1 hQ hW, Metric.tendstoUniformlyOn_iff.1 h1 ε hε] with n a b
  exact ⟨a, fun y hy => by rw [← dist_eq_norm, dist_comm]; exact (b y hy).le⟩

theorem div_sq_add_div_le_div {D M R t ε : ℝ} (hM : 0 < M) (hR : 0 < R) (ht : R / M ≤ t)
    (h : 8 * |D| * M ^ 3 ≤ R * ε) : D / t ^ 2 + ε / (8 * M * R) ≤ ε / (4 * M * R) := by
  have a3 : D / t ^ 2 ≤ ε / (8 * M * R) := by
    calc D / t ^ 2 ≤ |D| / (R / M) ^ 2 := by
          gcongr
          exact le_abs_self _
      _ ≤ _ := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          field_simp
          nlinarith
  have a5 : ε / (4 * M * R) = ε / (8 * M * R) + ε / (8 * M * R) := by field_simp; ring
  linarith

theorem norm_mul_star_mul_sub_eq [Fact FactorwiseNormalizeIsSmoothRetraction] {u c : GaugeAmbientAlgebra r s} (hu : u ∈ unitary (GaugeAmbientAlgebra r s)) (hc : c ∈ unitary (GaugeAmbientAlgebra r s))
    (a b : GaugeAmbientAlgebra r s) : ‖a * star (c * b) - u‖ = ‖star u * a * star b - c‖ := by
  have hN := ((Fact.out : FactorwiseNormalizeIsSmoothRetraction) r s).2.1
  have e : a * star (c * b) - u = u * ((star u * a * star b - c) * star c) := by
    rw [sub_mul, (Unitary.mem_iff.1 hc).2, mul_sub, mul_one, star_mul]
    simp only [← mul_assoc, (Unitary.mem_iff.1 hu).2, one_mul]
  rw [e, ((hN _ hu).2.2 _).1, ((hN _ (Unitary.star_mem hc)).2.2 _).2]

theorem norm_gaugeTransform_mul_le [Fact CurvatureGaugeCovariant] {T : Set RealFourSpace} (hT : IsOpen T) {P Q : GaugePotential r s} {u w : RealFourSpace → GaugeAmbientAlgebra r s}
    (hP : ContDiffOn ℝ ∞ P T) (hu : IsSmoothUnitaryOn u T) (hw : IsSmoothUnitaryOn w T) {y : RealFourSpace} (hy : y ∈ T) :
    ‖gaugeTransform Frame.flat (fun y => u y * w y) P y‖ ≤
      ‖gaugeTransform Frame.flat u Q y‖ + ‖gaugeTransform Frame.flat w P y - Q y‖ := by
  rw [← ((Fact.out : CurvatureGaugeCovariant) r s Frame.flat T _ w (flat_isSmoothOn hT) hP hw).2.2.2.1 _ hu hy,
    ← norm_gaugeTransform_sub_gaugeTransform (hu.2 y hy)]
  exact norm_le_norm_add_norm_sub' _ _

theorem exists_inner_annulus_transition_near_clutchingMap [Fact TendstoSmoothLocallyProperties] [Fact CurvatureGaugeCovariant] [Fact AnnulusTransitionOscillationBound] [Fact AffinePullbackPropertiesHold] [Fact FactorwiseNormalizeIsSmoothRetraction]
    {v : TwoChartConnection r s} {K : Set RealFourSpace} (hv : v.IsSmoothAntiSelfDual) (hK : K.Finite) (h : TendstoGaugedAffinePullback l A z lam L g Kᶜ v.potential) {M : ℝ}
    (hM : 0 < M) (Λ : ℝ) {η : ℝ} (hη : 0 < η) : ∃ ε > 0, ∃ R₁ : ℝ, ∀ R ≥ R₁, ∀ᶠ n in l, 0 < lam n →
      IsBoundedInvertible M (L n) → ContDiffOn ℝ ∞ (A n) (annulus (z n) (R * lam n) (Λ * (R * lam n))) →
      ∀ σ, IsSmoothUnitaryOn σ (annulus (z n) (R * lam n) (Λ * (R * lam n))) →
      (∀ x ∈ annulus (z n) (R * lam n) (Λ * (R * lam n)),
        ‖gaugeTransform Frame.flat σ (A n) x‖ ≤ ε / (R * lam n)) →
      ∃ c ∈ unitary (GaugeAmbientAlgebra r s), ∀ y, affineRescale (z n) (lam n) (L n) y ∈
        annulus (z n) (R * lam n) (Λ * (R * lam n)) →
        ‖g n y * star (c * σ (affineRescale (z n) (lam n) (L n) y)) - v.clutchingMap y‖ ≤ η := by
  obtain ⟨C, hC, H⟩ := exists_unitary_near_transition_on_annulus r s Λ
  obtain ⟨D, hD⟩ := ((Fact.out : AffinePullbackPropertiesHold) r s 0 0 0 0).2.2.2.2.2.2.2 v hv
  obtain ⟨k, hk⟩ := hK.isBounded.subset_ball 0
  set ε := η / C with hεd
  have hε : 0 < ε := div_pos hη hC
  refine ⟨ε, hε, max (M * max k 1) (8 * |D| * M ^ 3 / ε), fun R hR => ?_⟩
  have hR1 : max k 1 ≤ R / M := by
    rw [le_div_iff₀ hM, mul_comm]; exact (le_max_left _ _).trans hR
  have hR2 : 8 * |D| * M ^ 3 ≤ R * ε := (div_le_iff₀ hε).1 ((le_max_right _ _).trans hR)
  have hR0 : 0 < R := by
    have : 0 < R / M := lt_of_lt_of_le one_pos ((le_max_right _ _).trans hR1)
    exact (div_pos_iff_of_pos_right hM).1 this
  have hQ : IsCompact (closedBall (0 : RealFourSpace) (M * (Λ * R)) \ ball 0 (R / M)) :=
    (isCompact_closedBall _ _).diff isOpen_ball
  have hQK : closedBall (0 : RealFourSpace) (M * (Λ * R)) \ ball 0 (R / M) ⊆ Kᶜ := fun y hy hyK =>
    hy.2 (ball_subset_ball ((le_max_left _ _).trans hR1) (hk hyK))
  filter_upwards [eventually_norm_gaugeTransform_affinePullback_sub_le h hQ hQK (ε := ε / (8 * M * R)) (by positivity)] with n hn hl hL hA σ hσ bσ
  set S := annulus (z n) (R * lam n) (Λ * (R * lam n)) with hSd
  set T := affineRescale (z n) (lam n) (L n) ⁻¹' S with hTd
  have hT : IsOpen T := (isOpen_annulus _ _ _).preimage contDiff_affineRescale.continuous
  have e0 : affineRescale (z n) (lam n) (L n) 0 = z n := by simp [affineRescale]
  have hlow : ∀ y ∈ T, R / M ≤ ‖y‖ := fun y hy => by
    have h1 := norm_affineRescale_sub_le (z := z n) hl hL y 0
    rw [e0, sub_zero] at h1
    have h2 := (mem_annulus.1 (mem_preimage.1 hy)).1.trans_le h1
    rw [div_le_iff₀ hM]
    nlinarith
  have hTQ : T ⊆ closedBall (0 : RealFourSpace) (M * (Λ * R)) \ ball 0 (R / M) := fun y hy => by
    have h1 := mul_norm_sub_le_norm_affineRescale_sub (z := z n) hl hL y 0
    rw [e0, sub_zero] at h1
    have h2 := mul_le_mul_of_nonneg_left (mem_annulus.1 (mem_preimage.1 hy)).2.le hM.le
    refine ⟨mem_closedBall_zero_iff.2 (le_of_mul_le_mul_left ?_ hl), by simpa using hlow y hy⟩
    nlinarith
  have h1 : ∀ y ∈ T, 1 ≤ ‖y‖ := fun y hy => ((le_max_right _ _).trans hR1).trans (hlow y hy)
  have h0 : ∀ y ∈ T, y ≠ 0 := fun y hy e => by have := h1 y hy; rw [e, norm_zero] at this; linarith
  have hg : IsSmoothUnitaryOn (g n) T := isSmoothUnitaryOn_mono hn.1 hTQ
  have hvg : IsSmoothUnitaryOn v.clutchingMap T := ⟨hv.isClutchingMap.1.mono h0, fun y hy => hv.isClutchingMap.2 y (h0 y hy)⟩
  have hap := ((Fact.out : AffinePullbackPropertiesHold) r s (A n) (z n) (lam n) (L n)).2.2.2.2.1 S hA
  obtain ⟨c, hc, hb⟩ := H (A n) σ (fun y => star (v.clutchingMap y) * g n y) (z n) (z n) (R * lam n) (lam n) M
    (ε / (4 * M * R)) ε (L n) (by positivity) hl hL hA hσ (isSmoothUnitaryOn_mul (isSmoothUnitaryOn_star hvg) hg) bσ (fun y hy =>
      (norm_gaugeTransform_mul_le hT hap (isSmoothUnitaryOn_star hvg) hg hy).trans ((add_le_add (hD y (h1 y hy)) (hn.2 y (hTQ hy))).trans
        (div_sq_add_div_le_div hM hR0 (hlow y hy) hR2))) (le_of_eq (by field_simp))
  refine ⟨c, hc, fun y hy => ?_⟩
  rw [norm_mul_star_mul_sub_eq (hvg.2 y hy) hc]
  exact (hb y hy).trans (le_of_eq (by rw [hεd]; field_simp))

theorem exists_outer_annulus_transition_near_unitary [Fact TendstoSmoothLocallyProperties] [Fact CurvatureGaugeCovariant] [Fact AnnulusTransitionOscillationBound] [Fact AffinePullbackPropertiesHold]
    {U W K' : Set RealFourSpace} {L₀ L₀' : RealFourSpace →L[ℝ] RealFourSpace} {att : RealFourSpace} {A' : GaugePotential r s}
    (hE : AttachedChart l U A z lam L L₀ z' ρ L' L₀' W att) (hK : K'.Finite)
    (h : TendstoGaugedAffinePullback l A z' ρ L' g' (W \ K') A') (hA' : ContDiffOn ℝ ∞ A' W) {Λ : ℝ} (hΛ : 1 ≤ Λ) {η : ℝ}
    (hη : 0 < η) : ∃ ε > 0, ∃ δ₁ > 0, ∀ δ ∈ Ioc 0 δ₁, ∀ᶠ n in l,
      ContDiffOn ℝ ∞ (A n) (ball (z n) (δ * ρ n)) ∧
      ∀ σ, IsSmoothUnitaryOn σ (annulus (z n) (δ * ρ n / Λ) (δ * ρ n)) →
      (∀ x ∈ annulus (z n) (δ * ρ n / Λ) (δ * ρ n), ‖gaugeTransform Frame.flat σ (A n) x‖ ≤ ε / (δ * ρ n / Λ)) →
      ∃ c ∈ unitary (GaugeAmbientAlgebra r s), ∀ y, affineRescale (z' n) (ρ n) (L' n) y ∈ annulus (z n) (δ * ρ n / Λ) (δ * ρ n) →
        ‖g' n y * star (σ (affineRescale (z' n) (ρ n) (L' n) y)) - c‖ ≤ η := by
  obtain ⟨C, hC, H⟩ := exists_unitary_near_transition_on_annulus r s Λ
  obtain ⟨M₀, hM₀⟩ := exists_eventually_isBoundedInvertible_of_tendsto hE.tendsto_linear_isInvertible.2.2.1 hE.tendsto_linear_isInvertible.2.2.2
  have hG := hM₀ (max M₀ 1) (le_max_left _ _)
  have hM : 0 < max M₀ 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  generalize max M₀ 1 = M at hG hM
  obtain ⟨Y, hY, hzY⟩ := hE.exists_tendsto_center
  have hO : IsOpen (W \ (K' \ {att})) := hE.isOpen_and_isOpen_and_mem.2.1.sdiff (hK.subset sdiff_subset).isClosed
  obtain ⟨τ, hτ, hτO⟩ := nhds_basis_closedBall.mem_iff.1 (hO.mem_nhds ⟨hE.isOpen_and_isOpen_and_mem.2.2, fun h => h.2 rfl⟩)
  have hτW : closedBall att τ ⊆ W := fun y hy => (hτO hy).1
  obtain ⟨B, hB⟩ := (isCompact_closedBall att τ).exists_bound_of_continuousOn
    (hA'.continuousOn.mono hτW)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB att (mem_closedBall_self hτ.le))
  set ε := η / C with hεd
  have hε : 0 < ε := div_pos hη hC
  have hΛ0 : 0 < Λ := by linarith
  refine ⟨ε, hε, min (τ / (2 * M)) (ε / (4 * M * (B + 1))), by positivity, fun δ ⟨hδ, hδ1⟩ => ?_⟩
  have d1 : δ * (2 * M) ≤ τ := (le_div_iff₀ (by positivity)).1 (hδ1.trans (min_le_left _ _))
  have d2 : δ * (4 * M * (B + 1)) ≤ ε := (le_div_iff₀ (by positivity)).1 (hδ1.trans (min_le_right _ _))
  set κ := δ / (2 * Λ * M) with hκd
  have hκ : 0 < κ := by positivity
  have hQ : IsCompact (closedBall att τ \ ball att κ) := (isCompact_closedBall _ _).diff isOpen_ball
  have hQK : closedBall att τ \ ball att κ ⊆ W \ K' := fun y hy => ⟨hτW hy.1, fun hyK =>
    (hτO hy.1).2 ⟨hyK, fun e => hy.2 (by rw [mem_singleton_iff.1 e]; exact mem_ball_self hκ)⟩⟩
  filter_upwards [eventually_norm_gaugeTransform_affinePullback_sub_le h hQ hQK one_pos, hG, hzY, hE.eventually_contDiffOn, hE.eventually_scale_pos,
    hE.eventually_mapsTo_of_isCompact _ hτW (isCompact_closedBall _ _),
    hY.eventually (ball_mem_nhds att (lt_min hκ (half_pos hτ)))] with n hn hL hz hA hp hm hy0
  have hl := hp.2.1
  rw [dist_eq_norm, lt_min_iff] at hy0
  have hup : ∀ y, ‖affineRescale (z' n) (ρ n) (L' n) y - z n‖ < δ * ρ n → y ∈ closedBall att τ := fun y hy => by
    have h1 := mul_norm_sub_le_norm_affineRescale_sub (z := z' n) hl hL y (Y n)
    rw [← hz] at h1
    have h2 : ‖y - Y n‖ ≤ M * δ := le_of_mul_le_mul_left
      (by nlinarith [mul_le_mul_of_nonneg_left hy.le hM.le]) hl
    have h3 := norm_sub_le_norm_sub_add_norm_sub y (Y n) att
    rw [mem_closedBall, dist_eq_norm]
    linarith [hy0.2]
  have hsm : ContDiffOn ℝ ∞ (A n) (ball (z n) (δ * ρ n)) := hA.mono fun x hx => by
    have := hm (hup (affineInverse (z' n) (ρ n) (L' n) x) (by
      rw [affineRescale_affineInverse hl hL.1]; rwa [mem_ball, dist_eq_norm] at hx))
    rwa [affineRescale_affineInverse hl hL.1] at this
  refine ⟨hsm, fun σ hσ bσ => ?_⟩
  have hTQ : affineRescale (z' n) (ρ n) (L' n) ⁻¹' annulus (z n) (δ * ρ n / Λ) (δ * ρ n) ⊆
      closedBall att τ \ ball att κ := fun y hy => ⟨hup y (mem_annulus.1 (mem_preimage.1 hy)).2, fun hb => by
    have h1 := norm_affineRescale_sub_le (z := z' n) hl hL y (Y n)
    rw [← hz] at h1
    have h2 := (mem_annulus.1 (mem_preimage.1 hy)).1.trans_le h1
    have h3 := norm_sub_le_norm_sub_add_norm_sub y att (Y n)
    rw [mem_ball, dist_eq_norm] at hb
    rw [norm_sub_rev att] at h3
    have h4 : δ * ρ n / Λ = ρ n * (M * (2 * κ)) := by rw [hκd]; field_simp
    rw [h4] at h2
    have h5 := lt_of_mul_lt_mul_left (lt_of_mul_lt_mul_left h2 hl.le) hM.le
    linarith [hy0.1]⟩
  have e : Λ * (δ * ρ n / Λ) = δ * ρ n := by field_simp
  have H' := H (A n) σ (g' n) (z n) (z' n) (δ * ρ n / Λ) (ρ n) M (B + 1) ε (L' n) (by positivity) hl hL
  rw [e] at H'
  obtain ⟨c, hc, hb⟩ := H' (hsm.mono sdiff_subset) hσ (isSmoothUnitaryOn_mono hn.1 hTQ) bσ (fun y hy => by
      have a4 := norm_le_norm_add_norm_sub' (gaugeTransform Frame.flat (g' n)
        (affinePullback (A n) (z' n) (ρ n) (L' n)) y) (A' y)
      linarith [hn.2 y (hTQ hy), hB y (hTQ hy).1]) (by
      have : δ * ρ n / Λ ≤ δ * ρ n := div_le_self (by positivity) hΛ
      calc _ ≤ 4 * M * (B + 1) * (δ * ρ n) := by gcongr
        _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right d2 hl.le])
  exact ⟨c, hc, fun y hy => (hb y hy).trans (le_of_eq (by rw [hεd]; field_simp))⟩

end MonopoleEquations.AffineRescaleGaugeConvergence
