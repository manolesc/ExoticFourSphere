import MonopoleEquations.BubblingCompactness.LimitBundleStatements
open scoped ContDiff Topology Manifold
open Set Metric
noncomputable section
namespace MonopoleEquations
namespace IsomorphismExtensionAcrossPoints

def radialProfile (R r : ℝ) : ℝ := r + 3 * R / 2 * (1 - Real.smoothTransition ((r - R) / R))

def radialPushToAnnulus (c : RealFourSpace) (R : ℝ) (x : RealFourSpace) : RealFourSpace := c + (radialProfile R ‖x - c‖ / ‖x - c‖) • (x - c)

theorem contDiff_radialProfile (R : ℝ) : ContDiff ℝ ∞ (radialProfile R) := by
  unfold radialProfile
  exact contDiff_id.add (contDiff_const.mul (contDiff_const.sub
    (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _))))

theorem lt_radialProfile {R r : ℝ} (hR : 0 < R) (hr : 0 < r) : R < radialProfile R r := by
  unfold radialProfile
  rcases le_or_gt r R with h | h
  · rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hR.le)]
    linarith
  · have := Real.smoothTransition.le_one ((r - R) / R)
    nlinarith

theorem radialProfile_lt {R r : ℝ} (hR : 0 < R) (hr : r < 4 * R) : radialProfile R r < 4 * R := by
  unfold radialProfile
  rcases lt_or_ge r (2 * R) with h | h
  · have := Real.smoothTransition.nonneg ((r - R) / R)
    nlinarith
  · rw [Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ hR]; linarith)]
    linarith

theorem radialProfile_eq_self {R r : ℝ} (hR : 0 < R) (hr : 2 * R ≤ r) : radialProfile R r = r := by
  unfold radialProfile
  rw [Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ hR]; linarith)]
  ring

theorem contDiffOn_radialPushToAnnulus (c : RealFourSpace) (R : ℝ) : ContDiffOn ℝ ∞ (radialPushToAnnulus c R) {c}ᶜ := by
  intro x hx
  have hx' : x - c ≠ 0 := sub_ne_zero.2 hx
  have hn : ContDiffAt ℝ ∞ (fun y : RealFourSpace => ‖y - c‖) x :=
    (contDiffAt_id.sub contDiffAt_const).norm ℝ hx'
  refine ContDiffAt.contDiffWithinAt ?_
  unfold radialPushToAnnulus
  exact contDiffAt_const.add ((((contDiff_radialProfile R).contDiffAt.comp x hn).div hn
    (norm_ne_zero_iff.2 hx')).smul (contDiffAt_id.sub contDiffAt_const))

theorem norm_radialPushToAnnulus_sub {c x : RealFourSpace} {R : ℝ} (hR : 0 < R) (hx : x ≠ c) :
    ‖radialPushToAnnulus c R x - c‖ = radialProfile R ‖x - c‖ := by
  have h0 : 0 < ‖x - c‖ := norm_pos_iff.2 (sub_ne_zero.2 hx)
  have h1 : 0 < radialProfile R ‖x - c‖ := hR.trans (lt_radialProfile hR h0)
  unfold radialPushToAnnulus
  rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos h1 h0),
    div_mul_cancel₀ _ h0.ne']

theorem radialPushToAnnulus_eq_self {c x : RealFourSpace} {R : ℝ} (hR : 0 < R) (hx : 2 * R ≤ ‖x - c‖) : radialPushToAnnulus c R x = x := by
  have h0 : 0 < ‖x - c‖ := by linarith
  unfold radialPushToAnnulus
  rw [radialProfile_eq_self hR hx, div_self h0.ne', one_smul, add_sub_cancel]

variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X]

def chartClosedBall (𝒜 : FiniteAtlas X) (p : X) (ρ : ℝ) : Set X :=
  (𝒜.chart (𝒜.chartIndex p)).source ∩ 𝒜.chart (𝒜.chartIndex p) ⁻¹' closedBall (𝒜.chart (𝒜.chartIndex p) p) ρ

theorem mem_chart_chartIndex_source (𝒜 : FiniteAtlas X) (p : X) : p ∈ (𝒜.chart (𝒜.chartIndex p)).source := (𝒜.exists_mem_chart_source p).choose_spec

theorem self_mem_chartClosedBall (𝒜 : FiniteAtlas X) (p : X) {ρ : ℝ} (h : 0 ≤ ρ) : p ∈ chartClosedBall 𝒜 p ρ :=
  ⟨mem_chart_chartIndex_source 𝒜 p, by simpa using h⟩

theorem chartClosedBall_mono (𝒜 : FiniteAtlas X) (p : X) {ρ ρ' : ℝ} (h : ρ ≤ ρ') : chartClosedBall 𝒜 p ρ ⊆ chartClosedBall 𝒜 p ρ' :=
  fun _ hy => ⟨hy.1, closedBall_subset_closedBall h hy.2⟩

theorem isClosed_chartClosedBall [T2Space X] (𝒜 : FiniteAtlas X) (p : X) {ρ : ℝ}
    (h : closedBall (𝒜.chart (𝒜.chartIndex p) p) ρ ⊆ 𝒜.chartTarget (𝒜.chartIndex p)) : IsClosed (chartClosedBall 𝒜 p ρ) := by
  have : chartClosedBall 𝒜 p ρ = (𝒜.chart (𝒜.chartIndex p)).symm '' closedBall (𝒜.chart (𝒜.chartIndex p) p) ρ :=
    ((𝒜.chart (𝒜.chartIndex p)).symm_image_eq_source_inter_preimage h).symm
  rw [this]
  exact ((isCompact_closedBall _ _).image_of_continuousOn
    ((𝒜.chart (𝒜.chartIndex p)).continuousOn_symm.mono h)).isClosed

theorem exists_radii_disjoint_chartClosedBall [T2Space X] (𝒜 : FiniteAtlas X) {S : Set X} (hS : S.Finite) :
    ∃ R : X → ℝ, (∀ p, 0 < R p ∧ closedBall (𝒜.chart (𝒜.chartIndex p) p) (4 * R p) ⊆ 𝒜.chartTarget (𝒜.chartIndex p)) ∧
      ∀ p ∈ S, ∀ q ∈ S, p ≠ q → Disjoint (chartClosedBall 𝒜 p (4 * R p)) (chartClosedBall 𝒜 q (4 * R q)) := by
  obtain ⟨N, hN, hd⟩ := hS.t2_separation
  have key : ∀ p, ∃ R, 0 < R ∧ closedBall (𝒜.chart (𝒜.chartIndex p) p) (4 * R) ⊆
      (𝒜.chart (𝒜.chartIndex p)).target ∩ (𝒜.chart (𝒜.chartIndex p)).symm ⁻¹' N p := by
    intro p
    have ho : IsOpen ((𝒜.chart (𝒜.chartIndex p)).target ∩ (𝒜.chart (𝒜.chartIndex p)).symm ⁻¹' N p) :=
      (𝒜.chart (𝒜.chartIndex p)).isOpen_inter_preimage_symm (hN p).2
    have hm : 𝒜.chart (𝒜.chartIndex p) p ∈ (𝒜.chart (𝒜.chartIndex p)).target ∩ (𝒜.chart (𝒜.chartIndex p)).symm ⁻¹' N p :=
      ⟨(𝒜.chart (𝒜.chartIndex p)).map_source (mem_chart_chartIndex_source 𝒜 p), by
        simp [(𝒜.chart (𝒜.chartIndex p)).left_inv (mem_chart_chartIndex_source 𝒜 p), (hN p).1]⟩
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 ho _ hm
    exact ⟨ε / 8, by positivity, (closedBall_subset_ball (by linarith)).trans hb⟩
  choose R hR0 hRb using key
  refine ⟨R, fun p => ⟨hR0 p, fun y hy => (hRb p hy).1⟩, fun p hp q hq hpq => ?_⟩
  have sub : ∀ p, chartClosedBall 𝒜 p (4 * R p) ⊆ N p := fun p y hy => by
    have := (hRb p hy.2).2
    simpa [(𝒜.chart (𝒜.chartIndex p)).left_inv hy.1] using this
  exact Disjoint.mono (sub p) (sub q) (hd hp hq hpq)

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}

theorem exists_shared_cocycleDefect {B₁ B₂ : LiftedPrincipalBundle P 𝒜} (h : HasSameSpinAndCocycleDefect B₁ B₂) {a b c : Fin 𝒜.numCharts} {x : RealFourSpace}
    (hb : x ∈ 𝒜.overlap a b) (hc : x ∈ 𝒜.overlap a c) : ∃ z, P.IsIneffectiveCentral z ∧
      B₁.liftedTransition a b x * B₁.liftedTransition b c (𝒜.transition a b x) = z * B₁.liftedTransition a c x ∧
      B₂.liftedTransition a b x * B₂.liftedTransition b c (𝒜.transition a b x) = z * B₂.liftedTransition a c x := by
  obtain ⟨z1, hz1, e1⟩ := B₁.exists_isIneffectiveCentral_mul_eq a b c x ⟨hb, hc⟩
  obtain ⟨z2, _, e2⟩ := B₂.exists_isIneffectiveCentral_mul_eq a b c x ⟨hb, hc⟩
  have e1 := e1.self_of_nhds
  have e2 := e2.self_of_nhds
  have hd := h.cocycleDefect_eq a b c x ⟨hb, hc⟩
  rw [e1, e2, mul_assoc, mul_assoc, Unitary.mul_star_self_of_mem (B₁.liftedTransition_mem_unitary a c x hc),
    Unitary.mul_star_self_of_mem (B₂.liftedTransition_mem_unitary a c x hc), mul_one, mul_one] at hd
  exact ⟨z1, hz1, e1, by rw [e2, hd]⟩

theorem exists_shared_self_transition {B₁ B₂ : LiftedPrincipalBundle P 𝒜} (h : HasSameSpinAndCocycleDefect B₁ B₂) {a : Fin 𝒜.numCharts} {x : RealFourSpace} (hx : x ∈ 𝒜.chartTarget a) :
    ∃ z, P.IsIneffectiveCentral z ∧ B₁.liftedTransition a a x = z ∧ B₂.liftedTransition a a x = z := by
  have ho : x ∈ 𝒜.overlap a a := ⟨hx, (𝒜.chart a).map_target hx⟩
  obtain ⟨z, hz, e1, e2⟩ := exists_shared_cocycleDefect h ho ho
  have hψ : 𝒜.transition a a x = x := (𝒜.chart a).right_inv hx
  rw [hψ] at e1 e2
  have cancel : ∀ {w : SpinGaugeMonoid r s}, w ∈ unitary (SpinGaugeMonoid r s) → w * w = z * w → w = z := fun {w} hw e => by
    calc w = w * (w * star w) := by rw [Unitary.mul_star_self_of_mem hw, mul_one]
      _ = z * (w * star w) := by rw [← mul_assoc, e, mul_assoc]
      _ = z := by rw [Unitary.mul_star_self_of_mem hw, mul_one]
  exact ⟨z, hz, cancel (B₁.liftedTransition_mem_unitary a a x ho) e1, cancel (B₂.liftedTransition_mem_unitary a a x ho) e2⟩

theorem mul_gaugePart_comm_of_central {z : SpinGaugeMonoid r s} (hz : ∀ k, z * k = k * z) (u : GaugeAmbientAlgebra r s) :
    u * z.2.2 = z.2.2 * u :=
  (congrArg (fun w : SpinGaugeMonoid r s => w.2.2) (hz (1, 1, u))).symm

end IsomorphismExtensionAcrossPoints
end MonopoleEquations
