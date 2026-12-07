import MonopoleEquations.NeckSplicingLimits.NeckSegmentNormBounds
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace NeckTransportEstimates
variable {r s : ℕ}

def rescaledChartPreimage (z' : RealFourSpace) (ρ : ℝ) (L' : RealFourSpace →L[ℝ] RealFourSpace) (T : Set RealFourSpace) : Set RealFourSpace :=
  {x | L'.inverse (ρ⁻¹ • (x - z')) ∈ T}

theorem isOpen_rescaledChartPreimage {z' : RealFourSpace} {ρ : ℝ} {L' : RealFourSpace →L[ℝ] RealFourSpace} {T : Set RealFourSpace} (hT : IsOpen T) :
    IsOpen (rescaledChartPreimage z' ρ L' T) :=
  hT.preimage (by fun_prop)

theorem convex_rescaledChartPreimage {z' : RealFourSpace} {ρ : ℝ} {L' : RealFourSpace →L[ℝ] RealFourSpace} {T : Set RealFourSpace} (hT : Convex ℝ T) :
    Convex ℝ (rescaledChartPreimage z' ρ L' T) := by
  intro x hx y hy a b ha hb hab
  have e : L'.inverse (ρ⁻¹ • (a • x + b • y - z')) =
      a • L'.inverse (ρ⁻¹ • (x - z')) + b • L'.inverse (ρ⁻¹ • (y - z')) := by
    have : a • x + b • y - z' = a • (x - z') + b • (y - z') := by
      calc a • x + b • y - z' = a • x + b • y - (a + b) • z' := by rw [hab, one_smul]
        _ = _ := by module
    rw [this]
    simp only [smul_add, map_add, map_smul]
    rw [smul_comm ρ⁻¹ a, smul_comm ρ⁻¹ b]
  show L'.inverse (ρ⁻¹ • (a • x + b • y - z')) ∈ T
  rw [e]
  exact hT hx hy ha hb hab

theorem affineRescale_mem_rescaledChartPreimage {z' : RealFourSpace} {ρ : ℝ} {L' : RealFourSpace →L[ℝ] RealFourSpace} {T : Set RealFourSpace} (hL : L'.IsInvertible)
    (hρ : ρ ≠ 0) {X : RealFourSpace} (hX : X ∈ T) : affineRescale z' ρ L' X ∈ rescaledChartPreimage z' ρ L' T := by
  show L'.inverse (ρ⁻¹ • (z' + ρ • L' X - z')) ∈ T
  rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hρ, one_smul, hL.inverse_apply_self]
  exact hX

theorem rescaledChartPreimage_subset {z' : RealFourSpace} {ρ : ℝ} {L' : RealFourSpace →L[ℝ] RealFourSpace} {T T' U : Set RealFourSpace} (hL : L'.IsInvertible)
    (hρ : ρ ≠ 0) (hTT : T ⊆ T') (hm : MapsTo (affineRescale z' ρ L') T' U) : rescaledChartPreimage z' ρ L' T ⊆ U := by
  intro x hx
  have := hm (hTT hx)
  have e : affineRescale z' ρ L' (L'.inverse (ρ⁻¹ • (x - z'))) = x := by
    simp only [affineRescale, hL.self_apply_inverse, smul_smul, mul_inv_cancel₀ hρ, one_smul, add_sub_cancel]
  rwa [e] at this

theorem segment_subset_of_forall_add_smul_sub_mem {x y : RealFourSpace} {O : Set RealFourSpace} (h : ∀ t ∈ Icc (0 : ℝ) 1, x + t • (y - x) ∈ O) :
    segment ℝ x y ⊆ O := by
  rw [segment_eq_image']
  rintro _ ⟨t, ht, rfl⟩
  exact h t ht

theorem mem_annulus {z x : RealFourSpace} {a b : ℝ} (h1 : a < ‖x - z‖) (h2 : ‖x - z‖ < b) : x ∈ annulus z a b := by
  refine ⟨?_, ?_⟩
  · rw [mem_ball, dist_eq_norm]; exact h2
  · rw [mem_closedBall, dist_eq_norm]; exact not_le.2 h1

theorem norm_transport_across_neck_sub_le [Fact SegmentTransportProperties] [Fact CurvatureGaugeCovariant] {A : GaugePotential r s} {C : Set RealFourSpace} (hCo : IsOpen C)
    (hCc : Convex ℝ C) (hAC : ContDiffOn ℝ ∞ A C) {σ : RealFourSpace → GaugeAmbientAlgebra r s} {z y x1 w q p : RealFourSpace}
    {R lam δ ρ η θ c Cs : ℝ} (hθ : 0 < θ) (hRl : 0 < R * lam) (hδρ : 0 < δ * ρ) (hη : 0 ≤ η)
    (hSI : ∀ (z x y : RealFourSpace) (a b : ℝ), 0 < a → 0 < b → (∀ σ ∈ Icc (0 : ℝ) 1, a ≤ ‖x + σ • (y - x) - z‖ ∧
      ‖x + σ • (y - x) - z‖ ≤ b ∧ c * (‖x - z‖ + σ * ‖y - x‖) ≤ ‖x + σ • (y - x) - z‖) →
      (∫ σ in (0 : ℝ)..1, ‖y - x‖ * (neckWeight θ a b ‖x + σ • (y - x) - z‖ / ‖x + σ • (y - x) - z‖)) ≤ Cs)
    (hσ : IsSmoothUnitaryOn σ (annulus z (R * lam) (δ * ρ)))
    (hσA : ∀ x ∈ annulus z (R * lam) (δ * ρ), ‖gaugeTransform Frame.flat σ A x‖ ≤
      η * neckWeight θ (R * lam) (δ * ρ) ‖x - z‖ / ‖x - z‖)
    (hy : y ∈ C) (hx1 : x1 ∈ C) (hw : w ∈ C) (hq : q ∈ C) (hp : p ∈ C)
    (hx1s : x1 ∈ segment ℝ w y) (hqs : q ∈ segment ℝ p w)
    (hg1 : ∀ t ∈ Icc (0 : ℝ) 1, R * lam < ‖x1 + t • (w - x1) - z‖ ∧ ‖x1 + t • (w - x1) - z‖ < δ * ρ ∧
      c * (‖x1 - z‖ + t * ‖w - x1‖) ≤ ‖x1 + t • (w - x1) - z‖)
    (hg2 : ∀ t ∈ Icc (0 : ℝ) 1, R * lam < ‖w + t • (q - w) - z‖ ∧ ‖w + t • (q - w) - z‖ < δ * ρ ∧
      c * (‖w - z‖ + t * ‖q - w‖) ≤ ‖w + t • (q - w) - z‖)
    {gY gY1 gQ gY' b1 b2 b6 V Pi ι₀ : GaugeAmbientAlgebra r s} (u1 : gY ∈ unitary (GaugeAmbientAlgebra r s))
    (u2 : gY1 ∈ unitary (GaugeAmbientAlgebra r s)) (u6 : gQ ∈ unitary (GaugeAmbientAlgebra r s)) (u7 : gY' ∈ unitary (GaugeAmbientAlgebra r s))
    (w1 : b1 ∈ unitary (GaugeAmbientAlgebra r s)) (w2 : b2 ∈ unitary (GaugeAmbientAlgebra r s)) (w6 : b6 ∈ unitary (GaugeAmbientAlgebra r s))
    (hV : V ∈ unitary (GaugeAmbientAlgebra r s)) (hι₀ : ι₀ ∈ unitary (GaugeAmbientAlgebra r s)) {e1 e2 e5 e6 e7 e8 : ℝ}
    (h1 : ‖gY * segmentParallelTransport A x1 y * star gY1 - b1‖ ≤ e1) (h2 : ‖gY1 * star (σ x1) - b2‖ ≤ e2)
    (h5 : ‖σ q * star gQ - star ι₀‖ ≤ e5) (h6 : ‖gQ * segmentParallelTransport A p q * star gY' - b6‖ ≤ e6)
    (h7 : ‖b1 * b2 - V‖ ≤ e7) (h8 : ‖b6 - Pi‖ ≤ e8) :
    ‖gY * segmentParallelTransport A w y * segmentParallelTransport A p w * star gY' - V * star ι₀ * Pi‖ ≤
      e1 + e2 + 2 * (η * Cs) + 2 * (η * Cs) + e5 + e6 + e7 + e8 := by
  have hP := (Fact.out : SegmentTransportProperties) r s C A hCo hCc hAC
  have ewy : segmentParallelTransport A w y = segmentParallelTransport A x1 y * segmentParallelTransport A w x1 := (hP.1 w hw y hy).2.2.2 x1 hx1s
  have epw : segmentParallelTransport A p w = segmentParallelTransport A q w * segmentParallelTransport A p q := (hP.1 p hp w hw).2.2.2 q hqs
  have hO : IsOpen (annulus z (R * lam) (δ * ρ)) := isOpen_ball.sdiff isClosed_closedBall
  have hOC : IsOpen (annulus z (R * lam) (δ * ρ) ∩ C) := hO.inter hCo
  have hGC := ((Fact.out : CurvatureGaugeCovariant) r s Frame.flat (annulus z (R * lam) (δ * ρ) ∩ C) A σ
    ⟨hOC, contDiffOn_const, fun _ _ => ⟨ContinuousLinearEquiv.refl ℝ RealFourSpace, rfl⟩⟩ (hAC.mono inter_subset_right)
    ⟨hσ.contDiffOn.mono inter_subset_left, fun x hx => hσ.mem_unitary x hx.1⟩).1
  have nk : ∀ a b : RealFourSpace, a ∈ C → b ∈ C → (∀ t ∈ Icc (0 : ℝ) 1, R * lam < ‖a + t • (b - a) - z‖ ∧
      ‖a + t • (b - a) - z‖ < δ * ρ ∧ c * (‖a - z‖ + t * ‖b - a‖) ≤ ‖a + t • (b - a) - z‖) →
      ‖σ a * segmentParallelTransport A b a * star (σ b) - 1‖ ≤ 2 * (η * Cs) := by
    intro a b ha hb hg
    have hsA : segment ℝ a b ⊆ annulus z (R * lam) (δ * ρ) :=
      segment_subset_of_forall_add_smul_sub_mem fun t ht => mem_annulus (hg t ht).1 (hg t ht).2.1
    have hsC : segment ℝ a b ⊆ C := hCc.segment_subset ha hb
    refine norm_gauge_conj_segmentParallelTransport_sub_one_le hO hσ hsA (hAC.continuousOn.mono hsC)
      (hGC.continuousOn.mono (subset_inter hsA hsC)) hθ hRl hη (fun t ht => (hg t ht).1.le)
      (hSI z a b (R * lam) (δ * ρ) hRl hδρ fun t ht => ⟨(hg t ht).1.le, (hg t ht).2.1.le, (hg t ht).2.2⟩)
      (fun t ht => hσA _ (mem_annulus (hg t ht).1 (hg t ht).2.1))
  have h3 := nk x1 w hx1 hw hg1
  have h4 := nk w q hw hq hg2
  have hmem : ∀ x, (∀ t ∈ Icc (0 : ℝ) 1, R * lam < ‖x + t • (w - x) - z‖ ∧ ‖x + t • (w - x) - z‖ < δ * ρ ∧
      c * (‖x - z‖ + t * ‖w - x‖) ≤ ‖x + t • (w - x) - z‖) → x ∈ annulus z (R * lam) (δ * ρ) ∧
      w ∈ annulus z (R * lam) (δ * ρ) := by
    intro x hg
    have a0 := hg 0 ⟨le_rfl, zero_le_one⟩
    have a1 := hg 1 ⟨zero_le_one, le_rfl⟩
    simp only [zero_smul, add_zero, one_smul, add_sub_cancel] at a0 a1
    exact ⟨mem_annulus a0.1 a0.2.1, mem_annulus a1.1 a1.2.1⟩
  have hx1a := (hmem x1 hg1).1
  have hwa := (hmem x1 hg1).2
  have hqa : q ∈ annulus z (R * lam) (δ * ρ) := by
    have a1 := hg2 1 ⟨zero_le_one, le_rfl⟩
    simp only [one_smul, add_sub_cancel] at a1
    exact mem_annulus a1.1 a1.2.1
  rw [ewy, epw]
  exact norm_conj_product_sub_le_sum gY gY1 (σ x1) (σ w) (σ q) gQ gY' (segmentParallelTransport A x1 y) (segmentParallelTransport A w x1) (segmentParallelTransport A q w) (segmentParallelTransport A p q)
    b1 b2 (star ι₀) b6 V Pi u1 u2 (hσ.mem_unitary _ hx1a) (hσ.mem_unitary _ hwa) (hσ.mem_unitary _ hqa) u6 u7
    (hP.1 x1 hx1 y hy).1 (hP.1 w hw x1 hx1).1 (hP.1 q hq w hw).1 (hP.1 p hp q hq).1 w1 w2
    (Unitary.star_mem hι₀) w6 e1 e2 _ _ e5 e6 e7 e8 h1 h2 h3 h4 h5 h6 h7 h8 (norm_le_one_of_mem_unitary hV)
    (norm_le_one_of_mem_unitary (Unitary.star_mem hι₀))

end NeckTransportEstimates
end MonopoleEquations
