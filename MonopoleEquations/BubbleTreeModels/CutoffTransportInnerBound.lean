import MonopoleEquations.BubbleTreeModels.ProductPairingLocalBound
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion NNReal ENNReal
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations.MomentDistControlledDependence

variable {r s : ℕ}

theorem abs_cutoff_mul_inner_transport_sub_le {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (P : QuaternionicRepresentation r s V) (hPC : SegmentParallelTransportProperties)
    {K0 H : Set RealFourSpace} (hK0H : segmentsBetween K0 ⊆ H) {rt : RealFourSpace → ℝ} (hrt1 : ∀ w, |rt w| ≤ 1)
    {Lrt : ℝ} (hLrt : 0 ≤ Lrt) (hrtl : ∀ w w', |rt w - rt w'| ≤ Lrt * ‖w - w'‖)
    {A A' : GaugePotential r s} {u u' : RealFourSpace → V} {MA Mu RK Ru Ca d Lk : ℝ} (hd : 0 ≤ d) (hLk : 0 ≤ Lk)
    (hA : ∀ p ∈ H, ∀ p' ∈ H, ‖A p‖ ≤ MA ∧ ‖A p - A' p'‖ ≤ MA * (d + ‖p - p'‖))
    (hAc : ContinuousOn A H) (hAc' : ContinuousOn A' H)
    (hu : ∀ p ∈ H, ∀ p' ∈ H, ‖u p‖ ≤ Mu ∧ ‖u p - u' p'‖ ≤ Mu * (d + ‖p - p'‖)) (hu' : ∀ p ∈ H, ‖u' p‖ ≤ Mu)
    (hRK : ∀ w ∈ K0, ‖w‖ ≤ RK) (hRu : ∀ q ∈ unitary (GaugeAmbientAlgebra r s), ‖q‖ ≤ Ru)
    (hCa0 : 0 ≤ Ca) (hCab : ∀ a ∈ closedBall (0 : GaugeAmbientAlgebra r s) Ru, ‖P.groupAction a‖ ≤ Ca)
    (hCal : ∀ a ∈ closedBall (0 : GaugeAmbientAlgebra r s) Ru, ∀ a' ∈ closedBall (0 : GaugeAmbientAlgebra r s) Ru, ‖P.groupAction a - P.groupAction a'‖ ≤ Ca * ‖a - a'‖)
    {y w w' : RealFourSpace} (hy : y ∈ K0) (hwK : rt w ≠ 0 → w ∈ K0) (hwK' : rt w' ≠ 0 → w' ∈ K0)
    (hww : ‖w - w'‖ ≤ Lk * d) (g : GaugeGroup r s) (v : V) :
    |rt w * ⟪v, P.groupAction (star (segmentParallelTransport A y w * g.1)) (u w)⟫ - rt w' * ⟪v, P.groupAction (star (segmentParallelTransport A' y w' * g.1)) (u' w')⟫| ≤
      2 * max 1 (‖v‖ * (Ca * Mu)) * (Lrt * Lk + ‖v‖ * (Ca * (2 * (4 * (MA * Lk + 2 * RK * (MA * (1 + Lk))))) * Ru
        * Mu + Ca * (Mu * (1 + Lk)))) * d := by
  have hMA : ∀ {p}, p ∈ H → 0 ≤ MA := fun hp => (norm_nonneg _).trans (hA _ hp _ hp).1
  have hMu : ∀ {p}, p ∈ H → 0 ≤ Mu := fun hp => (norm_nonneg _).trans (hu _ hp _ hp).1
  have hyH : y ∈ H := hK0H (mem_segmentsBetween_self hy)
  have hRK0 : 0 ≤ RK := (norm_nonneg _).trans (hRK y hy)
  have hRu0 : 0 ≤ Ru := (norm_nonneg _).trans (hRu 1 (one_mem _))
  have hMA0 := hMA hyH
  have hMu0 := hMu hyH
  refine norm_smul_sub_smul_le_of_ne_zero (E := ℝ) (by positivity) hd ?_ ((hrt1 w').trans (le_max_left _ _)) ?_ ?_ ?_
  · refine (hrtl w w').trans ?_
    have : Lrt * ‖w - w'‖ ≤ Lrt * (Lk * d) := mul_le_mul_of_nonneg_left hww hLrt
    have : 0 ≤ ‖v‖ * (Ca * (2 * (4 * (MA * Lk + 2 * RK * (MA * (1 + Lk))))) * Ru * Mu + Ca * (Mu * (1 + Lk))) * d := by
      positivity
    nlinarith
  · intro h
    have hw : w ∈ K0 := hwK h
    have hs := segmentParallelTransport_mem_unitary hPC (hAc.mono ((segment_subset_segmentsBetween hy hw).trans hK0H))
    rw [Real.norm_eq_abs]
    refine (abs_real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)).trans (le_max_right _ _))
    refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul (hCab _ (mem_closedBall_zero_iff.2
      (hRu _ (Unitary.star_mem (mul_mem hs g.2))))) (hu _ (hK0H (mem_segmentsBetween_self hw)) _ (hK0H (mem_segmentsBetween_self hw))).1
      (norm_nonneg _) hCa0)
  · intro h
    have hw : w' ∈ K0 := hwK' h
    have hs := segmentParallelTransport_mem_unitary hPC (hAc'.mono ((segment_subset_segmentsBetween hy hw).trans hK0H))
    rw [Real.norm_eq_abs]
    refine (abs_real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)).trans (le_max_right _ _))
    refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul (hCab _ (mem_closedBall_zero_iff.2
      (hRu _ (Unitary.star_mem (mul_mem hs g.2))))) (hu' _ (hK0H (mem_segmentsBetween_self hw))) (norm_nonneg _) hCa0)
  · intro h h'
    have hw : w ∈ K0 := hwK h
    have hw' : w' ∈ K0 := hwK' h'
    have c1 := hAc.mono ((segment_subset_segmentsBetween hy hw).trans hK0H)
    have c2 := hAc'.mono ((segment_subset_segmentsBetween hy hw').trans hK0H)
    have hs := segmentParallelTransport_mem_unitary hPC c1
    have hs' := segmentParallelTransport_mem_unitary hPC c2
    have hG := groupAction_star_mul_sub_le P hCal hCab (g := g.1) (hRu _ (Unitary.star_mem (mul_mem hs g.2)))
      (hRu _ (Unitary.star_mem (mul_mem hs' g.2))) v (u w) (u' w')
    have hp := norm_parallelTransport_sub_le hPC (MA := MA) (R := 2 * RK) (d := d) c1 c2
      (fun σ hσ => (hA _ (hK0H (add_smul_sub_mem_segmentsBetween hy hw hσ)) _ (hK0H (add_smul_sub_mem_segmentsBetween hy hw hσ))).1)
      (fun σ hσ => by
        refine (hA _ (hK0H (add_smul_sub_mem_segmentsBetween hy hw hσ)) _ (hK0H (add_smul_sub_mem_segmentsBetween hy hw' hσ))).2.trans ?_
        refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) hMA0
        have : y + σ • (w - y) - (y + σ • (w' - y)) = σ • (w - w') := by module
        rw [this, norm_smul, Real.norm_eq_abs, abs_of_nonneg hσ.1]
        exact mul_le_of_le_one_left (norm_nonneg _) hσ.2)
      (by have := norm_sub_le w' y; linarith [hRK w' hw', hRK y hy])
    have hg : ‖g.1‖ ≤ Ru := hRu _ g.2
    have hu1 := (hu _ (hK0H (mem_segmentsBetween_self hw)) _ (hK0H (mem_segmentsBetween_self hw'))).1
    have hu2 := (hu _ (hK0H (mem_segmentsBetween_self hw)) _ (hK0H (mem_segmentsBetween_self hw'))).2
    rw [Real.norm_eq_abs]
    refine hG.trans ?_
    have e1 : ‖segmentParallelTransport A y w - segmentParallelTransport A' y w'‖ ≤ 2 * (4 * (MA * Lk + 2 * RK * (MA * (1 + Lk)))) * d := by
      refine hp.trans ?_
      have a1 : MA * ‖w - w'‖ ≤ MA * (Lk * d) := mul_le_mul_of_nonneg_left hww hMA0
      have a2 : 2 * RK * (MA * (d + ‖w - w'‖)) ≤ 2 * RK * (MA * (d + Lk * d)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) hMA0) (by positivity)
      nlinarith
    have e2 : ‖u w - u' w'‖ ≤ Mu * (1 + Lk) * d := by
      refine hu2.trans ?_
      have := mul_le_mul_of_nonneg_left (show d + ‖w - w'‖ ≤ (1 + Lk) * d by linarith) hMu0
      linarith
    set Lp := 2 * (4 * (MA * Lk + 2 * RK * (MA * (1 + Lk))))
    have e3 : Ca * (‖segmentParallelTransport A y w - segmentParallelTransport A' y w'‖ * ‖g.1‖) * ‖u w‖ ≤ Ca * (Lp * d * Ru) * Mu :=
      mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul e1 hg (norm_nonneg _) (by positivity)) hCa0) hu1
        (norm_nonneg _) (by positivity)
    have e4 : Ca * ‖u w - u' w'‖ ≤ Ca * (Mu * (1 + Lk) * d) := mul_le_mul_of_nonneg_left e2 hCa0
    have e5 := mul_le_mul_of_nonneg_left (add_le_add e3 e4) (norm_nonneg v)
    have e6 : ‖v‖ * (Ca * (Lp * d * Ru) * Mu + Ca * (Mu * (1 + Lk) * d)) =
        ‖v‖ * (Ca * Lp * Ru * Mu + Ca * (Mu * (1 + Lk))) * d := by ring
    have e7 : 0 ≤ Lrt * Lk * d := by positivity
    nlinarith

end MonopoleEquations.MomentDistControlledDependence
