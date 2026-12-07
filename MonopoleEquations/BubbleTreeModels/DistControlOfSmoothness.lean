import MonopoleEquations.BubbleTreeModels.BoundedDistControlledOn
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion NNReal ENNReal
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations.MomentDistControlledDependence

theorem exists_norm_le_and_norm_sub_le_of_contDiffOn_isCompact {E W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {O K : Set E} {F : E → W} (hO : IsOpen O) (hF : ContDiffOn ℝ 1 F O) (hK : IsCompact K) (hKO : K ⊆ O) :
    ∃ C, 0 ≤ C ∧ (∀ q ∈ K, ‖F q‖ ≤ C) ∧ ∀ q ∈ K, ∀ q' ∈ K, ‖F q - F q'‖ ≤ C * ‖q - q'‖ := by
  obtain ⟨δ, hδ, hK'⟩ := hK.exists_cthickening_subset_open hO hKO
  have hc : IsCompact (cthickening δ K) := hK.cthickening
  obtain ⟨M0, hM0⟩ := hc.exists_bound_of_continuousOn (hF.continuousOn.mono hK')
  obtain ⟨M1, hM1⟩ := hc.exists_bound_of_continuousOn ((hF.continuousOn_fderiv_of_isOpen hO le_rfl).mono hK')
  have l := norm_sub_le_of_fderiv_le_on_cthickening hδ le_rfl (fun q hq => (hF.differentiableOn one_ne_zero q (hK' hq)).differentiableAt
    (hO.mem_nhds (hK' hq))) hM0 hM1
  refine ⟨max (max M1 (2 * M0 / δ)) (max M0 0), le_max_of_le_right (le_max_right _ _), fun q hq => ?_,
    fun q hq q' hq' => (l q hq q' hq').trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))⟩
  exact (hM0 q (self_subset_cthickening (δ := δ) K hq)).trans
    ((le_max_left _ _).trans (le_max_right _ _))

theorem exists_isBoundedDistControlledOn_comp_time {d : ℕ} {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {O : Set RealFourSpace} (hO : IsOpen O)
    {F : ℝ × RealFourSpace → W} (hF : ContDiffOn ℝ 1 F (univ ×ˢ O)) {H : Set RealFourSpace} (hH : IsCompact H) (hHO : H ⊆ O)
    {U : Set (StandardInnerSpace d)} {τ : StandardInnerSpace d → ℝ} {Ct t₀ : ℝ} (hτ : ∀ x ∈ U, ∀ x' ∈ U, |τ x - τ x'| ≤ Ct * dist x x')
    (ht : ∀ x ∈ U, |τ x - t₀| ≤ 1) : ∃ M, IsBoundedDistControlledOn U H (fun x p => F (τ x, p)) M := by
  obtain ⟨C, hC0, hb, hl⟩ := exists_norm_le_and_norm_sub_le_of_contDiffOn_isCompact (hO := isOpen_univ.prod hO) hF ((isCompact_Icc (a := t₀ - 1) (b := t₀ + 1)).prod hH)
    (prod_mono (subset_univ _) hHO)
  have mem : ∀ x ∈ U, ∀ p ∈ H, (τ x, p) ∈ Icc (t₀ - 1) (t₀ + 1) ×ˢ H := fun x hx p hp => by
    have := abs_le.1 (ht x hx)
    exact ⟨⟨by linarith, by linarith⟩, hp⟩
  refine ⟨max C (C * max Ct 0), fun x hx x' hx' p hp p' hp' => ⟨(hb _ (mem x hx p hp)).trans (le_max_left _ _), ?_⟩⟩
  refine (hl _ (mem x hx p hp) _ (mem x' hx' p' hp')).trans ?_
  have e1 : ‖(τ x, p) - (τ x', p')‖ ≤ |τ x - τ x'| + ‖p - p'‖ := by
    rw [Prod.norm_def]
    simp only [Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs]
    exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _))
  have e2 := hτ x hx x' hx'
  have e3 : Ct * dist x x' ≤ max Ct 0 * dist x x' := mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg
  calc C * ‖(τ x, p) - (τ x', p')‖ ≤ C * (max Ct 0 * dist x x' + ‖p - p'‖) :=
        mul_le_mul_of_nonneg_left (by linarith) hC0
    _ ≤ max C (C * max Ct 0) * (dist x x' + ‖p - p'‖) := by
        have a1 : C * max Ct 0 ≤ max C (C * max Ct 0) := le_max_right _ _
        have a2 : C ≤ max C (C * max Ct 0) := le_max_left _ _
        nlinarith [dist_nonneg (x := x) (y := x'), norm_nonneg (p - p'), mul_nonneg hC0 (le_max_right Ct 0)]

theorem norm_parallelTransport_sub_le (hPC : SegmentParallelTransportProperties) {r s : ℕ} {A A' : GaugePotential r s} {y w w' : RealFourSpace} {MA R d : ℝ}
    (hA : ContinuousOn A (segment ℝ y w)) (hA' : ContinuousOn A' (segment ℝ y w'))
    (hb : ∀ σ ∈ Icc (0 : ℝ) 1, ‖A (y + σ • (w - y))‖ ≤ MA)
    (hl : ∀ σ ∈ Icc (0 : ℝ) 1, ‖A (y + σ • (w - y)) - A' (y + σ • (w' - y))‖ ≤ MA * (d + ‖w - w'‖))
    (hR : ‖w' - y‖ ≤ R) :
    ‖segmentParallelTransport A y w - segmentParallelTransport A' y w'‖ ≤ 2 * (4 * (MA * ‖w - w'‖ + R * (MA * (d + ‖w - w'‖)))) := by
  refine ((hPC r s).1 A A' y w y w' _ hA hA' fun σ hσ => ?_).1
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have : ∀ m : Fin 4, ‖(w - y) m • A (y + σ • (w - y)) m - (w' - y) m • A' (y + σ • (w' - y)) m‖ ≤
      MA * ‖w - w'‖ + R * (MA * (d + ‖w - w'‖)) := fun m => by
    have e : (w - y) m • A (y + σ • (w - y)) m - (w' - y) m • A' (y + σ • (w' - y)) m =
        (w - w') m • A (y + σ • (w - y)) m + (w' - y) m • (A (y + σ • (w - y)) - A' (y + σ • (w' - y))) m := by
      simp only [PiLp.sub_apply]; module
    rw [e]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [norm_smul]
    · have h1 : ‖(w - w') m‖ ≤ ‖w - w'‖ := PiLp.norm_apply_le _ _
      have h2 : ‖A (y + σ • (w - y)) m‖ ≤ MA := (PiLp.norm_apply_le _ _).trans (hb σ hσ)
      rw [mul_comm MA]
      exact mul_le_mul h1 h2 (norm_nonneg _) (norm_nonneg _)
    · have h1 : ‖(w' - y) m‖ ≤ R := (PiLp.norm_apply_le _ _).trans hR
      have h2 := (PiLp.norm_apply_le (A (y + σ • (w - y)) - A' (y + σ • (w' - y))) m).trans (hl σ hσ)
      exact mul_le_mul h1 h2 (norm_nonneg _) ((norm_nonneg _).trans hR)
  refine (Finset.sum_le_sum fun m _ => this m).trans ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  apply le_of_eq; push_cast; ring

end MonopoleEquations.MomentDistControlledDependence
