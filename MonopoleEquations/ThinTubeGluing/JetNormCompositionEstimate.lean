import MonopoleEquations.ThinTubeGluing.JetNormCompositionBounds
open scoped ContDiff Topology
open MeasureTheory Set Metric
noncomputable section
namespace MonopoleEquations
namespace NonlinearCompositionEstimate

variable {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [FiniteDimensional ℝ W']

def fibreBump (ρ : ℝ) (hρ : 0 < ρ) : ContDiffBump (0 : W) := ⟨ρ / 2, 3 * ρ / 4, by positivity, by linarith⟩

theorem contDiffOn_fibreBump_smul {U : Set RealFourSpace} (hU : IsOpen U) {ρ : ℝ} (hρ : 0 < ρ) {n : RealFourSpace × W → W'}
    (hn : ContDiffOn ℝ ∞ n (U ×ˢ ball 0 ρ)) :
    ContDiffOn ℝ ∞ (fun p : RealFourSpace × W => ⇑(fibreBump (W := W) ρ hρ) p.2 • n p) (U ×ˢ univ) := by
  intro p hp
  refine ContDiffAt.contDiffWithinAt ?_
  by_cases hw : ‖p.2‖ < ρ
  · have hn' : ContDiffAt ℝ ∞ n p :=
      hn.contDiffAt ((hU.prod isOpen_ball).mem_nhds ⟨hp.1, mem_ball_zero_iff.2 hw⟩)
    exact (((fibreBump (W := W) ρ hρ).contDiff (n := ⊤)).contDiffAt.comp p contDiffAt_snd).smul hn'
  · refine contDiffAt_const (c := (0 : W')).congr_of_eventuallyEq ?_
    have ho : IsOpen {q : RealFourSpace × W | 3 * ρ / 4 < ‖q.2‖} :=
      isOpen_lt continuous_const (continuous_norm.comp continuous_snd)
    refine Filter.eventuallyEq_of_mem (ho.mem_nhds (show 3 * ρ / 4 < ‖p.2‖ by have := not_lt.1 hw; linarith))
      fun q hq => ?_
    have : ⇑(fibreBump (W := W) ρ hρ) q.2 = 0 :=
      (fibreBump (W := W) ρ hρ).zero_of_le_dist (by rw [dist_zero_right]; exact le_of_lt hq)
    simp [this]

theorem fibreBump_smul_eq_of_norm_le {ρ : ℝ} (hρ : 0 < ρ) (n : RealFourSpace × W → W') (x : RealFourSpace) {w : W} (hw : ‖w‖ ≤ ρ / 2) :
    ⇑(fibreBump (W := W) ρ hρ) w • n (x, w) = n (x, w) := by
  rw [(fibreBump (W := W) ρ hρ).one_of_mem_closedBall (mem_closedBall_zero_iff.2 hw), one_smul]

theorem fderiv_fibreBump_smul_zero {ρ : ℝ} (hρ : 0 < ρ) (n : RealFourSpace × W → W') (x : RealFourSpace) :
    fderiv ℝ (fun w => ⇑(fibreBump (W := W) ρ hρ) w • n (x, w)) 0 = fderiv ℝ (fun w => n (x, w)) 0 := by
  refine Filter.EventuallyEq.fderiv_eq (Filter.eventuallyEq_of_mem (ball_mem_nhds 0 (half_pos hρ))
    fun w hw => fibreBump_smul_eq_of_norm_le hρ n x ?_)
  exact le_of_lt (mem_ball_zero_iff.1 hw)

end NonlinearCompositionEstimate

open NonlinearCompositionEstimate in
theorem jetNormCompositionEstimate_of_jetNormProductEstimate [Fact JetNormProductEstimate] : JetNormCompositionEstimate := by
  intro W _ _ _ W' _ _ _ K K' U k ρ n hN hk hρ hn hn0
  obtain ⟨L1, hL1c, hKL1, hL1K'⟩ := exists_compact_between hN.isCompact_inner isOpen_interior hN.subset_interior
  obtain ⟨L2, hL2c, hL1L2, hL2K'⟩ := exists_compact_between hL1c isOpen_interior hL1K'
  have hK'U := hN.subset_open
  have n1 : CompactNesting K L1 U := ⟨hN.isCompact_inner, hL1c, hN.isOpen, hKL1, hL1K'.trans interior_subset |>.trans hK'U⟩
  have n2 : CompactNesting L1 L2 U := ⟨hL1c, hL2c, hN.isOpen, hL1L2, hL2K'.trans interior_subset |>.trans hK'U⟩
  have n3 : CompactNesting L2 K' U := ⟨hL2c, hN.isCompact_outer, hN.isOpen, hL2K', hK'U⟩
  have n4 : CompactNesting L1 K' U := ⟨hL1c, hN.isCompact_outer, hN.isOpen, hL1K', hK'U⟩
  obtain ⟨C0, hC0⟩ := (Fact.out : FlatPointwiseJetBound) W L1 K' U 0 n4
  set D := max C0 1 with hD
  have hD1 : 1 ≤ D := le_max_right _ _
  set η := ρ ^ 2 / (8 * D) with hη
  have hη0 : 0 < η := by positivity
  set m := fun p : RealFourSpace × W => ⇑(fibreBump (W := W) ρ hρ) p.2 • n p with hm
  have hms : ContDiffOn ℝ ∞ m (U ×ˢ univ) := contDiffOn_fibreBump_smul hN.isOpen hρ hn
  have hm0 : ∀ x ∈ U, m (x, 0) = 0 := fun x hx => by simp [hm, hn0 x hx]
  obtain ⟨C1, hC1, hL⟩ := integralJetNormSq_comp_le_linear η m hms hm0 n1 n4 hk
  obtain ⟨C2, hC2, hQ⟩ : ∃ C2, 0 ≤ C2 ∧ ((∀ x ∈ U, fderiv ℝ (fun w => n (x, w)) 0 = 0) →
      ∀ f : RealFourSpace → W, ContDiffOn ℝ ∞ f U → integralJetNormSq K' k f ≤ η →
        integralJetNormSq K k (fun x => m (x, f x)) ≤ C2 * integralJetNormSq K' k f ^ 2) := by
    by_cases H : ∀ x ∈ U, fderiv ℝ (fun w => n (x, w)) 0 = 0
    · obtain ⟨C2, hC2, h⟩ := integralJetNormSq_comp_le_sq η m hms hm0 (fun x hx => by
        show fderiv ℝ (fun w => ⇑(fibreBump (W := W) ρ hρ) w • n (x, w)) 0 = 0
        rw [fderiv_fibreBump_smul_zero hρ n x]; exact H x hx) n1 n2 n3 hk
      exact ⟨C2, hC2, fun _ => h⟩
    · exact ⟨0, le_rfl, fun h => absurd h H⟩
  refine ⟨η, hη0, max C1 C2, le_max_of_le_left hC1, fun f hf hfη => ?_⟩
  have hsmall : ∀ x ∈ L1, ‖f x‖ < ρ / 2 := by
    intro x hx
    have h1 : ‖f x‖ ^ 2 = jetNormSq 0 f x := by simp [jetNormSq, norm_iteratedFDeriv_zero]
    have h2 : integralJetNormSq K' (0 + 4) f ≤ integralJetNormSq K' k f := integralJetNormSq_mono_order hN.isCompact_outer hN.isOpen hK'U (by omega) hf
    have h3 : ‖f x‖ ^ 2 ≤ D * η := by
      rw [h1]
      calc jetNormSq 0 f x ≤ C0 * integralJetNormSq K' (0 + 4) f := hC0 f hf x hx
        _ ≤ D * integralJetNormSq K' (0 + 4) f := mul_le_mul_of_nonneg_right (le_max_left _ _) (integralJetNormSq_nonneg _ _ _)
        _ ≤ D * η := mul_le_mul_of_nonneg_left (h2.trans hfη) (by linarith)
    have h4 : D * η = ρ ^ 2 / 8 := by rw [hη]; field_simp
    have h5 : ‖f x‖ ^ 2 < (ρ / 2) ^ 2 := by nlinarith
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) h5
  have heq : integralJetNormSq K k (fun x => n (x, f x)) = integralJetNormSq K k (fun x => m (x, f x)) :=
    integralJetNormSq_congr_of_eqOn hN.isCompact_inner isOpen_interior hKL1
      (fun x hx => (fibreBump_smul_eq_of_norm_le hρ n x (hsmall x (interior_subset hx)).le).symm) k
  have hfn := integralJetNormSq_nonneg K' k f
  refine ⟨fun x hx => hsmall x (interior_subset (hKL1 hx)), ?_, fun H => ?_⟩
  · rw [heq]; exact (hL f hf hfη).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hfn)
  · rw [heq]
    exact (hQ H f hf hfη).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

instance instFactJetNormCompositionEstimate [Fact JetNormProductEstimate] : Fact JetNormCompositionEstimate := ⟨jetNormCompositionEstimate_of_jetNormProductEstimate⟩

end MonopoleEquations
