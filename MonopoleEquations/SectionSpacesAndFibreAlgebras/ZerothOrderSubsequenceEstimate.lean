import MonopoleEquations.SectionSpacesAndFibreAlgebras.UniformlyCloseSubsequence
open scoped Topology RealInnerProductSpace ContDiff
open Filter MeasureTheory
noncomputable section
namespace MonopoleEquations
namespace JetNormCompactness

theorem norm_add_add_sq_le_three_mul {V : Type} [NormedAddCommGroup V] (x y z : V) :
    ‖x + y + z‖ ^ 2 ≤ 3 * (‖x‖ ^ 2 + ‖y‖ ^ 2 + ‖z‖ ^ 2) := by
  have h : ‖x + y + z‖ ≤ ‖x‖ + ‖y‖ + ‖z‖ :=
    by linarith [norm_add_le (x + y) z, norm_add_le x y]
  calc ‖x + y + z‖ ^ 2 ≤ (‖x‖ + ‖y‖ + ‖z‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    _ ≤ 3 * (‖x‖ ^ 2 + ‖y‖ ^ 2 + ‖z‖ ^ 2) := by
      nlinarith [sq_nonneg (‖x‖ - ‖y‖), sq_nonneg (‖y‖ - ‖z‖), sq_nonneg (‖x‖ - ‖z‖)]

theorem integrable_norm_sub_sq {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {f g : RealFourSpace → V}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hcf : HasCompactSupport f)
    (hcg : HasCompactSupport g) : Integrable (fun x => ‖f x - g x‖ ^ 2) :=
  (integrable_jetNormSq (hf.sub hg) (hcf.sub hcg) 0).congr
    (Filter.Eventually.of_forall fun x => by simp [jetNormSq_zero])

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

theorem exists_subseq_integralJetNormSq_zero_sub_small_of_inner [hc : Fact MollifierConvolutionEstimates] [Fact FlatPointwiseJetBound] {K' : Set RealFourSpace} (hK' : IsCompact K')
    (u : ℕ → RealFourSpace → W) (B : ℝ) (hu : ∀ n, ContDiff ℝ ∞ (u n)) (hs : ∀ n, tsupport (u n) ⊆ K')
    (hB : ∀ n, integralJetNormSq K' 1 (u n) ≤ B) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ ε > 0, ∃ N, ∀ a ≥ N, ∀ b ≥ N,
      integralJetNormSq K' 0 (u (φ a) - u (φ b)) < ε := by
  obtain ⟨ρ, hρ⟩ := exists_isMollifierProfile
  obtain ⟨h1, -, -, ⟨C4, hC4⟩, -⟩ := hc.out W ρ K' hρ hK'
  choose M hM0 hM using fun m => exists_bound_convolve_and_fderiv (W := W) hρ hK' B m
  set Kb := Metric.cthickening 1 K' with hKbdef
  have hKb : IsCompact Kb := hK'.cthickening
  let h : ℕ → ℕ → RealFourSpace → W := fun m n => convolve (rescaledMollifier ρ m) (u n)
  have hsm : ∀ m n, ContDiff ℝ ∞ (h m n) := fun m n => (h1 m (u n) (hu n) (hs n)).1
  have hts : ∀ m n, tsupport (h m n) ⊆ Kb := fun m n => tsupport_subset_cthickening_one m (h1 m (u n) (hu n) (hs n)).2
  have hs0 : ∀ m n x, x ∉ Kb → h m n x = 0 := fun m n x hx =>
    image_eq_zero_of_notMem_tsupport (fun hx' => hx (hts m n hx'))
  have hcu : ∀ n, HasCompactSupport (u n) := fun n => hasCompactSupport_of_tsupport_subset hK' (hs n)
  have hch : ∀ m n, HasCompactSupport (h m n) := fun m n => hasCompactSupport_of_tsupport_subset hKb (hts m n)
  have hL : ∀ m n, LipschitzWith (Real.toNNReal (M m)) (h m n) := by
    intro m n
    apply lipschitzWith_of_nnnorm_fderiv_le ((hsm m n).differentiable (by simp))
    intro x
    rw [Real.le_toNNReal_iff_coe_le (hM0 m), coe_nnnorm]
    exact (hM m (u n) (hu n) (hs n) (hB n) x).2
  obtain ⟨φ, hφ, hcau⟩ := exists_subseq_uniformly_close_of_bounded_slope_bounded hKb h M (fun m => Real.toNNReal (M m))
    (fun m n x => (hM m (u n) (hu n) (hs n) (hB n) x).1) hL hs0
  set C4' := max C4 0
  set B' := max B 0
  have approx : ∀ m n, ∫ x, ‖h m n x - u n x‖ ^ 2 ≤ C4' * B' / ((m : ℝ) + 1) ^ 2 := by
    intro m n
    have e := hC4 m (u n) (hu n) (hs n)
    rw [integralJetNormSq_univ_zero] at e
    have f0 := integralJetNormSq_nonneg K' 1 (u n)
    have t0 : (0 : ℝ) < ((m : ℝ) + 1) ^ 2 := by positivity
    calc ∫ x, ‖h m n x - u n x‖ ^ 2 ≤ C4 / ((m : ℝ) + 1) ^ 2 * integralJetNormSq K' 1 (u n) := e
      _ ≤ C4' / ((m : ℝ) + 1) ^ 2 * integralJetNormSq K' 1 (u n) :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (le_max_left _ _) t0.le) f0
      _ ≤ C4' / ((m : ℝ) + 1) ^ 2 * B' :=
        mul_le_mul_of_nonneg_left ((hB n).trans (le_max_left _ _))
          (div_nonneg (le_max_right _ _) t0.le)
      _ = C4' * B' / ((m : ℝ) + 1) ^ 2 := by ring
  set Vb := ∫ _ in Kb, (1 : ℝ) with hVb
  have hVb0 : 0 ≤ Vb := integral_nonneg fun _ => zero_le_one
  refine ⟨φ, hφ, fun ε hε => ?_⟩
  obtain ⟨m, hm⟩ := exists_nat_gt (12 * (C4' * B') / ε)
  set t : ℝ := (m : ℝ) + 1 with ht
  have ht1 : 1 ≤ t := by have := Nat.cast_nonneg (α := ℝ) m; linarith
  have hP : C4' * B' / t ^ 2 < ε / 12 := by
    have hCB : 0 ≤ C4' * B' := mul_nonneg (le_max_right _ _) (le_max_right _ _)
    rw [div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ hε] at hm
    nlinarith
  set δ := min 1 (ε / (6 * (Vb + 1))) with hδ
  have hδ0 : 0 < δ := lt_min one_pos (by positivity)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδ2 : δ ≤ ε / (6 * (Vb + 1)) := min_le_right _ _
  obtain ⟨N, hN⟩ := hcau m δ hδ0
  refine ⟨N, fun a ha b hb => ?_⟩
  have i1 := integrable_norm_sub_sq (hu (φ a)) (hsm m (φ a)) (hcu (φ a)) (hch m (φ a))
  have i2 := integrable_norm_sub_sq (hsm m (φ a)) (hsm m (φ b)) (hch m (φ a)) (hch m (φ b))
  have i3 := integrable_norm_sub_sq (hsm m (φ b)) (hu (φ b)) (hch m (φ b)) (hcu (φ b))
  have I1 : integralJetNormSq K' 0 (u (φ a) - u (φ b)) ≤ ∫ x, ‖u (φ a) x - u (φ b) x‖ ^ 2 := by
    have := integralJetNormSq_le_univ ((hu (φ a)).sub (hu (φ b))) ((hcu (φ a)).sub (hcu (φ b))) K' 0
    rw [integralJetNormSq_univ_zero] at this
    exact this
  have I2 : ∫ x, ‖u (φ a) x - u (φ b) x‖ ^ 2 ≤ ∫ x, 3 * (‖u (φ a) x - h m (φ a) x‖ ^ 2 +
      ‖h m (φ a) x - h m (φ b) x‖ ^ 2 + ‖h m (φ b) x - u (φ b) x‖ ^ 2) := by
    apply integral_mono (integrable_norm_sub_sq (hu (φ a)) (hu (φ b)) (hcu (φ a)) (hcu (φ b)))
      (((i1.add i2).add i3).const_mul 3)
    intro x
    have e : u (φ a) x - u (φ b) x = (u (φ a) x - h m (φ a) x) + (h m (φ a) x - h m (φ b) x) +
        (h m (φ b) x - u (φ b) x) := by abel
    simp only
    rw [e]
    exact norm_add_add_sq_le_three_mul _ _ _
  have I3 : ∫ x, 3 * (‖u (φ a) x - h m (φ a) x‖ ^ 2 + ‖h m (φ a) x - h m (φ b) x‖ ^ 2 +
      ‖h m (φ b) x - u (φ b) x‖ ^ 2) = 3 * ((∫ x, ‖u (φ a) x - h m (φ a) x‖ ^ 2) +
      (∫ x, ‖h m (φ a) x - h m (φ b) x‖ ^ 2) + ∫ x, ‖h m (φ b) x - u (φ b) x‖ ^ 2) := by
    rw [integral_const_mul]
    congr 1
    rw [integral_add _ i3, integral_add i1 i2]
    exact i1.add i2
  have J1 : ∫ x, ‖u (φ a) x - h m (φ a) x‖ ^ 2 ≤ C4' * B' / t ^ 2 := by
    calc ∫ x, ‖u (φ a) x - h m (φ a) x‖ ^ 2 = ∫ x, ‖h m (φ a) x - u (φ a) x‖ ^ 2 := by
          congr 1; ext x; rw [norm_sub_rev]
      _ ≤ C4' * B' / t ^ 2 := approx m (φ a)
  have J3 : ∫ x, ‖h m (φ b) x - u (φ b) x‖ ^ 2 ≤ C4' * B' / t ^ 2 := approx m (φ b)
  have J2 : ∫ x, ‖h m (φ a) x - h m (φ b) x‖ ^ 2 ≤ δ * Vb := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Kb)
      (fun x hx => by simp [hs0 m (φ a) x hx, hs0 m (φ b) x hx])]
    calc ∫ x in Kb, ‖h m (φ a) x - h m (φ b) x‖ ^ 2 ≤ ∫ _ in Kb, δ :=
          setIntegral_mono_on i2.integrableOn
            (continuous_const.continuousOn.integrableOn_compact hKb) hKb.isClosed.measurableSet
            (fun x _ => by
              have := hN a ha b hb x
              have := norm_nonneg (h m (φ a) x - h m (φ b) x)
              nlinarith)
      _ = δ * Vb := by rw [hVb, ← integral_const_mul]; simp
  have hδV : δ * Vb < ε / 6 := by
    calc δ * Vb ≤ ε / (6 * (Vb + 1)) * Vb := mul_le_mul_of_nonneg_right hδ2 hVb0
      _ < ε / 6 := by
        rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
  linarith

end JetNormCompactness
end MonopoleEquations
