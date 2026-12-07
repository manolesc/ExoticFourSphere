import MonopoleEquations.SectionSpacesAndFibreAlgebras.SpaceTimePartialDerivatives

open scoped Topology ContDiff
open Filter Set MeasureTheory
noncomputable section
namespace MonopoleEquations
namespace SuperpositionOperatorSmoothness

variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

theorem exists_forall_le_norm_iteratedFDeriv_le_mul_abs (U : Set RealFourSpace) (H : ℝ × RealFourSpace → Z) (hU : IsOpen U) (hH : ContDiffOn ℝ ∞ H (univ ×ˢ U))
    (h0 : ∀ x ∈ U, H (0, x) = 0) (hs0 : ∀ x ∈ U, partialDerivTime H (0, x) = 0) (K : Set RealFourSpace) (hK : IsCompact K)
    (hKU : K ⊆ U) (ε : ℝ) (hε : 0 < ε) (k : ℕ) :
    ∃ δ > 0, ∀ s : ℝ, |s| < δ → ∀ x ∈ K, ∀ j ≤ k,
      ‖iteratedFDeriv ℝ j (fun y => H (s, y)) x‖ ≤ ε * |s| := by
  induction k with
  | zero =>
    obtain ⟨δ, hδ, hb⟩ := exists_norm_iteratedFDeriv_le_mul_abs 0 Z U H hU hH h0 hs0 K hK hKU ε hε
    exact ⟨δ, hδ, fun s hs x hx j hj => by rw [Nat.le_zero.1 hj]; exact hb s hs x hx⟩
  | succ k ih =>
    obtain ⟨δ, hδ, hb⟩ := ih
    obtain ⟨δ', hδ', hb'⟩ := exists_norm_iteratedFDeriv_le_mul_abs (k + 1) Z U H hU hH h0 hs0 K hK hKU ε hε
    refine ⟨min δ δ', lt_min hδ hδ', fun s hs x hx j hj => ?_⟩
    rcases Nat.lt_or_eq_of_le hj with h | h
    · exact hb s (hs.trans_le (min_le_left _ _)) x hx j (Nat.lt_succ_iff.1 h)
    · rw [h]; exact hb' s (hs.trans_le (min_le_right _ _)) x hx

theorem jetNormSq_nonneg (k : ℕ) (f : RealFourSpace → Z) (x : RealFourSpace) : 0 ≤ jetNormSq k f x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem tendsto_integralJetNormSq_differenceQuotient_sub {U : Set RealFourSpace} (hU : IsOpen U) {Ψ : ℝ × RealFourSpace → Z} (hΨ : ContDiffOn ℝ ∞ Ψ (univ ×ˢ U))
    {K : Set RealFourSpace} (hK : IsCompact K) (hKU : K ⊆ U) (k : ℕ) :
    Tendsto (fun r : ℝ => integralJetNormSq K k (fun x => r⁻¹ • (Ψ (r, x) - Ψ (0, x)) - partialDerivTime Ψ (0, x)))
      (𝓝[≠] 0) (𝓝 0) := by
  set H : ℝ × RealFourSpace → Z := fun p => Ψ p - Ψ (0, p.2) - p.1 • partialDerivTime Ψ (0, p.2) with hHdef
  have hm : MapsTo (fun p : ℝ × RealFourSpace => ((0 : ℝ), p.2)) (univ ×ˢ U) (univ ×ˢ U) :=
    fun p hp => ⟨mem_univ _, hp.2⟩
  have hsm0 : ContDiff ℝ ∞ (fun p : ℝ × RealFourSpace => ((0 : ℝ), p.2)) := contDiff_const.prodMk contDiff_snd
  have hH : ContDiffOn ℝ ∞ H (univ ×ˢ U) :=
    (hΨ.sub (hΨ.comp hsm0.contDiffOn hm)).sub
      (contDiffOn_fst.smul ((contDiffOn_timeDeriv hU hΨ).comp hsm0.contDiffOn hm))
  have h0 : ∀ x ∈ U, H (0, x) = 0 := fun x _ => by simp [H]
  have hs0 : ∀ x ∈ U, partialDerivTime H (0, x) = 0 := by
    intro x hx
    have h1 := hasDerivAt_timeDeriv hU hH hx 0
    have h2 : HasDerivAt (fun r : ℝ => H (r, x)) (partialDerivTime Ψ (0, x) - 0 - (1 : ℝ) • partialDerivTime Ψ (0, x)) 0 :=
      ((hasDerivAt_timeDeriv hU hΨ hx 0).sub (hasDerivAt_const (0 : ℝ) (Ψ (0, x)))).sub
        ((hasDerivAt_id (0 : ℝ)).smul_const (partialDerivTime Ψ (0, x)))
    rw [h1.unique h2]; simp
  set V := volume.real K with hV
  have hVnonneg : 0 ≤ V := measureReal_nonneg
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  set ε' := min 1 (ε / ((k + 1) * (V + 1))) with hε'
  have hε'pos : 0 < ε' := lt_min one_pos (by positivity)
  obtain ⟨δ, hδ, hb⟩ := exists_forall_le_norm_iteratedFDeriv_le_mul_abs U H hU hH h0 hs0 K hK hKU ε' hε'pos k
  refine ⟨δ, hδ, fun r hr hrd => ?_⟩
  have hr0 : r ≠ 0 := hr
  rw [Real.dist_eq, sub_zero] at hrd ⊢
  have hfun : (fun x => r⁻¹ • (Ψ (r, x) - Ψ (0, x)) - partialDerivTime Ψ (0, x)) = fun y => r⁻¹ • H (r, y) := by
    funext y; simp only [H, smul_sub, smul_smul, inv_mul_cancel₀ hr0, one_smul]
  rw [hfun]
  have hjet : ∀ x ∈ K, jetNormSq k (fun y => r⁻¹ • H (r, y)) x ≤ (k + 1) * ε' ^ 2 := by
    intro x hx
    unfold jetNormSq
    have hterm : ∀ j ∈ Finset.range (k + 1),
        ‖iteratedFDeriv ℝ j (fun y => r⁻¹ • H (r, y)) x‖ ^ 2 ≤ ε' ^ 2 := by
      intro j hj
      have hca : ContDiffAt ℝ j (fun y => H (r, y)) x := by
        have h1 : ContDiffAt ℝ ∞ H (r, x) :=
          hH.contDiffAt ((isOpen_univ_prod hU).mem_nhds ⟨mem_univ _, hKU hx⟩)
        have h2 : ContDiffAt ℝ ∞ (fun y : RealFourSpace => (r, y)) x :=
          (contDiff_const.prodMk contDiff_id).contDiffAt
        exact (h1.comp x h2).of_le (by exact_mod_cast le_top)
      rw [iteratedFDeriv_const_smul_apply' hca, norm_smul, norm_inv, Real.norm_eq_abs]
      have hb1 := hb r hrd x hx j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))
      have hrpos : 0 < |r| := abs_pos.2 hr0
      have hb2 : |r|⁻¹ * ‖iteratedFDeriv ℝ j (fun y => H (r, y)) x‖ ≤ ε' := by
        rw [inv_mul_le_iff₀ hrpos]; linarith [hb1]
      exact pow_le_pow_left₀ (by positivity) hb2 2
    calc _ ≤ ∑ _j ∈ Finset.range (k + 1), ε' ^ 2 := Finset.sum_le_sum hterm
      _ = (k + 1) * ε' ^ 2 := by simp
  have hI := norm_setIntegral_le_of_norm_le_const (μ := volume) hK.measure_lt_top
    (f := fun x => jetNormSq k (fun y => r⁻¹ • H (r, y)) x) (C := (k + 1) * ε' ^ 2)
    (fun x hx => by rw [Real.norm_of_nonneg (jetNormSq_nonneg _ _ _)]; exact hjet x hx)
  have hnn : 0 ≤ integralJetNormSq K k (fun y => r⁻¹ • H (r, y)) :=
    integral_nonneg fun x => jetNormSq_nonneg _ _ _
  rw [abs_of_nonneg hnn]
  have hfle : integralJetNormSq K k (fun y => r⁻¹ • H (r, y)) ≤ (k + 1) * ε' ^ 2 * V :=
    (le_abs_self _).trans (by rw [← Real.norm_eq_abs]; exact hI)
  have e1 : ε' ^ 2 ≤ ε' := by nlinarith [min_le_left 1 (ε / ((k + 1) * (V + 1)))]
  have hA : ((k : ℝ) + 1) * ε' * (V + 1) ≤ ε := by
    have := (le_div_iff₀ (by positivity)).1 (min_le_right 1 (ε / ((k + 1) * (V + 1))))
    nlinarith [this]
  have e2 : ((k : ℝ) + 1) * ε' ^ 2 * V ≤ (k + 1) * ε' * V := by gcongr
  have e3 : 0 < ((k : ℝ) + 1) * ε' := by positivity
  linarith

end SuperpositionOperatorSmoothness
end MonopoleEquations
