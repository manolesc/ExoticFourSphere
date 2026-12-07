import MonopoleEquations.WeightedAnalysis.ComplexPairCoordinates
open scoped Topology ContDiff
open MeasureTheory Set Filter
noncomputable section
namespace MonopoleEquations
namespace ComplexPairCoordinates
open WeightedPuncturedPlane

section
variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem isOpen_preimage_puncturedPlane : IsOpen (fstComplexProj ⁻¹' originComplement) := isOpen_puncturedPlane.preimage fstComplexProj.continuous

theorem iteratedFDeriv_comp_fstComplexProj {g : ℂ → W} (hg : ContDiffOn ℝ ∞ g originComplement) {x : RealFourSpace} (hx : fstComplexProj x ∈ originComplement) (j : ℕ) :
    iteratedFDeriv ℝ j (g ∘ fstComplexProj) x =
      (iteratedFDeriv ℝ j g (fstComplexProj x)).compContinuousLinearMap (fun _ => fstComplexProj) := by
  have h := fstComplexProj.iteratedFDerivWithin_comp_right hg isOpen_puncturedPlane.uniqueDiffOn isOpen_preimage_puncturedPlane.uniqueDiffOn hx
    (i := j) (by exact_mod_cast le_top)
  rw [iteratedFDerivWithin_of_isOpen j isOpen_preimage_puncturedPlane hx, iteratedFDerivWithin_of_isOpen j isOpen_puncturedPlane hx] at h
  exact h

theorem norm_iteratedFDeriv_comp_fstComplexProj_le {g : ℂ → W} (hg : ContDiffOn ℝ ∞ g originComplement) {x : RealFourSpace} (hx : fstComplexProj x ∈ originComplement) (j : ℕ) :
    ‖iteratedFDeriv ℝ j (g ∘ fstComplexProj) x‖ ≤ ‖fstComplexProj‖ ^ j * ‖iteratedFDeriv ℝ j g (fstComplexProj x)‖ := by
  rw [iteratedFDeriv_comp_fstComplexProj hg hx]
  calc _ ≤ ‖iteratedFDeriv ℝ j g (fstComplexProj x)‖ * ∏ _i : Fin j, ‖fstComplexProj‖ :=
        ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
    _ = _ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_comm]

theorem norm_iteratedFDeriv_le_comp_fstComplexProj {g : ℂ → W} (hg : ContDiffOn ℝ ∞ g originComplement) {x : RealFourSpace} (hx : fstComplexProj x ∈ originComplement) (j : ℕ) :
    ‖iteratedFDeriv ℝ j g (fstComplexProj x)‖ ≤ ‖fstComplexEmbedding‖ ^ j * ‖iteratedFDeriv ℝ j (g ∘ fstComplexProj) x‖ := by
  have e : iteratedFDeriv ℝ j g (fstComplexProj x) =
      (iteratedFDeriv ℝ j (g ∘ fstComplexProj) x).compContinuousLinearMap (fun _ => fstComplexEmbedding) := by
    rw [iteratedFDeriv_comp_fstComplexProj hg hx]; ext v; simp [fstComplexProj_fstComplexEmbedding]
  rw [e]
  calc _ ≤ ‖iteratedFDeriv ℝ j (g ∘ fstComplexProj) x‖ * ∏ _i : Fin j, ‖fstComplexEmbedding‖ :=
        ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
    _ = _ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_comm]

theorem exists_bound_jetNormSq_comp_scaledJetNormSq (k : ℕ) {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) : ∃ M, 0 < M ∧ ∀ g : ℂ → W,
    ContDiffOn ℝ ∞ g originComplement → ∀ x : RealFourSpace, fstComplexProj x ∈ originComplement → c ≤ lengthScale (fstComplexProj x) → lengthScale (fstComplexProj x) ≤ 1 →
      jetNormSq k (g ∘ fstComplexProj) x ≤ M * scaledJetNormSq k g (fstComplexProj x) ∧ scaledJetNormSq k g (fstComplexProj x) ≤ M * jetNormSq k (g ∘ fstComplexProj) x := by
  set a := max 1 ‖fstComplexProj‖ with ha
  set b := max 1 ‖fstComplexEmbedding‖ with hb
  have ha1 : 1 ≤ a := le_max_left _ _
  have hb1 : 1 ≤ b := le_max_left _ _
  have hac : 1 ≤ a / c := by rw [le_div_iff₀ hc]; linarith
  refine ⟨((a / c) ^ k) ^ 2 + (b ^ k) ^ 2, by positivity, fun g hg x hx hcl hl1 => ?_⟩
  unfold jetNormSq scaledJetNormSq
  rw [Finset.mul_sum, Finset.mul_sum]
  have hl0 : 0 ≤ lengthScale (fstComplexProj x) := hc.le.trans hcl
  constructor <;> refine Finset.sum_le_sum fun j hj => ?_ <;>
    have hjk : j ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  · set u := ‖iteratedFDeriv ℝ j g (fstComplexProj x)‖
    set v := ‖iteratedFDeriv ℝ j (g ∘ fstComplexProj) x‖
    set l := lengthScale (fstComplexProj x)
    have hu : 0 ≤ u := norm_nonneg _
    have hv : 0 ≤ v := norm_nonneg _
    have h1 : v ≤ (a / c) ^ j * (l ^ j * u) := by
      calc v ≤ ‖fstComplexProj‖ ^ j * u := norm_iteratedFDeriv_comp_fstComplexProj_le hg hx j
        _ ≤ a ^ j * u := by gcongr; exact le_max_right _ _
        _ = (a / c) ^ j * (c ^ j * u) := by
          rw [div_pow, ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ hc.ne')]
        _ ≤ (a / c) ^ j * (l ^ j * u) := by gcongr
    have h2 : (a / c) ^ j ≤ (a / c) ^ k := pow_le_pow_right₀ hac hjk
    calc v ^ 2 ≤ ((a / c) ^ j * (l ^ j * u)) ^ 2 := pow_le_pow_left₀ hv h1 2
      _ ≤ ((a / c) ^ k * (l ^ j * u)) ^ 2 := by gcongr
      _ = ((a / c) ^ k) ^ 2 * (l ^ j * u) ^ 2 := by ring
      _ ≤ _ := by gcongr; nlinarith [sq_nonneg (b ^ k)]
  · set u := ‖iteratedFDeriv ℝ j g (fstComplexProj x)‖
    set v := ‖iteratedFDeriv ℝ j (g ∘ fstComplexProj) x‖
    set l := lengthScale (fstComplexProj x)
    have hu : 0 ≤ u := norm_nonneg _
    have hv : 0 ≤ v := norm_nonneg _
    have h1 : l ^ j * u ≤ b ^ k * v := by
      calc l ^ j * u ≤ 1 * u := by gcongr; exact pow_le_one₀ hl0 hl1
        _ = u := one_mul u
        _ ≤ ‖fstComplexEmbedding‖ ^ j * v := norm_iteratedFDeriv_le_comp_fstComplexProj hg hx j
        _ ≤ b ^ j * v := by gcongr; exact le_max_right _ _
        _ ≤ b ^ k * v := by gcongr
    calc (l ^ j * u) ^ 2 ≤ (b ^ k * v) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
      _ = (b ^ k) ^ 2 * v ^ 2 := by ring
      _ ≤ _ := by gcongr; nlinarith [sq_nonneg ((a / c) ^ k)]

end

theorem exists_pos_le_lengthScale_of_slowWeight_le [Fact ScaleFunctionsProperties] (R : ℝ) : ∃ c, 0 < c ∧ c ≤ 1 ∧ ∀ z ∈ originComplement, slowWeight z ≤ R → c ≤ lengthScale z ∧ lengthScale z ≤ 1 := by
  obtain ⟨-, -, h3, h4, -⟩ := (Fact.out : ScaleFunctionsProperties)
  refine ⟨min (1 / 2) (Real.exp (1 - R)), lt_min (by norm_num) (Real.exp_pos _),
    (min_le_left _ _).trans (by norm_num), fun z hz hr => ⟨?_, (h3 z).2.1⟩⟩
  obtain ⟨-, hm, ht⟩ := h4 z hz
  have hz0 : 0 < ‖z‖ := norm_pos_iff.2 hz
  have hcz : min (1 / 2) (Real.exp (1 - R)) ≤ ‖z‖ := by
    by_cases h : ‖z‖ ≤ 1 / 2
    · obtain ⟨-, hr1, -⟩ := ht h
      refine (min_le_right _ _).trans ?_
      calc Real.exp (1 - R) ≤ Real.exp (Real.log ‖z‖) := Real.exp_le_exp.2 (by linarith)
        _ = ‖z‖ := Real.exp_log hz0
    · exact (min_le_left _ _).trans (not_le.1 h).le
  refine le_trans ?_ hm
  exact le_min hcz ((min_le_left _ _).trans (by norm_num))

end ComplexPairCoordinates
end MonopoleEquations
