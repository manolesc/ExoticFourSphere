import MonopoleEquations.CuspNeckDensities.LatticePointDistanceBounds
open scoped ContDiff Topology Real ComplexConjugate
open Metric Set Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.CuspDensityBounds
open MonopoleEquations MonopoleEquations.SurfaceDegenerationHypotheses MonopoleEquations.BubbleGluing

variable {P : LengthIndependentData}

lemma apply_le_max_zero {ψ : ℝ → ℝ} (hψ : IsSmoothConvexRamp ψ) (x : ℝ) : ψ x ≤ max x 0 := by
  rcases le_or_gt x 0 with hx | hx
  · rw [hψ.eq_zero_of_nonpos x hx]; exact le_max_right _ _
  · exact ((hψ.nonneg_and_le_self x hx.le).2).trans (le_max_left _ _)

lemma logPoleBump_le_log_sub_log_min {ψ : ℝ → ℝ} (hψ : IsSmoothConvexRamp ψ) {R : ℝ} (hR : 1 ≤ R) (w : ℂ) :
    logPoleBump ψ R w ≤ Real.log R - Real.log (min ‖w‖ 1) := by
  unfold logPoleBump
  have hlR := Real.log_nonneg hR
  have h1 : Real.log (min ‖w‖ 1) ≤ 0 := Real.log_nonpos (le_min (norm_nonneg _) zero_le_one) (min_le_right _ _)
  refine (apply_le_max_zero hψ _).trans (max_le ?_ (by linarith))
  rcases eq_or_lt_of_le (norm_nonneg w) with h0 | hpos
  · rw [← h0]; simp
  · have := Real.log_le_log (lt_min hpos one_pos) (min_le_left ‖w‖ 1)
    linarith

lemma exists_latticeBumpSum_pole_bound_of_six_le (h : DensityHypotheses P) : ∃ C : ℝ, ∀ τ B, 6 ≤ τ → P.baseBound ≤ B → ∀ ζ : ℂ, ζ ≠ 0 → ‖ζ‖ ≤ 1 / 2 →
    latticeBumpSum P.transition P.bumpRadius (P.firstPeriod τ B) (P.secondPeriod τ B) (P.polePosition τ B) (P.polePosition τ B + ζ) ≤ C - Real.log ‖ζ‖ := by
  set N := ⌈P.bumpRadius⌉₊
  have hN : P.bumpRadius ≤ N := Nat.le_ceil _
  have hl0 := le_baseModulus h
  have hR1 : 1 ≤ P.bumpRadius := by simp only [LengthIndependentData.bumpRadius]; linarith
  have hR : 0 < P.bumpRadius := by linarith
  have hlR := Real.log_nonneg hR1
  refine ⟨((pointsOnLineNegTwo N).card + (pointsOnLineNegTwoAddOne N).card) * Real.log P.bumpRadius, fun τ B hτ hB ζ hζ0 hζ => ?_⟩
  have s2 : smoothStep (τ - 2) = 1 := smoothStep_of_one_le (by linarith)
  have s4 : smoothStep (τ - 4) = 1 := smoothStep_of_one_le (by linarith)
  have hB0 := le_baseBound h
  obtain ⟨hs0, hs0', he⟩ := basePuncture_pos_and_le_exp h
  have hper : 10 * P.bumpRadius ≤ P.baseModulus / 2 + B := by simp only [LengthIndependentData.bumpRadius]; linarith
  have hL : ∀ m : ℤ × ℤ, (latticePoint (P.firstPeriod τ B) (P.secondPeriod τ B) m).re = (2 * m.1 + m.2) * (P.baseModulus / 2 + B) ∧
      (latticePoint (P.firstPeriod τ B) (P.secondPeriod τ B) m).im = m.2 * (2 * π) := by
    intro m; constructor <;> simp [latticePoint, LengthIndependentData.firstPeriod, LengthIndependentData.secondPeriod, s2, s4] <;> ring
  have g := fun m => norm_sub_latticePoint_lower_bounds (per := P.baseModulus / 2 + B) (l0 := P.baseModulus) (R := P.bumpRadius) (s0 := P.basePuncture) (N := N) hN hR1 hper (by simp only [LengthIndependentData.bumpRadius]; linarith) (by linarith) hs0.le
    (by linarith) hζ m (latticePoint (P.firstPeriod τ B) (P.secondPeriod τ B) m) (hL m).1 (hL m).2
  have hpp : P.polePosition τ B = ((P.basePuncture + B / 2 : ℝ) : ℂ) := by simp [LengthIndependentData.polePosition, s4]
  have e1 : ∀ m, P.polePosition τ B + ζ - P.polePosition τ B - latticePoint (P.firstPeriod τ B) (P.secondPeriod τ B) m = ζ - latticePoint (P.firstPeriod τ B) (P.secondPeriod τ B) m :=
    fun m => by ring
  have e2 : ∀ m, P.polePosition τ B + ζ + P.polePosition τ B - latticePoint (P.firstPeriod τ B) (P.secondPeriod τ B) m =
      ζ + ((2 * P.basePuncture + (P.baseModulus / 2 + B) - P.baseModulus / 2 : ℝ) : ℂ) - latticePoint (P.firstPeriod τ B) (P.secondPeriod τ B) m := by
    intro m; rw [hpp]; push_cast; ring
  have hnd := im_secondPeriod_mul_conj_firstPeriod_ne_zero h τ B (by linarith)
  have hlat0 : latticePoint (P.firstPeriod τ B) (P.secondPeriod τ B) 0 = 0 := by simp [latticePoint]
  have hUD : (P.firstPeriod τ B, P.secondPeriod τ B, P.polePosition τ B, P.polePosition τ B + ζ) ∈ latticeBumpSumDomain := by
    refine ⟨hnd, fun m => ⟨fun e => ?_, fun e => ?_⟩⟩
    · have h0 : ζ - latticePoint (P.firstPeriod τ B) (P.secondPeriod τ B) m = 0 := by rw [← e1, e]; ring
      by_cases hm : m = 0
      · rw [hm, hlat0, sub_zero] at h0; exact hζ0 h0
      · have := (g m).1 hm; rw [h0, norm_zero] at this; linarith
    · have h0 : ζ + ((2 * P.basePuncture + (P.baseModulus / 2 + B) - P.baseModulus / 2 : ℝ) : ℂ) - latticePoint (P.firstPeriod τ B) (P.secondPeriod τ B) m = 0 := by
        rw [← e2, e]; ring
      have := (g m).2.2.1; rw [h0, norm_zero] at this; linarith
  have hfin := ((h.latticeBumpSumProperties P.transition P.bumpRadius h.isAdmissible.isSmoothConvexRamp hR).2.2.2 _ _ (P.polePosition τ B) hnd).2.2.2.2.2 {P.polePosition τ B + ζ} (pointsOnLineNegTwo N) (pointsOnLineNegTwoAddOne N)
    (fun z hz => by
      rw [Set.mem_singleton_iff] at hz; subst hz
      exact ⟨hUD, fun m => ⟨fun hm => by rw [e1]; exact (g m).2.1 hm,
        fun hm => by rw [e2]; exact (g m).2.2.2 hm⟩⟩) _ rfl
  rw [hfin]
  have hS : ∑ m ∈ pointsOnLineNegTwo N, logPoleBump P.transition P.bumpRadius (P.polePosition τ B + ζ - P.polePosition τ B - latticePoint (P.firstPeriod τ B) (P.secondPeriod τ B) m) ≤
      ∑ m ∈ pointsOnLineNegTwo N, (Real.log P.bumpRadius + if m = 0 then -Real.log ‖ζ‖ else 0) := by
    apply Finset.sum_le_sum
    intro m _
    rw [e1]
    refine (logPoleBump_le_log_sub_log_min h.isAdmissible.isSmoothConvexRamp hR1 _).trans ?_
    split_ifs with hm
    · rw [hm, hlat0, sub_zero, min_eq_left (by linarith)]; linarith
    · rw [min_eq_right ((g m).1 hm), Real.log_one]; simp
  have hT : ∑ m ∈ pointsOnLineNegTwoAddOne N, logPoleBump P.transition P.bumpRadius (P.polePosition τ B + ζ + P.polePosition τ B - latticePoint (P.firstPeriod τ B) (P.secondPeriod τ B) m) ≤
      ∑ m ∈ pointsOnLineNegTwoAddOne N, Real.log P.bumpRadius := by
    apply Finset.sum_le_sum
    intro m _
    rw [e2]
    refine (logPoleBump_le_log_sub_log_min h.isAdmissible.isSmoothConvexRamp hR1 _).trans ?_
    rw [min_eq_right (g m).2.2.1, Real.log_one]; simp
  have hS' : ∑ m ∈ pointsOnLineNegTwo N, (Real.log P.bumpRadius + if m = 0 then -Real.log ‖ζ‖ else 0) =
      (pointsOnLineNegTwo N).card * Real.log P.bumpRadius - Real.log ‖ζ‖ := by
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.sum_ite_eq' (pointsOnLineNegTwo N) 0,
      if_pos (show (0 : ℤ × ℤ) ∈ pointsOnLineNegTwo N from zero_mem_pointsOnLineNegTwo N)]; ring
  have hT' : ∑ m ∈ pointsOnLineNegTwoAddOne N, Real.log P.bumpRadius = (pointsOnLineNegTwoAddOne N).card * Real.log P.bumpRadius := by
    rw [Finset.sum_const, nsmul_eq_mul]
  linarith

end MonopoleEquations.CuspDensityBounds
