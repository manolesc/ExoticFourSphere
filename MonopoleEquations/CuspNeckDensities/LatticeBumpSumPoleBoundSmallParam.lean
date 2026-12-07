import MonopoleEquations.CuspNeckDensities.LatticeBumpSumPoleBoundLargeParam
open scoped ContDiff Topology Real ComplexConjugate
open Metric Set Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.CuspDensityBounds
open MonopoleEquations MonopoleEquations.SurfaceDegenerationHypotheses MonopoleEquations.BubbleGluing

variable {P : LengthIndependentData}

lemma exists_latticeBumpSum_pole_bound_of_lt_six (h : DensityHypotheses P) : ∃ C δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ τ, τ < 6 → ∀ ζ : ℂ, ζ ≠ 0 → ‖ζ‖ ≤ δ →
    latticeBumpSum P.transition P.bumpRadius (P.firstPeriod τ P.baseBound) (P.secondPeriod τ P.baseBound) (P.polePosition τ P.baseBound) (P.polePosition τ P.baseBound + ζ) ≤ C - Real.log ‖ζ‖ := by
  have hof : Continuous (fun r : ℝ => (r : ℂ)) := Complex.continuous_ofReal
  set F : ℝ × ℝ → ℂ × ℂ × ℂ := fun ab => (((P.baseModulus + 2 * ab.2 * P.baseBound : ℝ) : ℂ),
    ((ab.1 * P.baseModulus / 2 + ab.2 * P.baseBound : ℝ) : ℂ) + 2 * π * I, ((P.basePuncture + ab.2 * P.baseBound / 2 : ℝ) : ℂ)) with hF
  have hFc : Continuous F := by rw [hF]; fun_prop
  set K := F '' (Icc 0 1 ×ˢ Icc 0 1)
  have hK : IsCompact K := (isCompact_Icc.prod isCompact_Icc).image hFc
  have hl0 := le_baseModulus h
  have hB0 := le_baseBound h
  obtain ⟨hs0, hs0', he⟩ := basePuncture_pos_and_le_exp h
  have hKp : ∀ q ∈ K, (q.2.1 * conj q.1).im ≠ 0 ∧ ∀ m, 2 * q.2.2 ≠ latticePoint q.1 q.2.1 m := by
    rintro q ⟨⟨a, b⟩, ⟨⟨ha0, ha1⟩, hb0, hb1⟩, rfl⟩
    have hpos : 0 < P.baseModulus + 2 * b * P.baseBound := by nlinarith
    constructor
    · have e : ((F (a, b)).2.1 * conj (F (a, b)).1).im = 2 * π * (P.baseModulus + 2 * b * P.baseBound) := by
        simp [hF, Complex.mul_im]
      rw [e]; exact mul_ne_zero (by positivity) hpos.ne'
    · intro m e
      have hi := congrArg Complex.im e
      have hr := congrArg Complex.re e
      simp [hF, latticePoint] at hi hr
      have hm2 : (m.2 : ℝ) = 0 := by rw [hi]; simp
      rw [hm2] at hr
      rcases le_or_gt m.1 0 with h1 | h1
      · have : (m.1 : ℝ) ≤ 0 := by exact_mod_cast h1
        nlinarith
      · have : (1 : ℝ) ≤ m.1 := by exact_mod_cast h1
        nlinarith
  have hR : 0 < P.bumpRadius := by simp only [LengthIndependentData.bumpRadius]; linarith
  obtain ⟨C, δ, hδ, hδ1, hC⟩ := h.latticeBumpSumLogGrowthBound P.transition P.bumpRadius h.isAdmissible.isSmoothConvexRamp hR K hK hKp
  refine ⟨C, δ, hδ, hδ1, fun τ hτ ζ hζ0 hζ => ?_⟩
  have hq : (P.firstPeriod τ P.baseBound, P.secondPeriod τ P.baseBound, P.polePosition τ P.baseBound) ∈ K := by
    refine ⟨(smoothStep (τ - 2), smoothStep (τ - 4)), ⟨⟨smoothStep_nonneg _, smoothStep_le_one _⟩, smoothStep_nonneg _, smoothStep_le_one _⟩, ?_⟩
    simp [hF, LengthIndependentData.firstPeriod, LengthIndependentData.secondPeriod, LengthIndependentData.polePosition]
  exact (hC _ hq ζ hζ0 hζ).2

lemma exists_latticeBumpSum_pole_bound_of_isOccurringParam (h : DensityHypotheses P) : ∃ C δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧ ∀ τ B, P.IsOccurringParam τ B → ∀ ζ : ℂ, ζ ≠ 0 → ‖ζ‖ ≤ δ →
    latticeBumpSum P.transition P.bumpRadius (P.firstPeriod τ B) (P.secondPeriod τ B) (P.polePosition τ B) (P.polePosition τ B + ζ) ≤ C - Real.log ‖ζ‖ := by
  obtain ⟨C1, δ1, hδ1, -, h1⟩ := exists_latticeBumpSum_pole_bound_of_lt_six h
  obtain ⟨C2, h2⟩ := exists_latticeBumpSum_pole_bound_of_six_le h
  refine ⟨max C1 C2, min δ1 (1 / 2), lt_min hδ1 (by norm_num), min_le_right _ _,
    fun τ B hD ζ hζ0 hζ => ?_⟩
  rcases lt_or_ge τ 6 with hτ | hτ
  · rw [hD.2 hτ]
    linarith [h1 τ hτ ζ hζ0 (hζ.trans (min_le_left _ _)), le_max_left C1 C2]
  · linarith [h2 τ B hτ hD.1 ζ hζ0 (hζ.trans (min_le_right _ _)), le_max_right C1 C2]

end MonopoleEquations.CuspDensityBounds
