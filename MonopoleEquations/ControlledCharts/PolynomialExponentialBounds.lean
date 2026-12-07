import MonopoleEquations.ControlledCharts.ModelBlendWeightDerivBounds
open scoped ContDiff Topology Real RealInnerProductSpace Nat
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.TubeChartEstimates
open MonopoleEquations MonopoleEquations.BubbleGluing

lemma isControlledHolomorphicChart_mono {c : ConstantChoice} {L : ℝ} {u : ComplexTwoSpace} {Φ : ComplexTwoSpace → ComplexTwoSpace} {C C' ε ε' : ℝ} (h : IsControlledHolomorphicChart c L u Φ C ε) (hC : C ≤ C')
    (hC0 : 0 < C) (hε : ε ≤ ε') (hP : 0 ≤ ∏ D, (c.lengthOffset + c.depth D u)) : IsControlledHolomorphicChart c L u Φ C' ε' := by
  obtain ⟨hctr, hhol, hbd, hpos, hlam, hmult, hnear⟩ := h
  refine ⟨hctr, hhol, fun x hx => ⟨(hbd x hx).1, fun j hj => ((hbd x hx).2 j hj).trans hC⟩, ?_, ?_, ?_, ?_⟩
  · intro x hx v
    refine le_trans ?_ (hpos x hx v)
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hC0 hC) (by positivity)
  · intro D x hx
    obtain ⟨h1, h2, h3⟩ := hlam D x hx
    exact ⟨h1, h2, fun j hj => (h3 j hj).trans hC⟩
  · obtain ⟨n, hn, hle⟩ := hmult
    exact ⟨n, hn, hle.trans (mul_le_mul_of_nonneg_right hC hP)⟩
  · intro x hx
    obtain ⟨h1, h2, h3, h4⟩ := hnear x hx
    exact ⟨h1, h2, h3, fun j hj => ⟨((h4 j hj).1).trans hε, ((h4 j hj).2.1).trans hε, ((h4 j hj).2.2).trans hε⟩⟩

def polyExpBoundConstant : ℝ := Real.exp (6 / 25) * (32 ! / (6 / 25) ^ 32)

lemma one_add_pow_mul_exp_le (a : ℝ) (ha : 0 ≤ a) :
    (1 + a) ^ 32 * Real.exp (-(49 / 100 * a)) ≤ polyExpBoundConstant * Real.exp (-(a / 4)) := by
  have h := pow_mul_exp_neg_le_factorial_div 32 (c := 6 / 25) (a := 1 + a) (by norm_num) (by linarith)
  have e1 : Real.exp (-(49 / 100 * a)) = Real.exp (-(6 / 25 * (1 + a))) * Real.exp (6 / 25) * Real.exp (-(a / 4)) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  rw [e1]
  unfold polyExpBoundConstant
  have h2 : 0 < Real.exp (6 / 25) * Real.exp (-(a / 4)) := by positivity
  calc (1 + a) ^ 32 * (Real.exp (-(6 / 25 * (1 + a))) * Real.exp (6 / 25) * Real.exp (-(a / 4)))
      = ((1 + a) ^ 32 * Real.exp (-(6 / 25 * (1 + a)))) * (Real.exp (6 / 25) * Real.exp (-(a / 4))) := by ring
    _ ≤ (32 ! / (6 / 25) ^ 32) * (Real.exp (6 / 25) * Real.exp (-(a / 4))) := by gcongr
    _ = _ := by ring

lemma mul_exp_radius_le_exp_mul_exp_neg {A r raw x : ℝ} (hr : 0 < r) (hr1 : r ≤ 1 / 10 ^ 6) (hA : 0 ≤ A) (hraw : 0 ≤ raw)
    (hx : x ≤ Real.exp (-(raw / 2))) (hx0 : 0 ≤ x) :
    x * Real.exp (2 * (r * (A + raw))) ≤ Real.exp (A / 2) * Real.exp (-(49 / 100 * (A + raw))) := by
  calc x * Real.exp (2 * (r * (A + raw))) ≤ Real.exp (-(raw / 2)) * Real.exp (2 * (r * (A + raw))) := by gcongr
    _ = Real.exp (-(raw / 2) + 2 * (r * (A + raw))) := by rw [Real.exp_add]
    _ ≤ Real.exp (A / 2 + -(49 / 100 * (A + raw))) := by
        apply Real.exp_le_exp.2
        have : r * (A + raw) ≤ (A + raw) / 10 ^ 6 := by
          have := mul_le_mul_of_nonneg_right hr1 (show 0 ≤ A + raw by linarith)
          linarith
        nlinarith
    _ = _ := by rw [Real.exp_add]

end MonopoleEquations.TubeChartEstimates
