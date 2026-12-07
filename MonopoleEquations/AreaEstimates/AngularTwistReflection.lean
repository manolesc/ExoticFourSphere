import MonopoleEquations.AreaEstimates.ModulusChange
open scoped ContDiff Topology Real ComplexConjugate
open Set Metric Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.NeckGluingCoordinates
open MonopoleEquations.SurfaceDegenerationHypotheses MonopoleEquations.BubbleGluing

theorem angularTwist_add_int_mul_two_pi (t : TwistFunctions) (θ : ℝ) (k : ℤ) : t.angularTwist (θ + k * (2 * π)) = t.angularTwist θ + k := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    push_cast at ih ⊢
    rw [show θ + (n + 1) * (2 * π) = θ + n * (2 * π) + 2 * π by ring, t.angularTwist_add_two_pi, ih]; ring
  | pred n ih =>
    push_cast
    have := t.angularTwist_add_two_pi (θ + (-n - 1) * (2 * π))
    rw [show θ + (-n - 1) * (2 * π) + 2 * π = θ + ((-(n : ℤ) : ℤ) : ℝ) * (2 * π) by push_cast; ring, ih] at this
    push_cast at this; linarith

theorem angularTwist_int_mul_two_pi_add_of_abs_le (t : TwistFunctions) (θ : ℝ) (k : ℤ) (hθ : |θ| ≤ 2) : t.angularTwist (k * (2 * π) + θ) = k := by
  rw [add_comm, angularTwist_add_int_mul_two_pi]
  have := Real.pi_gt_three
  rw [t.angularTwist_eq_zero θ (by linarith [(abs_le.1 hθ).1]) (abs_le.1 hθ).2, zero_add]

theorem areaCoord_add_int_mul_depth (g : GluingData) (s : ℝ) (n : ℤ) : g.areaCoord (s + n * g.depth) = g.areaCoord s + n := by
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih =>
    push_cast at ih ⊢
    rw [show s + (n + 1) * g.depth = s + n * g.depth + g.depth by ring, g.areaCoord_add_depth, ih]; ring
  | pred n ih =>
    push_cast
    have := g.areaCoord_add_depth (s + (-n - 1) * g.depth)
    rw [show s + (-n - 1) * g.depth + g.depth = s + ((-(n : ℤ) : ℤ) : ℝ) * g.depth by push_cast; ring, ih] at this
    push_cast at this; linarith

theorem eq_of_isReflection_of_isReflection (g : GluingData) {z z₁ z₂ : ℂ} (h1 : g.IsReflection z z₁) (h2 : g.IsReflection z z₂) : z₁ = z₂ := by
  have hm : StrictMono g.areaCoord := strictMono_of_deriv_pos g.deriv_areaCoord_pos
  apply Complex.ext
  · apply hm.injective; rw [h1.2, h2.2]
  · rw [h1.1, h2.1]

theorem reflection_re (P : LengthIndependentData) (x : ℂ) : (P.reflection x).re = -x.re - P.baseModulus * P.twists.angularTwist x.im := by
  simp [LengthIndependentData.reflection]
theorem reflection_im (P : LengthIndependentData) (x : ℂ) : (P.reflection x).im = x.im := by
  simp [LengthIndependentData.reflection]

theorem reflection_latticePoint_add (P : LengthIndependentData) (j k : ℤ) (u : ℂ) (hu : |u.im| ≤ 2) :
    P.reflection (rectangularLatticePoint P.baseModulus j k + u) = rectangularLatticePoint P.baseModulus (-j - k) k - conj u := by
  have hg : P.twists.angularTwist (rectangularLatticePoint P.baseModulus j k + u).im = k := by
    have : (rectangularLatticePoint P.baseModulus j k + u).im = k * (2 * π) + u.im := by simp [rectangularLatticePoint]
    rw [this, angularTwist_int_mul_two_pi_add_of_abs_le _ _ _ hu]
  apply Complex.ext
  · rw [reflection_re, hg]; simp [rectangularLatticePoint]; ring
  · rw [reflection_im]; simp [rectangularLatticePoint]

end MonopoleEquations.NeckGluingCoordinates
