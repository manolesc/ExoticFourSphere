import MonopoleEquations.CollarDepthCharts.DepthStepDerivatives
open scoped ContDiff Topology Real
open Set Filter
noncomputable section
namespace MonopoleEquations.DepthChartInverse
open MonopoleEquations.BubbleGluing

structure SliceInequalities (c : ConstantChoice) (g : GluingData) (be : ℂ → ℝ) (cW y : ℝ) (z : ℂ) : Prop where
  depth_pos : 0 < g.depth
  heightExcess_add_pos : 0 < heightExcess c g be z + g.depth / 10 ^ 6
  lengthScale_pos : 0 < lengthScale c g.depth
  lengthScale_le_widthScale : lengthScale c g.depth ≤ widthScale c g.depth cW y (be z)

def sliceDeriv (c : ConstantChoice) (g : GluingData) (be : ℂ → ℝ) (S : StepFunctionPair) (cW y : ℝ) (z : ℂ) (s : ℝ) : ℝ :=
  let D := heightExcess c g be z
  let a2 := g.depth / 10 ^ 6
  let p := c.lengthOffset + (piecewiseDepth c g z - s) + be z / 2
  (1 + (widthScale c g.depth cW y (be z) - lengthScale c g.depth) * (deriv S.symmetricStep (firstStepDepth S D a2 p / lengthScale c g.depth) * (1 / lengthScale c g.depth))) *
    (1 - D * (deriv S.nearIsometricStep ((p - a2) / ((1 + 1 / 10 ^ 6) * (D + a2))) * (1 / ((1 + 1 / 10 ^ 6) * (D + a2)))))

theorem hasDerivAt_firstCoordOfTransform (c : ConstantChoice) (g : GluingData) (be : ℂ → ℝ) (S : StepFunctionPair) (cW y : ℝ) (z : ℂ) (s : ℝ) :
    HasDerivAt (firstCoordOfTransform c g be S cW y z) (sliceDeriv c g be S cW y z s) s := by
  have hp : HasDerivAt (fun s : ℝ => c.lengthOffset + (piecewiseDepth c g z - s) + be z / 2) (-1) s := by
    have := (((hasDerivAt_id s).const_sub (piecewiseDepth c g z)).const_add c.lengthOffset).add_const (be z / 2)
    exact this
  have hP := (hasDerivAt_firstStepDepth S (heightExcess c g be z) (g.depth / 10 ^ 6) _).comp s hp
  have hQ := (hasDerivAt_secondStepDepth S (widthScale c g.depth cW y (be z)) (lengthScale c g.depth) _).comp s hP
  have := (((hQ.sub_const c.lengthOffset).sub_const (be z / 2)).const_add c.lengthOffset).neg
  unfold firstCoordOfTransform sliceDeriv
  exact this.congr_deriv (by simp only [Function.comp_def]; ring)

theorem div_le_sliceDeriv (c : ConstantChoice) (g : GluingData) (be : ℂ → ℝ) (S : StepFunctionPair) (cW y : ℝ) (z : ℂ)
    (h : SliceInequalities c g be cW y z) (s : ℝ) :
    g.depth / 10 ^ 6 / (|heightExcess c g be z| + g.depth / 10 ^ 6) ≤ sliceDeriv c g be S cW y z s := by
  have h1 := one_le_deriv_secondStepDepth S (widthScale c g.depth cW y (be z)) (lengthScale c g.depth)
    (firstStepDepth S (heightExcess c g be z) (g.depth / 10 ^ 6) (c.lengthOffset + (piecewiseDepth c g z - s) + be z / 2) / lengthScale c g.depth) h.lengthScale_pos h.lengthScale_le_widthScale
  have h2 := div_le_deriv_firstStepDepth S (heightExcess c g be z) (g.depth / 10 ^ 6)
    ((c.lengthOffset + (piecewiseDepth c g z - s) + be z / 2 - g.depth / 10 ^ 6) / ((1 + 1 / 10 ^ 6) * (heightExcess c g be z + g.depth / 10 ^ 6)))
    (by have := h.depth_pos; positivity) h.heightExcess_add_pos
  have hm : 0 ≤ g.depth / 10 ^ 6 / (|heightExcess c g be z| + g.depth / 10 ^ 6) := by have := h.depth_pos; positivity
  unfold sliceDeriv
  nlinarith

theorem strictMono_surjective_of_hasDerivAt_ge_pos {f f' : ℝ → ℝ} {m : ℝ} (hm : 0 < m) (hf : ∀ s, HasDerivAt f (f' s) s)
    (hge : ∀ s, m ≤ f' s) : StrictMono f ∧ Function.Surjective f := by
  have hd : ∀ s, deriv f s = f' s := fun s => (hf s).deriv
  refine ⟨strictMono_of_deriv_pos fun s => by rw [hd]; linarith [hge s], fun v => ?_⟩
  have hdiff : Differentiable ℝ f := fun s => (hf s).differentiableAt
  have key := mul_sub_le_image_sub_of_le_deriv hdiff (fun s => by rw [hd]; exact hge s)
  set R := |v - f 0| / m with hR
  have hR0 : 0 ≤ R := by positivity
  have hmR : m * R = |v - f 0| := by rw [hR]; field_simp
  have k1 := @key 0 R hR0
  have k2 := @key (-R) 0 (by linarith)
  have hab : -R ≤ R := by linarith
  have hv : v ∈ Icc (f (-R)) (f R) := by
    constructor
    · nlinarith [neg_abs_le (v - f 0)]
    · nlinarith [le_abs_self (v - f 0)]
  obtain ⟨s, -, hs⟩ := intermediate_value_Icc hab hdiff.continuous.continuousOn hv
  exact ⟨s, hs⟩

theorem strictMono_surjective_firstCoordOfTransform (c : ConstantChoice) (g : GluingData) (be : ℂ → ℝ) (S : StepFunctionPair) (cW y : ℝ) (z : ℂ)
    (h : SliceInequalities c g be cW y z) :
    StrictMono (firstCoordOfTransform c g be S cW y z) ∧ Function.Surjective (firstCoordOfTransform c g be S cW y z) :=
  strictMono_surjective_of_hasDerivAt_ge_pos (m := g.depth / 10 ^ 6 / (|heightExcess c g be z| + g.depth / 10 ^ 6)) (by have := h.depth_pos; positivity)
    (hasDerivAt_firstCoordOfTransform c g be S cW y z) (div_le_sliceDeriv c g be S cW y z h)

theorem sliceDeriv_pos (c : ConstantChoice) (g : GluingData) (be : ℂ → ℝ) (S : StepFunctionPair) (cW y : ℝ) (z : ℂ)
    (h : SliceInequalities c g be cW y z) (s : ℝ) : 0 < sliceDeriv c g be S cW y z s :=
  lt_of_lt_of_le (by have := h.depth_pos; positivity) (div_le_sliceDeriv c g be S cW y z h s)

end MonopoleEquations.DepthChartInverse
