import MonopoleEquations.ThinTubeGluing.RotatedSlitPlaneArgBranch
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace SlitPlaneSeedPullback
open PlanarFieldEquations DeckPeriodicTubeSolutions

section
variable [Fact FrameChangeActionProperties]

theorem fieldSymmetryAction_mul_of_mem_unitary {k k' : SpinGaugeMonoid 2 2} (hk : k ∈ unitary (SpinGaugeMonoid 2 2)) (hk' : k' ∈ unitary (SpinGaugeMonoid 2 2)) (v : FieldSpace) :
    fieldSymmetryAction (k * k') v = fieldSymmetryAction k (fieldSymmetryAction k' v) := ((Fact.out : FrameChangeActionProperties).1 k k' hk hk').1 v
theorem fieldSymmetryAction_one_apply (v : FieldSpace) : fieldSymmetryAction 1 v = v := (Fact.out : FrameChangeActionProperties).2.1 v
theorem rotationLift_mem_unitary (α : ℝ) {h : GaugeAmbientAlgebra 2 2} (hh : h ∈ unitary (GaugeAmbientAlgebra 2 2)) : rotationLift α h ∈ unitary (SpinGaugeMonoid 2 2) :=
  (Fact.out : FrameChangeActionProperties).2.2.2.2.1 α h hh
theorem rotationLift_add_mul (α β : ℝ) (h h' : GaugeAmbientAlgebra 2 2) : rotationLift (α + β) (h * h') = rotationLift α h * rotationLift β h' :=
  (Fact.out : FrameChangeActionProperties).2.2.2.2.2.1 α β h h'
theorem negationLift_eq_rotationLift : negationLift = rotationLift (-Real.pi) imaginaryUnitGauge := (Fact.out : FrameChangeActionProperties).2.2.2.2.2.2.1
theorem imaginaryUnitGauge_mem_unitary : imaginaryUnitGauge ∈ unitary (GaugeAmbientAlgebra 2 2) := (Fact.out : FrameChangeActionProperties).2.2.2.2.2.2.2.2.1
theorem torusExp_mem_unitary (y : Fin 4 → ℝ) (θ : ℝ) : torusExp y θ ∈ unitary (GaugeAmbientAlgebra 2 2) :=
  (Fact.out : FrameChangeActionProperties).2.2.2.2.2.2.2.2.2.1 y θ
theorem torusExp_add (y : Fin 4 → ℝ) (θ θ' : ℝ) : torusExp y (θ + θ') = torusExp y θ * torusExp y θ' :=
  (Fact.out : FrameChangeActionProperties).2.2.2.2.2.2.2.2.2.2.1 y θ θ'
theorem hasDerivAt_torusExp (y : Fin 4 → ℝ) (θ : ℝ) : HasDerivAt (torusExp y) (InfinitesimalGaugeAlgebra.toGaugeAlgebra (torusVector y) * torusExp y θ) θ :=
  (Fact.out : FrameChangeActionProperties).2.2.2.2.2.2.2.2.2.2.2.2.1 y θ
theorem contDiff_fieldSymmetryAction : ContDiff ℝ ∞ (fieldSymmetryAction : SpinGaugeMonoid 2 2 → _) := (Fact.out : FrameChangeActionProperties).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem negationLift_mem_unitary : negationLift ∈ unitary (SpinGaugeMonoid 2 2) := by rw [negationLift_eq_rotationLift]; exact rotationLift_mem_unitary _ imaginaryUnitGauge_mem_unitary
theorem rotationLift_eq_rotationLift_zero_mul (α : ℝ) (h : GaugeAmbientAlgebra 2 2) : rotationLift α h = rotationLift 0 h * rotationLift α 1 := by
  rw [← rotationLift_add_mul, zero_add, mul_one]

end

theorem torusExp_zero (y : Fin 4 → ℝ) : torusExp y 0 = 1 := by
  refine Prod.ext (funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩)) (funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩)) <;>
    simp [torusExp, quaternionExpJ_zero]

theorem rotationLift_zero_one : rotationLift 0 (1 : GaugeAmbientAlgebra 2 2) = 1 := by rw [rotationLift_zero]; rfl

theorem fieldSymmetryAction_rotationLift_pi_seed_neg [Fact FrameChangeActionProperties] [Fact SeedReferenceProperties] [Fact ActionKernelProperties] [Fact BifundamentalDoubletFirstRepKernel] (y : Fin 4 → ℝ) (hy : y ∈ positiveClassTypes)
    (w : ℂ) : fieldSymmetryAction (rotationLift Real.pi (torusExp (-(3 / 2 : ℝ) • y) (2 * Real.pi))) (hyperbolicProductSeed (-w)) = hyperbolicProductSeed w := by
  have hS := ((Fact.out : SeedReferenceProperties).2.2.2.1 (-w)).1
  rw [neg_neg] at hS
  rw [hS, ← fieldSymmetryAction_mul_of_mem_unitary (rotationLift_mem_unitary _ (torusExp_mem_unitary _ _)) negationLift_mem_unitary, negationLift_eq_rotationLift, ← rotationLift_add_mul, add_neg_cancel, rotationLift_zero]
  exact ((Fact.out : ActionKernelProperties).2.2.1 _ (torusExp_mul_imaginaryUnitGauge_mem_actionKernel y hy)).2.2.2.2.1 _

theorem exp_three_pi_mul_I : Complex.exp (3 * Real.pi * Complex.I) = -1 := by
  rw [show (3 : ℂ) * Real.pi * Complex.I = ((1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) + Real.pi * Complex.I by
    push_cast; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, Complex.exp_pi_mul_I, one_mul]

theorem fieldSymmetryAction_rotationLift_int_mul_pi_seed [Fact FrameChangeActionProperties] [Fact SeedReferenceProperties] [Fact ActionKernelProperties] [Fact BifundamentalDoubletFirstRepKernel] (y : Fin 4 → ℝ) (hy : y ∈ positiveClassTypes)
    (m : ℤ) : ∀ z : ℂ, fieldSymmetryAction (rotationLift (Real.pi * m) (torusExp (-(3 / 2 : ℝ) • y) (2 * Real.pi * m)))
      (hyperbolicProductSeed (Complex.exp (3 * Real.pi * m * Complex.I) * z)) = hyperbolicProductSeed z := by
  have hU : ∀ i : ℤ, rotationLift (Real.pi * i) (torusExp (-(3 / 2 : ℝ) • y) (2 * Real.pi * i)) ∈ unitary (SpinGaugeMonoid 2 2) :=
    fun i => rotationLift_mem_unitary _ (torusExp_mem_unitary _ _)
  have hsplit : ∀ i : ℤ, rotationLift (Real.pi * ((i + 1 : ℤ) : ℝ)) (torusExp (-(3 / 2 : ℝ) • y) (2 * Real.pi * ((i + 1 : ℤ) : ℝ))) =
      rotationLift (Real.pi * i) (torusExp (-(3 / 2 : ℝ) • y) (2 * Real.pi * i)) *
        rotationLift Real.pi (torusExp (-(3 / 2 : ℝ) • y) (2 * Real.pi)) := by
    intro i
    rw [← rotationLift_add_mul, ← torusExp_add]; congr 1 <;> push_cast <;> ring_nf
  have hexp : ∀ i : ℤ, ∀ z : ℂ, Complex.exp (3 * Real.pi * ((i + 1 : ℤ) : ℂ) * Complex.I) * z =
      -(Complex.exp (3 * Real.pi * (i : ℂ) * Complex.I) * z) := by
    intro i z
    rw [show (3 : ℂ) * Real.pi * ((i + 1 : ℤ) : ℂ) * Complex.I = 3 * Real.pi * (i : ℂ) * Complex.I +
      3 * Real.pi * Complex.I by push_cast; ring, Complex.exp_add, exp_three_pi_mul_I]; ring
  induction m using Int.induction_on with
  | zero =>
    intro z
    simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, one_mul, torusExp_zero, rotationLift_zero_one]
    exact fieldSymmetryAction_one_apply _
  | succ i ih =>
    intro z
    have e1 := hsplit i
    have e2 := hexp i z
    have h0 := ih z
    push_cast at e1 e2 h0 ⊢
    rw [e1, e2, fieldSymmetryAction_mul_of_mem_unitary (rotationLift_mem_unitary _ (torusExp_mem_unitary _ _)) (rotationLift_mem_unitary _ (torusExp_mem_unitary _ _)), fieldSymmetryAction_rotationLift_pi_seed_neg y hy]
    exact h0
  | pred i ih =>
    intro z
    have e1 := hsplit (-(i : ℤ) - 1)
    have e2 := hexp (-(i : ℤ) - 1) z
    have h0 := ih z
    simp only [sub_add_cancel] at e1 e2
    push_cast at e1 e2 h0 ⊢
    rw [e1, e2, fieldSymmetryAction_mul_of_mem_unitary (rotationLift_mem_unitary _ (torusExp_mem_unitary _ _)) (rotationLift_mem_unitary _ (torusExp_mem_unitary _ _)), fieldSymmetryAction_rotationLift_pi_seed_neg y hy] at h0
    exact h0

theorem toBranchedFrameVariation_seed_eq_of_exp [Fact FrameChangeActionProperties] [Fact SeedReferenceProperties] [Fact ActionKernelProperties] [Fact BifundamentalDoubletFirstRepKernel] (y : Fin 4 → ℝ) (hy : y ∈ positiveClassTypes)
    {u : ℂ} (hu : u ≠ 0) {θ : ℝ} (h : ((‖u‖ : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) = u) :
    toBranchedFrameVariation y hyperbolicProductSeed u = fieldSymmetryAction (rotationLift (θ / 2) (torusExp (-(3 / 2 : ℝ) • y) θ))
      (hyperbolicProductSeed (((‖u‖ ^ (3 / 2 : ℝ) : ℝ) : ℂ) * Complex.exp (((3 / 2 : ℝ) * θ : ℝ) * Complex.I))) := by
  obtain ⟨m, hm⟩ := exists_eq_arg_add_two_pi_mul_of_norm_mul_exp hu h
  have hz : ((‖u‖ ^ (3 / 2 : ℝ) : ℝ) : ℂ) * Complex.exp (((3 / 2 : ℝ) * θ : ℝ) * Complex.I) =
      Complex.exp (3 * Real.pi * m * Complex.I) * threeHalvesPow u := by
    rw [threeHalvesPow_eq_norm_rpow_mul_exp_arg hu, hm, mul_left_comm, ← Complex.exp_add]; congr 2; push_cast; ring
  have hk : rotationLift (θ / 2) (torusExp (-(3 / 2 : ℝ) • y) θ) =
      branchedFrameChange y u * rotationLift (Real.pi * m) (torusExp (-(3 / 2 : ℝ) • y) (2 * Real.pi * m)) := by
    rw [branchedFrameChange, ← rotationLift_add_mul, ← torusExp_add, hm, show (Complex.arg u + 2 * Real.pi * m) / 2 =
      Complex.arg u / 2 + Real.pi * m by ring]
  rw [hz, hk, fieldSymmetryAction_mul_of_mem_unitary (k := branchedFrameChange y u) (rotationLift_mem_unitary _ (torusExp_mem_unitary _ _)) (rotationLift_mem_unitary _ (torusExp_mem_unitary _ _)),
    fieldSymmetryAction_rotationLift_int_mul_pi_seed y hy m]
  rfl

def argDifferentialTerm (Y : Fin 4 → ℝ) (u : ℂ) : FieldSpace := WithLp.toLp 2 (WithLp.toLp 2
  ![(-(Real.exp (-branchedCoverMetric.logConformalFactor u) * u.im / ‖u‖ ^ 2)) • torusVector Y, 0, (Real.exp (-branchedCoverMetric.logConformalFactor u) * u.re / ‖u‖ ^ 2) • torusVector Y, 0], 0)

theorem toBranchedFrame_eq_variation_add_argDifferentialTerm (y : Fin 4 → ℝ) (c : ℂ → FieldSpace) (u : ℂ) : toBranchedFrame y c u = toBranchedFrameVariation y c u + argDifferentialTerm ((3 / 2 : ℝ) • y) u := rfl

theorem toBranchedFrame_seed_of_mem_rotatedSlitPlane [Fact FrameChangeActionProperties] [Fact SeedReferenceProperties] [Fact ActionKernelProperties] [Fact BifundamentalDoubletFirstRepKernel] (y : Fin 4 → ℝ) (hy : y ∈ positiveClassTypes)
    (β : ℝ) {u : ℂ} (hu : u ∈ rotatedSlitPlane β) :
    toBranchedFrame y hyperbolicProductSeed u = fieldSymmetryAction (rotationLift (argBranch β u / 2) (torusExp (-(3 / 2 : ℝ) • y) (argBranch β u))) (hyperbolicProductSeed (rotatedThreeHalvesPow β u)) +
      argDifferentialTerm ((3 / 2 : ℝ) • y) u := by
  rw [toBranchedFrame_eq_variation_add_argDifferentialTerm, toBranchedFrameVariation_seed_eq_of_exp y hy (ne_zero_of_mem_rotatedSlitPlane β hu) (norm_mul_exp_argBranch_mul_I β u), rotatedThreeHalvesPow_eq_norm_rpow_mul_exp β hu]

end SlitPlaneSeedPullback
end MonopoleEquations
