import MonopoleEquations.ExponentialDecay.SmallDefectDiscSolutions
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter Metric Polynomial
noncomputable section
namespace MonopoleEquations
namespace PolynomialPerturbationJets
open PlanarFieldEquations

instance instFiniteDimensionalMultilinearMap (d : ℕ) : FiniteDimensional ℝ (MultilinearMap ℝ (fun _ : Fin d => MatterSpace) EquationSpace) := by
  have : Module.Free ℝ MatterSpace := Module.Free.of_divisionRing ℝ MatterSpace
  have : Module.Free ℝ EquationSpace := Module.Free.of_divisionRing ℝ EquationSpace
  exact Module.Finite.multilinearMap

instance instFiniteDimensionalContinuousMultilinearMap (d : ℕ) : FiniteDimensional ℝ (ContinuousMultilinearMap ℝ (fun _ : Fin d => MatterSpace) EquationSpace) :=
  FiniteDimensional.of_injective (ContinuousMultilinearMap.toMultilinearMapLinear (R' := ℝ))
    ContinuousMultilinearMap.toMultilinearMap_injective

def complexCoordL : RealFourSpace →L[ℝ] ℂ := LinearMap.toContinuousLinearMap
  { toFun := planeComplexCoord
    map_add' := fun x y => by apply Complex.ext <;> simp [planeComplexCoord]
    map_smul' := fun c x => by apply Complex.ext <;> simp [planeComplexCoord] }

@[simp] theorem complexCoordL_apply (x : RealFourSpace) : complexCoordL x = planeComplexCoord x := rfl

theorem norm_complexCoord_le (y : RealFourSpace) : ‖planeComplexCoord y‖ ≤ ‖y‖ := by
  have h1 : ‖planeComplexCoord y‖ ^ 2 = y 0 ^ 2 + y 2 ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp [planeComplexCoord]; ring
  have h2 : ‖y‖ ^ 2 = ∑ i, y i ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp
  rw [Fin.sum_univ_four] at h2
  have : ‖planeComplexCoord y‖ ^ 2 ≤ ‖y‖ ^ 2 := by rw [h1, h2]; nlinarith [sq_nonneg (y 1), sq_nonneg (y 3)]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp this

theorem complexCoord_sub_complexCoord (x y : RealFourSpace) : planeComplexCoord y - planeComplexCoord x = planeComplexCoord (y - x) := by
  apply Complex.ext <;> simp [planeComplexCoord]

theorem norm_complexCoord_sub_le (x y : RealFourSpace) : ‖planeComplexCoord y - planeComplexCoord x‖ ≤ ‖y - x‖ := by
  rw [complexCoord_sub_complexCoord]; exact norm_complexCoord_le _

theorem hasDerivAt_tanh (s : ℝ) : HasDerivAt Real.tanh (1 - Real.tanh s ^ 2) s := by
  have hc := (Real.cosh_pos s).ne'
  have h2 := (Real.hasDerivAt_sinh s).div (Real.hasDerivAt_cosh s) hc
  have h : (Real.sinh / Real.cosh) = Real.tanh := funext fun x => (Real.tanh_eq_sinh_div_cosh x).symm
  rw [h] at h2
  refine h2.congr_deriv ?_
  rw [Real.tanh_eq_sinh_div_cosh, div_pow]
  field_simp

theorem abs_tanh_le_one (s : ℝ) : |Real.tanh s| ≤ 1 := by
  rw [Real.tanh_eq_sinh_div_cosh, abs_div, abs_of_pos (Real.cosh_pos s), div_le_one (Real.cosh_pos s)]
  have h1 := Real.cosh_add_sinh s
  have h2 := Real.cosh_sub_sinh s
  have := Real.exp_pos s
  have := Real.exp_pos (-s)
  rw [abs_le]; constructor <;> linarith

def sechDerivPoly (q : ℝ[X]) : ℝ[X] := derivative q * (1 - X ^ 2) - q * X

def evalTanhDivCosh (q : ℝ[X]) (s : ℝ) : ℝ := q.eval (Real.tanh s) / Real.cosh s

theorem hasDerivAt_evalTanhDivCosh (q : ℝ[X]) (s : ℝ) : HasDerivAt (evalTanhDivCosh q) (evalTanhDivCosh (sechDerivPoly q) s) s := by
  have h1 : HasDerivAt (fun s => q.eval (Real.tanh s))
      ((derivative q).eval (Real.tanh s) * (1 - Real.tanh s ^ 2)) s :=
    (q.hasDerivAt (Real.tanh s)).comp s (hasDerivAt_tanh s)
  have h2 := h1.div (Real.hasDerivAt_cosh s) (Real.cosh_pos s).ne'
  unfold evalTanhDivCosh
  refine h2.congr_deriv ?_
  have hc := (Real.cosh_pos s).ne'
  simp only [sechDerivPoly, eval_sub, eval_mul, eval_pow, eval_X, eval_one]
  rw [Real.tanh_eq_sinh_div_cosh]
  field_simp

theorem iteratedDeriv_evalTanhDivCosh (j : ℕ) : ∀ q : ℝ[X], iteratedDeriv j (evalTanhDivCosh q) = evalTanhDivCosh (sechDerivPoly^[j] q) := by
  induction j with
  | zero => intro q; simp
  | succ n ih =>
    intro q
    rw [iteratedDeriv_succ', show deriv (evalTanhDivCosh q) = evalTanhDivCosh (sechDerivPoly q) from funext fun s => (hasDerivAt_evalTanhDivCosh q s).deriv,
      ih, Function.iterate_succ_apply]

theorem sechDerivPoly_C_mul (a : ℝ) (q : ℝ[X]) : sechDerivPoly (C a * q) = C a * sechDerivPoly q := by
  simp only [sechDerivPoly, derivative_mul, derivative_C, zero_mul, zero_add]; ring

theorem iterate_sechDerivPoly_C_mul (j : ℕ) (a : ℝ) : ∀ q : ℝ[X], sechDerivPoly^[j] (C a * q) = C a * sechDerivPoly^[j] q := by
  induction j with
  | zero => intro q; simp
  | succ n ih => intro q; rw [Function.iterate_succ_apply, sechDerivPoly_C_mul, ih, Function.iterate_succ_apply]

theorem cosh_le_exp_abs_sub_mul_cosh (a s : ℝ) : Real.cosh a ≤ Real.exp |a - s| * Real.cosh s := by
  rw [Real.cosh_eq, Real.cosh_eq]
  have h1 : Real.exp a ≤ Real.exp |a - s| * Real.exp s := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith [le_abs_self (a - s)])
  have h2 : Real.exp (-a) ≤ Real.exp |a - s| * Real.exp (-s) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith [neg_abs_le (a - s)])
  nlinarith

theorem cosh_div_cosh_le_exp_six (a s : ℝ) (h : |s - a| ≤ 6) : Real.cosh a / Real.cosh s ≤ Real.exp 6 := by
  rw [div_le_iff₀ (Real.cosh_pos s)]
  refine (cosh_le_exp_abs_sub_mul_cosh a s).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (Real.cosh_pos s).le)
  rwa [abs_sub_comm]

theorem exists_bound_iteratedDeriv_cosh_div_cosh (j : ℕ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ a s : ℝ, |s - a| ≤ 6 →
    |iteratedDeriv j (fun s => Real.cosh a / Real.cosh s) s| ≤ M := by
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    ((sechDerivPoly^[j] 1).continuous.continuousOn)
  refine ⟨Real.exp 6 * max M₀ 0, by positivity, fun a s hs => ?_⟩
  have hf : (fun s => Real.cosh a / Real.cosh s) = evalTanhDivCosh (C (Real.cosh a) * 1) := by
    funext s; simp [evalTanhDivCosh]
  rw [hf, iteratedDeriv_evalTanhDivCosh, iterate_sechDerivPoly_C_mul]
  simp only [evalTanhDivCosh, eval_mul, eval_C]
  have ht : Real.tanh s ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp (abs_tanh_le_one s)
  have hP := hM₀ _ ht
  rw [Real.norm_eq_abs] at hP
  have hca := Real.cosh_pos a
  have hcs := Real.cosh_pos s
  rw [abs_div, abs_mul, abs_of_pos hca, abs_of_pos hcs, mul_div_right_comm]
  exact mul_le_mul (cosh_div_cosh_le_exp_six a s hs) (hP.trans (le_max_left _ _)) (abs_nonneg _) (Real.exp_pos 6).le

end PolynomialPerturbationJets
end MonopoleEquations
