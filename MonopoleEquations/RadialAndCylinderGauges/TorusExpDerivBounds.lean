import MonopoleEquations.RadialAndCylinderGauges.LeftHalfPlaneExpBoundedClosure
open scoped ContDiff Topology Quaternion
open Filter Metric
open scoped Nat
noncomputable section
namespace MonopoleEquations
namespace LeftHalfPlaneExpBounds
open PlanarFieldEquations

section
variable {R : Type} [NormedRing R] [NormedAlgebra ℝ R]

lemma iteratedDeriv_eq_pow_mul_of_hasDerivAt {T : ℝ → R} {X : R} (hd : ∀ θ, HasDerivAt T (X * T θ) θ) (k : ℕ) :
    iteratedDeriv k T = fun θ => X ^ k * T θ := by
  induction k with
  | zero => funext θ; simp
  | succ k ih =>
    rw [iteratedDeriv_succ, ih]
    funext θ
    rw [((hd θ).const_mul (X ^ k)).deriv, pow_succ, mul_assoc]

lemma norm_pow_mul_le (X y : R) (k : ℕ) : ‖X ^ k * y‖ ≤ ‖X‖ ^ k * ‖y‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_assoc, pow_succ']
    calc ‖X * (X ^ k * y)‖ ≤ ‖X‖ * ‖X ^ k * y‖ := norm_mul_le _ _
      _ ≤ ‖X‖ * (‖X‖ ^ k * ‖y‖) := mul_le_mul_of_nonneg_left ih (norm_nonneg _)
      _ = ‖X‖ * ‖X‖ ^ k * ‖y‖ := by ring

lemma norm_iteratedFDeriv_le_norm_pow_of_hasDerivAt {T : ℝ → R} {X : R} (hd : ∀ θ, HasDerivAt T (X * T θ) θ) (hb : ∀ θ, ‖T θ‖ ≤ 1)
    (k : ℕ) (θ : ℝ) : ‖iteratedFDeriv ℝ k T θ‖ ≤ ‖X‖ ^ k := by
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_pow_mul_of_hasDerivAt hd]
  calc ‖X ^ k * T θ‖ ≤ ‖X‖ ^ k * ‖T θ‖ := norm_pow_mul_le _ _ _
    _ ≤ ‖X‖ ^ k * 1 := mul_le_mul_of_nonneg_left (hb θ) (pow_nonneg (norm_nonneg X) k)
    _ = ‖X‖ ^ k := mul_one _
end

lemma norm_quaternionExpJ (α : ℝ) : ‖quaternionExpJ α‖ = 1 := by
  have h : ‖quaternionExpJ α‖ * ‖quaternionExpJ α‖ = Real.cos α ^ 2 + Real.sin α ^ 2 := by
    rw [← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
    simp [quaternionExpJ, quaternionMk]
  rw [Real.cos_sq_add_sin_sq] at h
  nlinarith [norm_nonneg (quaternionExpJ α)]

lemma norm_torusExp_le_one (y : Fin 4 → ℝ) (θ : ℝ) : ‖torusExp y θ‖ ≤ 1 := by
  have hc : ∀ x : ℝ, ‖Complex.exp ((θ : ℂ) * (x : ℂ) * Complex.I)‖ = 1 := fun x => by
    rw [show (θ : ℂ) * (x : ℂ) * Complex.I = ((θ * x : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  refine norm_prod_le_iff.2 ⟨?_, ?_⟩
  · refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
    fin_cases i <;> simp [torusExp, norm_quaternionExpJ]
  · refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
    fin_cases i <;> simp [torusExp, hc]

def rotatedTorusElement (b : ℝ) (y : Fin 4 → ℝ) (θ : ℝ) : SpinGaugeMonoid 2 2 := rotationLift (b * θ) (torusExp y θ)
def halfOppositeVector (b : ℝ) : Fin 4 → ℝ := ![-b / 2, b / 2, 0, 0]
def torusAlgebraTriple (b : ℝ) (y : Fin 4 → ℝ) : SpinGaugeMonoid 2 2 :=
  ((InfinitesimalGaugeAlgebra.toGaugeAlgebra (torusVector (halfOppositeVector b))).1 0, (InfinitesimalGaugeAlgebra.toGaugeAlgebra (torusVector (halfOppositeVector b))).1 1, InfinitesimalGaugeAlgebra.toGaugeAlgebra (torusVector y))

lemma rotatedTorusElement_eq (b : ℝ) (y : Fin 4 → ℝ) :
    rotatedTorusElement b y = fun θ => ((torusExp (halfOppositeVector b) θ).1 0, (torusExp (halfOppositeVector b) θ).1 1, torusExp y θ) := by
  funext θ
  simp only [rotatedTorusElement, rotationLift, torusExp, halfOppositeVector]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Prod.mk.injEq, and_true]
  constructor <;> congr 1 <;> ring

lemma norm_rotatedTorusElement_le_one (b : ℝ) (y : Fin 4 → ℝ) (θ : ℝ) : ‖rotatedTorusElement b y θ‖ ≤ 1 := by
  rw [rotatedTorusElement_eq]
  have h0 : ∀ i : Fin 2, ‖(torusExp (halfOppositeVector b) θ).1 i‖ ≤ 1 := fun i =>
    (norm_le_pi_norm _ i).trans ((norm_fst_le _).trans (norm_torusExp_le_one _ θ))
  exact norm_prod_le_iff.2 ⟨h0 0, norm_prod_le_iff.2 ⟨h0 1, norm_torusExp_le_one y θ⟩⟩

lemma hasDerivAt_torusExp_fst_apply (hder : ∀ y θ, HasDerivAt (torusExp y) (InfinitesimalGaugeAlgebra.toGaugeAlgebra (torusVector y) * torusExp y θ) θ)
    (z : Fin 4 → ℝ) (i : Fin 2) (θ : ℝ) :
    HasDerivAt (fun θ => (torusExp z θ).1 i) ((InfinitesimalGaugeAlgebra.toGaugeAlgebra (torusVector z)).1 i * (torusExp z θ).1 i) θ := by
  have h1 := (ContinuousLinearMap.fst ℝ (Fin 2 → ℍ) (Fin 2 → ℂ)).hasFDerivAt.comp_hasDerivAt θ (hder z θ)
  exact hasDerivAt_pi.1 h1 i

lemma hasDerivAt_rotatedTorusElement (hder : ∀ y θ, HasDerivAt (torusExp y) (InfinitesimalGaugeAlgebra.toGaugeAlgebra (torusVector y) * torusExp y θ) θ)
    (b : ℝ) (y : Fin 4 → ℝ) (θ : ℝ) : HasDerivAt (rotatedTorusElement b y) (torusAlgebraTriple b y * rotatedTorusElement b y θ) θ := by
  rw [rotatedTorusElement_eq]
  exact (hasDerivAt_torusExp_fst_apply hder (halfOppositeVector b) 0 θ).prodMk ((hasDerivAt_torusExp_fst_apply hder (halfOppositeVector b) 1 θ).prodMk (hder y θ))

lemma contDiff_rotatedTorusElement (hT : ∀ y, ContDiff ℝ ∞ (torusExp y)) (b : ℝ) (y : Fin 4 → ℝ) : ContDiff ℝ ∞ (rotatedTorusElement b y) := by
  rw [rotatedTorusElement_eq]
  have h := contDiff_pi.1 (hT (halfOppositeVector b)).fst
  exact (h 0).prodMk ((h 1).prodMk (hT y))

lemma exists_norm_iteratedFDeriv_fieldSymmetryAction_le (hder : ∀ y θ, HasDerivAt (torusExp y) (InfinitesimalGaugeAlgebra.toGaugeAlgebra (torusVector y) * torusExp y θ) θ)
    (hT : ∀ y, ContDiff ℝ ∞ (torusExp y)) (hX : ContDiff ℝ ∞ (fieldSymmetryAction : SpinGaugeMonoid 2 2 → _)) (b : ℝ) (y : Fin 4 → ℝ) :
    ∃ M : ℕ → ℝ, ∀ n θ, ‖iteratedFDeriv ℝ n (fun θ => fieldSymmetryAction (rotatedTorusElement b y θ)) θ‖ ≤ M n := by
  have hK := contDiff_rotatedTorusElement hT b y
  have hcpt : IsCompact (closedBall (0 : SpinGaugeMonoid 2 2) 1) := isCompact_closedBall 0 1
  have hB : ∀ i : ℕ, ∃ B, ∀ x ∈ closedBall (0 : SpinGaugeMonoid 2 2) 1, ‖iteratedFDeriv ℝ i fieldSymmetryAction x‖ ≤ B := fun i =>
    hcpt.exists_bound_of_continuousOn ((hX.continuous_iteratedFDeriv (natCast_le_top i)).continuousOn)
  choose B hB using hB
  refine ⟨fun n => n ! * (∑ i ∈ Finset.range (n + 1), |B i|) * ‖torusAlgebraTriple b y‖ ^ n, fun n θ => ?_⟩
  have hmem : rotatedTorusElement b y θ ∈ closedBall (0 : SpinGaugeMonoid 2 2) 1 := by simpa using norm_rotatedTorusElement_le_one b y θ
  exact norm_iteratedFDeriv_comp_le hX hK (natCast_le_top n) θ
    (fun i hi => (hB i _ hmem).trans ((le_abs_self _).trans
      (Finset.single_le_sum (f := fun i => |B i|) (fun _ _ => abs_nonneg _)
        (Finset.mem_range.2 (by omega)))))
    (fun i _ _ => norm_iteratedFDeriv_le_norm_pow_of_hasDerivAt (hasDerivAt_rotatedTorusElement hder b y) (norm_rotatedTorusElement_le_one b y) i θ)

end LeftHalfPlaneExpBounds
end MonopoleEquations
