import MonopoleEquations.BundlePairOrientation.BundlePairWithSymbol

noncomputable section
namespace MonopoleEquations
namespace BlockRotationComplexStructure

section
variable {W W' W'' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [NormedAddCommGroup W''] [InnerProductSpace ℝ W'']

theorem orthogonalSum_ext {z z' : OrthogonalSum W W'} (h1 : orthogonalSumFst W W' z = orthogonalSumFst W W' z') (h2 : orthogonalSumSnd W W' z = orthogonalSumSnd W W' z') :
    z = z' := WithLp.ofLp_injective 2 (Prod.ext h1 h2)

@[simp] theorem orthogonalSumFst_orthogonalSumProd {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] (f : A →L[ℝ] W)
    (g : A →L[ℝ] W') (x : A) : orthogonalSumFst W W' (orthogonalSumProd f g x) = f x := rfl
@[simp] theorem orthogonalSumSnd_orthogonalSumProd {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] (f : A →L[ℝ] W)
    (g : A →L[ℝ] W') (x : A) : orthogonalSumSnd W W' (orthogonalSumProd f g x) = g x := rfl

def doubleInl (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] : W →L[ℝ] OrthogonalSum W W :=
  orthogonalSumProd (ContinuousLinearMap.id ℝ W) 0
def doubleInr (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] : W →L[ℝ] OrthogonalSum W W :=
  orthogonalSumProd 0 (ContinuousLinearMap.id ℝ W)

def blockOperator (a b c d : W →L[ℝ] W') : OrthogonalSum W W →L[ℝ] OrthogonalSum W' W' :=
  doubleInl W' ∘L a ∘L orthogonalSumFst W W + doubleInl W' ∘L b ∘L orthogonalSumSnd W W + doubleInr W' ∘L c ∘L orthogonalSumFst W W +
    doubleInr W' ∘L d ∘L orthogonalSumSnd W W

@[simp] theorem orthogonalSumFst_blockOperator (a b c d : W →L[ℝ] W') (z : OrthogonalSum W W) :
    orthogonalSumFst W' W' (blockOperator a b c d z) = a (orthogonalSumFst W W z) + b (orthogonalSumSnd W W z) := by
  simp [blockOperator, doubleInl, doubleInr]
@[simp] theorem orthogonalSumSnd_blockOperator (a b c d : W →L[ℝ] W') (z : OrthogonalSum W W) :
    orthogonalSumSnd W' W' (blockOperator a b c d z) = c (orthogonalSumFst W W z) + d (orthogonalSumSnd W W z) := by
  simp [blockOperator, doubleInl, doubleInr]

theorem blockOperator_comp_blockOperator (a b c d : W' →L[ℝ] W'') (a' b' c' d' : W →L[ℝ] W') :
    blockOperator a b c d ∘L blockOperator a' b' c' d' =
      blockOperator (a ∘L a' + b ∘L c') (a ∘L b' + b ∘L d') (c ∘L a' + d ∘L c') (c ∘L b' + d ∘L d') := by
  ext1 z; apply orthogonalSum_ext <;> simp <;> abel

theorem orthogonalSumProd_eq_blockOperator (f : W →L[ℝ] W') (g : W →L[ℝ] W') :
    orthogonalSumProd (f ∘L orthogonalSumFst W W) (g ∘L orthogonalSumSnd W W) = blockOperator f 0 0 g := by
  ext1 z; apply orthogonalSum_ext <;> simp

theorem orthogonalSumMap_eq_blockOperator (f g : W →L[ℝ] W') : orthogonalSumMap f g = blockOperator f 0 0 g := orthogonalSumProd_eq_blockOperator f g

theorem one_eq_blockOperator : (1 : OrthogonalSum W W →L[ℝ] OrthogonalSum W W) = blockOperator 1 0 0 1 := by
  ext1 z; apply orthogonalSum_ext <;> simp

theorem blockOperator_mul_blockOperator (a b c d a' b' c' d' : W →L[ℝ] W) :
    blockOperator a b c d * blockOperator a' b' c' d' =
      blockOperator (a * a' + b * c') (a * b' + b * d') (c * a' + d * c') (c * b' + d * d') :=
  blockOperator_comp_blockOperator a b c d a' b' c' d'

end

section
variable {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W']

theorem blockOperator_congr {a b c d a' b' c' d' : W →L[ℝ] W'} (h1 : a = a') (h2 : b = b') (h3 : c = c')
    (h4 : d = d') : blockOperator a b c d = blockOperator a' b' c' d' := by subst h1 h2 h3 h4; rfl

theorem neg_blockOperator (a b c d : W →L[ℝ] W') : -blockOperator a b c d = blockOperator (-a) (-b) (-c) (-d) := by
  ext1 z; apply orthogonalSum_ext <;> simp <;> abel

def standardComplexStructure (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] : OrthogonalSum W W →L[ℝ] OrthogonalSum W W :=
  blockOperator 0 (-1) 1 0

theorem standardComplexStructure_mul_self : standardComplexStructure W * standardComplexStructure W = -1 := by
  rw [standardComplexStructure, blockOperator_mul_blockOperator, one_eq_blockOperator, neg_blockOperator]; apply blockOperator_congr <;> simp

theorem standardComplexStructure_comp_diagonal_comm (g : W →L[ℝ] W') : standardComplexStructure W' ∘L blockOperator g 0 0 g = blockOperator g 0 0 g ∘L standardComplexStructure W := by
  rw [standardComplexStructure, standardComplexStructure, blockOperator_comp_blockOperator, blockOperator_comp_blockOperator]; apply blockOperator_congr <;> ext1 v <;> simp

def blockRotation (c s : ℝ) (π J : W →L[ℝ] W) : OrthogonalSum W W →L[ℝ] OrthogonalSum W W :=
  blockOperator (1 - π + c • π) (-(s • J)) (-(s • J)) (1 - π + c • π)

theorem blockRotation_one_zero (π J : W →L[ℝ] W) : blockRotation 1 0 π J = 1 := by
  rw [blockRotation, one_eq_blockOperator]; apply blockOperator_congr <;> simp

theorem blockRotation_comp_diagonal_comm (c s : ℝ) (π₁ J₁ : W' →L[ℝ] W') (π₂ J₂ : W →L[ℝ] W) (g : W →L[ℝ] W')
    (hπ : π₁ ∘L g = g ∘L π₂) (hJ : J₁ ∘L g = g ∘L J₂) :
    blockRotation c s π₁ J₁ ∘L blockOperator g 0 0 g = blockOperator g 0 0 g ∘L blockRotation c s π₂ J₂ := by
  rw [blockRotation, blockRotation, blockOperator_comp_blockOperator, blockOperator_comp_blockOperator]
  have e1 : (1 - π₁ + c • π₁) ∘L g = g ∘L (1 - π₂ + c • π₂) := by
    ext1 v
    have := congrArg (fun f => f v) hπ
    simp only [ContinuousLinearMap.comp_apply] at this
    simp [this]
  have e2 : (-(s • J₁)) ∘L g = g ∘L (-(s • J₂)) := by
    ext1 v
    have := congrArg (fun f => f v) hJ
    simp only [ContinuousLinearMap.comp_apply] at this
    simp [this]
  apply blockOperator_congr <;> simp [e1, e2]

section
variable {π J L : W →L[ℝ] W} (hππ : π * π = π) (hJJ : J * J = -π) (hJπ : J * π = J) (hπJ : π * J = J)
include hππ hJJ hJπ hπJ

theorem blockRotation_mul_blockRotation_neg (c s : ℝ) (h : c * c + s * s = 1) : blockRotation c s π J * blockRotation c (-s) π J = 1 := by
  rw [blockRotation, blockRotation, blockOperator_mul_blockOperator, one_eq_blockOperator]
  apply blockOperator_congr <;>
    simp only [mul_add, add_mul, mul_sub, sub_mul, mul_neg, neg_mul, smul_mul_assoc, mul_smul_comm,
      mul_one, one_mul, ← mul_assoc, hππ, hJJ, hJπ, hπJ, smul_smul, neg_smul, smul_neg, neg_neg,
      mul_zero, zero_mul] <;>
    match_scalars <;>
    first | ring1 | linear_combination h | linear_combination -h | linear_combination 2 * h |
      linear_combination -2 * h

theorem blockRotation_conj_standardComplexStructure (c : ℝ) (hc : c * c = 1 / 2) :
    blockRotation c (-c) π J * standardComplexStructure W * blockRotation c c π J = blockOperator J (-(1 - π)) (1 - π) (-J) := by
  rw [blockRotation, blockRotation, standardComplexStructure, blockOperator_mul_blockOperator, blockOperator_mul_blockOperator]
  apply blockOperator_congr <;>
    simp only [mul_add, add_mul, mul_sub, sub_mul, mul_neg, neg_mul, smul_mul_assoc, mul_smul_comm,
      mul_one, one_mul, ← mul_assoc, hππ, hJJ, hJπ, hπJ, smul_smul, neg_smul, smul_neg, neg_neg,
      mul_zero, zero_mul, add_zero, zero_add, neg_zero, sub_zero, zero_sub] <;>
    match_scalars <;>
    first | ring1 | linear_combination hc | linear_combination -hc | linear_combination 2 * hc |
      linear_combination -2 * hc | linear_combination 4 * hc | linear_combination -4 * hc

end
end
end BlockRotationComplexStructure
end MonopoleEquations
