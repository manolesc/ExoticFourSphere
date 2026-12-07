import MonopoleEquations.GaugeRepresentations.QuaternionCoordinates
import MonopoleEquations.GaugeRepresentations.ExplicitMomentMaps
open scoped Quaternion RealInnerProductSpace ContDiff
noncomputable section
namespace MonopoleEquations
variable {r s : ℕ}

section
variable {ι : Type} [Fintype ι]
theorem QuaternionInnerProductSpace.leftMul_apply (a : ℍ) (v : QuaternionInnerProductSpace ι) (i : ι) : QuaternionInnerProductSpace.leftMul a v i = a * v i := rfl
theorem QuaternionInnerProductSpace.rightMatrixAction_apply (M : ι → ι → ℍ) (v : QuaternionInnerProductSpace ι) (i : ι) : QuaternionInnerProductSpace.rightMatrixAction M v i = ∑ j, v j * M i j := rfl
theorem QuaternionInnerProductSpace.inner_eq_sum (v w : QuaternionInnerProductSpace ι) : ⟪v, w⟫ = ∑ i, ⟪v i, w i⟫ := by
  simp [PiLp.inner_apply]
theorem QuaternionInnerProductSpace.norm_sq_eq_normSqSum (v : QuaternionInnerProductSpace ι) : ‖v‖ ^ 2 = normSqSum (fun i => v i) := by
  rw [PiLp.norm_sq_eq_of_L2]; rfl
end

namespace MatrixRepresentationCriterion
variable {ι : Type} [Fintype ι]
theorem inner_mul_left (a x y : ℍ) : ⟪a * x, y⟫ = ⟪x, star a * y⟫ := by
  simp only [Quaternion.inner_def]
  simp
  ring
theorem inner_mul_right (x m y : ℍ) : ⟪x * m, y⟫ = ⟪x, y * star m⟫ := by
  simp only [Quaternion.inner_def, star_mul, star_star, mul_assoc]

structure IsMatrixRepresentation (M : GaugeAmbientAlgebra r s → ι → ι → ℍ) [DecidableEq ι] : Prop where
  contDiff_apply : ∀ i j, ContDiff ℝ ∞ fun g => M g i j
  apply_one : ∀ i j, M 1 i j = if i = j then 1 else 0
  apply_mul : ∀ g h i j, M (g * h) i j = ∑ k, M h k j * M g i k
  apply_star : ∀ g i j, M (star g) i j = star (M g j i)
end MatrixRepresentationCriterion

namespace MatrixRepresentationCriterion
variable {ι : Type} [Fintype ι]
def rightMatrixActionLinear : (ι → ι → ℍ) →ₗ[ℝ] QuaternionInnerProductSpace ι →L[ℝ] QuaternionInnerProductSpace ι where
  toFun := QuaternionInnerProductSpace.rightMatrixAction
  map_add' M N := by
    ext1 v; ext1 i
    simp [QuaternionInnerProductSpace.rightMatrixAction_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c M := by
    ext1 v; ext1 i
    simp [QuaternionInnerProductSpace.rightMatrixAction_apply, Finset.smul_sum]

theorem contDiff_rightMatrixAction {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : E → ι → ι → ℍ}
    (hs : ∀ i j, ContDiff ℝ ∞ fun g => M g i j) : ContDiff ℝ ∞ fun g => QuaternionInnerProductSpace.rightMatrixAction (M g) := by
  have hM : ContDiff ℝ ∞ M := contDiff_pi' fun i => contDiff_pi' fun j => hs i j
  exact (LinearMap.toContinuousLinearMap (rightMatrixActionLinear (ι := ι))).contDiff.comp hM
end MatrixRepresentationCriterion

open MatrixRepresentationCriterion in
theorem QuaternionicRepresentation.ofMatrix_isQuaternionicUnitary {ι : Type} [Fintype ι] [DecidableEq ι] (M : GaugeAmbientAlgebra r s → ι → ι → ℍ)
    (hs : ∀ i j, ContDiff ℝ ∞ fun g => M g i j) (h1 : ∀ i j, M 1 i j = if i = j then 1 else 0)
    (hm : ∀ g h i j, M (g * h) i j = ∑ k, M h k j * M g i k)
    (hst : ∀ g i j, M (star g) i j = star (M g j i)) : (QuaternionicRepresentation.ofMatrix M).IsQuaternionicUnitary where
  quaternionMul_one := by
    ext1 v; ext1 i; simp [QuaternionicRepresentation.ofMatrix, QuaternionInnerProductSpace.leftMul_apply]
  quaternionMul_mul a b := by
    ext1 v; ext1 i; simp [QuaternionicRepresentation.ofMatrix, QuaternionInnerProductSpace.leftMul_apply, mul_assoc]
  inner_quaternionMul_left a v w := by
    simp only [QuaternionicRepresentation.ofMatrix, QuaternionInnerProductSpace.inner_eq_sum, QuaternionInnerProductSpace.leftMul_apply, inner_mul_left]
  contDiff_groupAction := contDiff_rightMatrixAction hs
  groupAction_one := by
    ext1 v; ext1 i
    simp [QuaternionicRepresentation.ofMatrix, QuaternionInnerProductSpace.rightMatrixAction_apply, h1]
  groupAction_mul g h := by
    ext1 v; ext1 i
    simp only [QuaternionicRepresentation.ofMatrix, ContinuousLinearMap.mul_apply, QuaternionInnerProductSpace.rightMatrixAction_apply, hm, Finset.mul_sum,
      Finset.sum_mul, mul_assoc]
    exact Finset.sum_comm
  inner_groupAction_left g v w := by
    simp only [QuaternionicRepresentation.ofMatrix, QuaternionInnerProductSpace.inner_eq_sum, QuaternionInnerProductSpace.rightMatrixAction_apply, sum_inner, inner_sum, inner_mul_right, hst]
    exact Finset.sum_comm
  groupAction_commute_quaternionMul g a := by
    ext1 v; ext1 i
    simp [QuaternionicRepresentation.ofMatrix, QuaternionInnerProductSpace.rightMatrixAction_apply, QuaternionInnerProductSpace.leftMul_apply, Finset.mul_sum, mul_assoc]

namespace MatrixRepresentationCriterion
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def starLinearMap : ℍ →ₗ[ℝ] ℍ where
  toFun := star
  map_add' := star_add
  map_smul' c p := by simp
def quaternionCoordLinear (m : Fin 4) : ℍ →ₗ[ℝ] ℝ where
  toFun p := quaternionCoords p m
  map_add' p q := by fin_cases m <;> simp [quaternionCoords]
  map_smul' c p := by fin_cases m <;> simp [quaternionCoords]
def imCoordLinear (k : Fin 3) : ℍ →ₗ[ℝ] ℝ where
  toFun p := imCoords p k
  map_add' p q := by fin_cases k <;> simp [imCoords]
  map_smul' c p := by fin_cases k <;> simp [imCoords]
def complexMulMatrixEntryLinear (a b : Fin 2) : ℂ →ₗ[ℝ] ℝ where
  toFun z := complexMulMatrix z a b
  map_add' z w := by fin_cases a <;> fin_cases b <;> simp [complexMulMatrix] <;> ring
  map_smul' c z := by fin_cases a <;> fin_cases b <;> simp [complexMulMatrix]
def complexToQuaternion : ℂ →ₗ[ℝ] ℍ where
  toFun z := quaternionMk z.re z.im 0 0
  map_add' z w := by ext <;> simp
  map_smul' c z := by ext <;> simp

theorem contDiff_star {f : E → ℍ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ fun x => star (f x) :=
  (LinearMap.toContinuousLinearMap starLinearMap).contDiff.comp hf
theorem contDiff_conjImMatrix {f : E → ℍ} (hf : ContDiff ℝ ∞ f) (k l : Fin 3) : ContDiff ℝ ∞ fun x => conjImMatrix (f x) k l :=
  (LinearMap.toContinuousLinearMap (imCoordLinear k)).contDiff.comp ((hf.mul contDiff_const).mul (contDiff_star hf))
theorem contDiff_leftRightMulMatrix {f g : E → ℍ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (m n : Fin 4) :
    ContDiff ℝ ∞ fun x => leftRightMulMatrix (f x) (g x) m n :=
  (LinearMap.toContinuousLinearMap (quaternionCoordLinear m)).contDiff.comp ((hf.mul contDiff_const).mul (contDiff_star hg))
theorem contDiff_complexMulMatrix {f : E → ℂ} (hf : ContDiff ℝ ∞ f) (a b : Fin 2) : ContDiff ℝ ∞ fun x => complexMulMatrix (f x) a b :=
  (LinearMap.toContinuousLinearMap (complexMulMatrixEntryLinear a b)).contDiff.comp hf
theorem contDiff_fst_apply (a : Fin r) : ContDiff ℝ ∞ fun g : GaugeAmbientAlgebra r s => g.1 a :=
  (contDiff_apply ℝ ℍ a).comp contDiff_fst
theorem contDiff_snd_apply (b : Fin s) : ContDiff ℝ ∞ fun g : GaugeAmbientAlgebra r s => g.2 b :=
  (contDiff_apply ℝ ℂ b).comp contDiff_snd
end MatrixRepresentationCriterion

namespace MatrixRepresentationCriterion
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

theorem IsMatrixRepresentation.blockDiagonal {M : GaugeAmbientAlgebra r s → ι → ι → ℍ} {N : GaugeAmbientAlgebra r s → κ → κ → ℍ} (hM : IsMatrixRepresentation M) (hN : IsMatrixRepresentation N) :
    IsMatrixRepresentation fun g => MonopoleEquations.blockDiagonal (M g) (N g) where
  contDiff_apply := by
    rintro (i | i) (j | j)
    · exact hM.contDiff_apply i j
    · exact contDiff_const
    · exact contDiff_const
    · exact hN.contDiff_apply i j
  apply_one := by
    rintro (i | i) (j | j) <;> simp [MonopoleEquations.blockDiagonal, hM.apply_one, hN.apply_one]
  apply_mul g h := by
    rintro (i | i) (j | j) <;> simp [MonopoleEquations.blockDiagonal, hM.apply_mul, hN.apply_mul, Fintype.sum_sum_type]
  apply_star g := by
    rintro (i | i) (j | j) <;> simp [MonopoleEquations.blockDiagonal, hM.apply_star, hN.apply_star]

theorem IsMatrixRepresentation.ofMatrix_isQuaternionicUnitary {M : GaugeAmbientAlgebra r s → ι → ι → ℍ} (hM : IsMatrixRepresentation M) : (QuaternionicRepresentation.ofMatrix M).IsQuaternionicUnitary :=
  QuaternionicRepresentation.ofMatrix_isQuaternionicUnitary M hM.contDiff_apply hM.apply_one hM.apply_mul hM.apply_star

theorem IsMatrixRepresentation.real_smul_star (c : GaugeAmbientAlgebra r s → ι → ι → ℝ) (u : GaugeAmbientAlgebra r s → ℍ)
    (hc : ∀ i j, ContDiff ℝ ∞ fun g => c g i j) (hu : ContDiff ℝ ∞ u)
    (hc1 : ∀ i j, c 1 i j = if i = j then 1 else 0) (hu1 : u 1 = 1)
    (hcm : ∀ g h i j, c (g * h) i j = ∑ k, c g i k * c h k j) (hum : ∀ g h, u (g * h) = u g * u h)
    (hcs : ∀ g i j, c (star g) i j = c g j i) (hus : ∀ g, u (star g) = star (u g)) :
    IsMatrixRepresentation fun g i j => c g i j • star (u g) where
  contDiff_apply i j := (hc i j).smul (contDiff_star hu)
  apply_one i j := by
    rw [hc1, hu1]; split_ifs <;> simp
  apply_mul g h i j := by
    simp only [hcm, hum, star_mul, smul_mul_smul_comm, ← Finset.sum_smul]
    congr 1
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  apply_star g i j := by
    simp [hcs, hus]
end MatrixRepresentationCriterion
end MonopoleEquations
