import MonopoleEquations.ConnectionsAndCurvature.TransitionCovarianceAndDeformation
import MonopoleEquations.ConnectionsAndCurvature.CovariantDerivativeCongr
import MonopoleEquations.GaugeRepresentations.QuaternionCoordinates
import MonopoleEquations.GaugeRepresentations.QuaternionicUnitaryRepresentation
import MonopoleEquations.GaugeRepresentations.GaugeAlgebraAdjointAction
open scoped Quaternion RealInnerProductSpace ContDiff
noncomputable section
namespace MonopoleEquations.SymbolEquivarianceCoefficients
open MonopoleEquations

theorem leftRightMulCLM_single (p q : ℍ) (i j : Fin 4) :
    leftRightMulCLM p q (EuclideanSpace.single i 1) j = leftRightMulMatrix p q j i := by
  simp [leftRightMulCLM, piLpCLM_apply, piLpProj_apply]

theorem sum_leftRightMulMatrix_smul_quaternionBasis (p q : ℍ) (j : Fin 4) :
    ∑ i, leftRightMulMatrix (star p) (star q) j i • quaternionBasis i = p * quaternionBasis j * star q := by
  conv_rhs => rw [eq_sum_quaternionCoords_smul_quaternionBasis (p * quaternionBasis j * star q)]
  simp only [leftRightMulMatrix_star]; rfl

theorem sum_leftRightMulMatrix_smul_star_quaternionBasis (p q : ℍ) (j : Fin 4) :
    ∑ i, leftRightMulMatrix (star p) (star q) j i • star (quaternionBasis i) = star (p * quaternionBasis j * star q) := by
  rw [← sum_leftRightMulMatrix_smul_quaternionBasis, star_sum]; simp

theorem sum_leftRightMulMatrix_mul_leftRightMulMatrix {p q : ℍ} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (k l : Fin 4) :
    ∑ i, leftRightMulMatrix (star p) (star q) k i * leftRightMulMatrix (star p) (star q) l i = if k = l then 1 else 0 := by
  have h1 : star p * p = 1 := (QuaternionStarNorm.quaternion_star_mul_self_eq_one_iff_norm p).2 hp
  have h2 : star q * q = 1 := (QuaternionStarNorm.quaternion_star_mul_self_eq_one_iff_norm q).2 hq
  have := leftRightMulMatrix_mul (star p) (star q) p q k l
  rw [h1, h2, leftRightMulMatrix_one] at this
  rw [this]; simp only [leftRightMulMatrix_star]

theorem imCoords_mul_mul_star (p x : ℍ) (a : Fin 3) : imCoords (p * x * star p) a = ∑ b, conjImMatrix p a b * imCoords x b := by
  fin_cases a <;> simp [conjImMatrix, imCoords, imaginaryUnits, Fin.sum_univ_three, Quaternion.re_mul, Quaternion.imI_mul,
    Quaternion.imJ_mul, Quaternion.imK_mul] <;> ring

theorem sum_leftRightMulMatrix_mul_quaternionCoords (p q x : ℍ) (j : Fin 4) :
    ∑ m, leftRightMulMatrix (star p) (star q) m j * quaternionCoords x m = quaternionCoords (p * x * star q) j := by
  simp only [leftRightMulMatrix_star]
  fin_cases j <;> simp [leftRightMulMatrix, quaternionCoords, quaternionBasis, Fin.sum_univ_four, Quaternion.re_mul, Quaternion.imI_mul,
    Quaternion.imJ_mul, Quaternion.imK_mul] <;> ring

theorem sum_sum_sum_sum_comm {M α β γ δ : Type*} [AddCommMonoid M] [Fintype α] [Fintype β] [Fintype γ]
    [Fintype δ] (f : α → β → γ → δ → M) :
    ∑ i, ∑ j, ∑ k, ∑ l, f i j k l = ∑ k, ∑ l, ∑ i, ∑ j, f i j k l := by
  calc _ = ∑ i, ∑ k, ∑ j, ∑ l, f i j k l := Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ i, ∑ k, ∑ l, ∑ j, f i j k l :=
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => Finset.sum_comm
    _ = ∑ k, ∑ i, ∑ l, ∑ j, f i j k l := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun k _ => Finset.sum_comm

section
variable {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W']

theorem orthogonalSum_ext {x y : OrthogonalSum W W'} (h1 : x.fst = y.fst) (h2 : x.snd = y.snd) : x = y :=
  WithLp.ofLp_injective 2 (Prod.ext h1 h2)

theorem orthogonalSum_fst_sum {ι : Type} (s : Finset ι) (x : ι → OrthogonalSum W W') :
    (∑ i ∈ s, x i).fst = ∑ i ∈ s, (x i).fst := map_sum (orthogonalSumFst W W') x s
theorem orthogonalSum_snd_sum {ι : Type} (s : Finset ι) (x : ι → OrthogonalSum W W') :
    (∑ i ∈ s, x i).snd = ∑ i ∈ s, (x i).snd := map_sum (orthogonalSumSnd W W') x s

theorem cotangentTensorMap_cotangentTensorMap_apply (O : RealFourSpace →L[ℝ] RealFourSpace) (κ : W →L[ℝ] W') (w : CotangentTensor (CotangentTensor W)) (i j : Fin 4) :
    pullbackTensorMap O (pullbackTensorMap O κ) w i j = ∑ k, ∑ l,
      (O (EuclideanSpace.single i 1) k * O (EuclideanSpace.single j 1) l) • κ (w k l) := by
  simp [cotangentTensorMap_apply, Finset.smul_sum, smul_smul]

theorem sum_smul_cotangentTensorMap_cotangentTensorMap (O : RealFourSpace →L[ℝ] RealFourSpace) (κ : W →L[ℝ] W') (w : CotangentTensor (CotangentTensor W)) (c : Fin 4 → Fin 4 → ℝ) :
    ∑ i, ∑ j, c i j • pullbackTensorMap O (pullbackTensorMap O κ) w i j = ∑ k, ∑ l, (∑ i, ∑ j,
      c i j * (O (EuclideanSpace.single i 1) k * O (EuclideanSpace.single j 1) l)) • κ (w k l) := by
  simp only [cotangentTensorMap_cotangentTensorMap_apply, Finset.smul_sum, smul_smul, Finset.sum_smul]
  exact sum_sum_sum_sum_comm _

theorem selfDualTensorMap_apply (p : ℍ) (κ : W →L[ℝ] W') (v : SelfDualTensor W) (a : Fin 3) :
    selfDualTensorMap p κ v a = ∑ b, conjImMatrix p a b • κ (v b) := by
  simp [selfDualTensorMap]

theorem trace_cotangentTensorMap_leftRightMulCLM {p q : ℍ} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (κ : W →L[ℝ] W') (w : CotangentTensor (CotangentTensor W)) :
    ∑ i, pullbackTensorMap (leftRightMulCLM (star p) (star q)) (pullbackTensorMap (leftRightMulCLM (star p) (star q)) κ) w i i =
      ∑ k, κ (w k k) := by
  simp only [cotangentTensorMap_cotangentTensorMap_apply, leftRightMulCLM_single]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, sum_leftRightMulMatrix_mul_leftRightMulMatrix hp hq, ite_smul, one_smul, zero_smul]
  simp

theorem sum_imCoords_mul_star_mul_leftRightMulMatrix {p q : ℍ} (hq : ‖q‖ = 1) (a : Fin 3) (k l : Fin 4) :
    ∑ i, ∑ j, imCoords (quaternionBasis i * star (quaternionBasis j)) a *
      (leftRightMulMatrix (star p) (star q) k i * leftRightMulMatrix (star p) (star q) l j) =
      ∑ b, conjImMatrix p a b * imCoords (quaternionBasis k * star (quaternionBasis l)) b := by
  have h2 : star q * q = 1 := (QuaternionStarNorm.quaternion_star_mul_self_eq_one_iff_norm q).2 hq
  have hx : (∑ i, leftRightMulMatrix (star p) (star q) k i • quaternionBasis i) * (∑ j, leftRightMulMatrix (star p) (star q) l j • star (quaternionBasis j)) =
      ∑ i, ∑ j, (leftRightMulMatrix (star p) (star q) k i * leftRightMulMatrix (star p) (star q) l j) • (quaternionBasis i * star (quaternionBasis j)) := by
    rw [Finset.sum_mul]; simp only [Finset.mul_sum, smul_mul_smul_comm]
  rw [sum_leftRightMulMatrix_smul_quaternionBasis, sum_leftRightMulMatrix_smul_star_quaternionBasis] at hx
  rw [← imCoords_mul_mul_star]
  have e : p * quaternionBasis k * star q * star (p * quaternionBasis l * star q) = p * (quaternionBasis k * star (quaternionBasis l)) * star p := by
    have h2' : ∀ X, star q * (q * X) = X := fun X => by rw [← mul_assoc, h2, one_mul]
    simp only [star_mul, star_star, mul_assoc, h2']
  rw [← e, hx]
  simp only [QuaternionicConnectionTensor.imCoords_eq_inner, inner_sum, real_inner_smul_right]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _

theorem sum_imCoords_star_mul_mul_leftRightMulMatrix {p q : ℍ} (hp : ‖p‖ = 1) (a : Fin 3) (k l : Fin 4) :
    ∑ i, ∑ j, imCoords (star (quaternionBasis i) * quaternionBasis j) a *
      (leftRightMulMatrix (star p) (star q) k i * leftRightMulMatrix (star p) (star q) l j) =
      ∑ b, conjImMatrix q a b * imCoords (star (quaternionBasis k) * quaternionBasis l) b := by
  have h1 : star p * p = 1 := (QuaternionStarNorm.quaternion_star_mul_self_eq_one_iff_norm p).2 hp
  have hx : (∑ i, leftRightMulMatrix (star p) (star q) k i • star (quaternionBasis i)) * (∑ j, leftRightMulMatrix (star p) (star q) l j • quaternionBasis j) =
      ∑ i, ∑ j, (leftRightMulMatrix (star p) (star q) k i * leftRightMulMatrix (star p) (star q) l j) • (star (quaternionBasis i) * quaternionBasis j) := by
    rw [Finset.sum_mul]; simp only [Finset.mul_sum, smul_mul_smul_comm]
  rw [sum_leftRightMulMatrix_smul_quaternionBasis, sum_leftRightMulMatrix_smul_star_quaternionBasis] at hx
  rw [← imCoords_mul_mul_star]
  have e : star (p * quaternionBasis k * star q) * (p * quaternionBasis l * star q) = q * (star (quaternionBasis k) * quaternionBasis l) * star q := by
    have h1' : ∀ X, star p * (p * X) = X := fun X => by rw [← mul_assoc, h1, one_mul]
    simp only [star_mul, star_star, mul_assoc, h1']
  rw [← e, hx]
  simp only [QuaternionicConnectionTensor.imCoords_eq_inner, inner_sum, real_inner_smul_right]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _

theorem principalSymbol_codiffSelfDualSymbol_comp {p q : ℍ} (κ : W →L[ℝ] W') (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) :
    principalSymbol (codiffSelfDualSymbol W') ∘L pullbackTensorMap (leftRightMulCLM (star p) (star q)) (pullbackTensorMap (leftRightMulCLM (star p) (star q)) κ) =
      orthogonalSumProd (κ ∘L orthogonalSumFst _ _) (selfDualTensorMap p κ ∘L orthogonalSumSnd _ _) ∘L principalSymbol (codiffSelfDualSymbol W) := by
  ext1 w
  refine orthogonalSum_ext ?_ ?_
  · simp only [ContinuousLinearMap.comp_apply, principalSymbol_apply, orthogonalSum_fst_sum, codiffSelfDualSymbol, orthogonalSumProd_fst, orthogonalSumFst_apply,
      neg_apply, piLpProj_apply, Finset.sum_neg_distrib, map_neg, map_sum]
    rw [trace_cotangentTensorMap_leftRightMulCLM hp hq]
  · ext a
    simp only [codiffSelfDualSymbol, ContinuousLinearMap.comp_apply, principalSymbol_apply, orthogonalSum_snd_sum, orthogonalSumProd_snd, orthogonalSumSnd_apply,
      piLpCLM_apply, WithLp.ofLp_sum, Finset.sum_apply, neg_apply, sum_apply,
      smul_apply, piLpProj_apply, selfDualTensorMap_apply, map_neg, map_sum, map_smul,
      Finset.sum_neg_distrib, smul_neg]
    congr 1
    rw [sum_smul_cotangentTensorMap_cotangentTensorMap]
    simp only [leftRightMulCLM_single, Finset.smul_sum, smul_smul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← Finset.sum_smul, sum_imCoords_mul_star_mul_leftRightMulMatrix hq]

theorem principalSymbol_codiffAntiSelfDualSymbol_comp {p q : ℍ} (κ : W →L[ℝ] W') (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) :
    principalSymbol (codiffAntiSelfDualSymbol W') ∘L pullbackTensorMap (leftRightMulCLM (star p) (star q)) (pullbackTensorMap (leftRightMulCLM (star p) (star q)) κ) =
      orthogonalSumProd (κ ∘L orthogonalSumFst _ _) (selfDualTensorMap q κ ∘L orthogonalSumSnd _ _) ∘L principalSymbol (codiffAntiSelfDualSymbol W) := by
  ext1 w
  refine orthogonalSum_ext ?_ ?_
  · simp only [ContinuousLinearMap.comp_apply, principalSymbol_apply, orthogonalSum_fst_sum, codiffAntiSelfDualSymbol, orthogonalSumProd_fst, orthogonalSumFst_apply,
      neg_apply, piLpProj_apply, Finset.sum_neg_distrib, map_neg, map_sum]
    rw [trace_cotangentTensorMap_leftRightMulCLM hp hq]
  · ext a
    simp only [codiffAntiSelfDualSymbol, ContinuousLinearMap.comp_apply, principalSymbol_apply, orthogonalSum_snd_sum, orthogonalSumProd_snd, orthogonalSumSnd_apply,
      piLpCLM_apply, WithLp.ofLp_sum, Finset.sum_apply, neg_apply, sum_apply,
      smul_apply, piLpProj_apply, selfDualTensorMap_apply, map_neg, map_sum, map_smul,
      Finset.sum_neg_distrib, smul_neg]
    rw [sum_smul_cotangentTensorMap_cotangentTensorMap]
    simp only [leftRightMulCLM_single, Finset.smul_sum, smul_smul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← Finset.sum_smul, sum_imCoords_star_mul_mul_leftRightMulMatrix hp]

theorem quaternionCoords_eq_inner (x : ℍ) (j : Fin 4) : quaternionCoords x j = ⟪quaternionBasis j, x⟫ := by
  fin_cases j <;> simp [quaternionCoords, quaternionBasis, quaternion_inner_eq_coords]

theorem sum_quaternionCoords_imaginaryUnits_mul_conjImMatrix {p q : ℍ} (hp : ‖p‖ = 1) (j k : Fin 4) (b : Fin 3) :
    ∑ i, ∑ a, quaternionCoords (imaginaryUnits a * quaternionBasis i) j * (leftRightMulMatrix (star p) (star q) k i * conjImMatrix p a b) =
      ∑ m, leftRightMulMatrix (star p) (star q) m j * quaternionCoords (imaginaryUnits b * quaternionBasis k) m := by
  have h1 : star p * p = 1 := (QuaternionStarNorm.quaternion_star_mul_self_eq_one_iff_norm p).2 hp
  rw [sum_leftRightMulMatrix_mul_quaternionCoords]
  have hx : (∑ a, conjImMatrix p a b • imaginaryUnits a) * (∑ i, leftRightMulMatrix (star p) (star q) k i • quaternionBasis i) =
      ∑ i, ∑ a, (leftRightMulMatrix (star p) (star q) k i * conjImMatrix p a b) • (imaginaryUnits a * quaternionBasis i) := by
    rw [Finset.sum_mul, Finset.sum_comm]; simp only [Finset.mul_sum, smul_mul_smul_comm, mul_comm]
  rw [← mul_imaginaryUnits_mul_star, sum_leftRightMulMatrix_smul_quaternionBasis] at hx
  have e : p * imaginaryUnits b * star p * (p * quaternionBasis k * star q) = p * (imaginaryUnits b * quaternionBasis k) * star q := by
    have h1' : ∀ X, star p * (p * X) = X := fun X => by rw [← mul_assoc, h1, one_mul]
    simp only [mul_assoc, h1']
  rw [← e, hx]
  simp only [quaternionCoords_eq_inner, inner_sum, real_inner_smul_right]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => mul_comm _ _

theorem principalSymbol_codiffSelfDualSymbolAdjoint_apply (w : CotangentTensor (OrthogonalSum W (SelfDualTensor W))) (j : Fin 4) :
    principalSymbol (codiffSelfDualSymbolAdjoint W) w j = -(w j).fst + ∑ i, ∑ a, quaternionCoords (imaginaryUnits a * quaternionBasis i) j • (w i).snd a := by
  simp only [principalSymbol_apply, codiffSelfDualSymbolAdjoint, WithLp.ofLp_sum, Finset.sum_apply, piLpCLM_apply, add_apply, neg_apply,
    sum_apply, smul_apply, ContinuousLinearMap.comp_apply, piLpProj_apply, orthogonalSumSnd_apply, Finset.sum_add_distrib,
    Finset.sum_neg_distrib]
  congr 1
  rw [Finset.sum_eq_single j (fun b _ hb => by simp [hb]) (by simp)]
  simp

theorem cotangentTensorMap_orthogonalSumProd_apply_fst {A : Type} [NormedAddCommGroup A] [InnerProductSpace ℝ A] (O : RealFourSpace →L[ℝ] RealFourSpace)
    (f : A →L[ℝ] W) (g : A →L[ℝ] W') (w : CotangentTensor A) (i : Fin 4) :
    (pullbackTensorMap O (orthogonalSumProd f g) w i).fst = ∑ k, O (EuclideanSpace.single i 1) k • f (w k) := by
  rw [cotangentTensorMap_apply, orthogonalSum_fst_sum]; rfl
theorem cotangentTensorMap_orthogonalSumProd_apply_snd {A : Type} [NormedAddCommGroup A] [InnerProductSpace ℝ A] (O : RealFourSpace →L[ℝ] RealFourSpace)
    (f : A →L[ℝ] W) (g : A →L[ℝ] W') (w : CotangentTensor A) (i : Fin 4) :
    (pullbackTensorMap O (orthogonalSumProd f g) w i).snd = ∑ k, O (EuclideanSpace.single i 1) k • g (w k) := by
  rw [cotangentTensorMap_apply, orthogonalSum_snd_sum]; rfl

theorem principalSymbol_codiffSelfDualSymbolAdjoint_equivariant {p q : ℍ} (κ : W →L[ℝ] W') (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) :
    principalSymbol (codiffSelfDualSymbolAdjoint W') ∘L pullbackTensorMap (leftRightMulCLM (star p) (star q)) (orthogonalSumProd (κ ∘L orthogonalSumFst _ _) (selfDualTensorMap p κ ∘L orthogonalSumSnd _ _)) =
      pullbackTensorMap (leftRightMulCLM (star p) (star q)) κ ∘L principalSymbol (codiffSelfDualSymbolAdjoint W) := by
  ext1 w
  ext j
  simp only [ContinuousLinearMap.comp_apply, principalSymbol_codiffSelfDualSymbolAdjoint_apply, cotangentTensorMap_orthogonalSumProd_apply_fst, cotangentTensorMap_orthogonalSumProd_apply_snd]
  simp only [ContinuousLinearMap.comp_apply, cotangentTensorMap_apply, leftRightMulCLM_single, principalSymbol_codiffSelfDualSymbolAdjoint_apply, orthogonalSumFst_apply, orthogonalSumSnd_apply, WithLp.ofLp_sum, Finset.sum_apply,
    PiLp.smul_apply, selfDualTensorMap_apply, map_add, map_neg, map_sum, map_smul, smul_add, smul_neg,
    Finset.smul_sum, smul_smul, Finset.sum_add_distrib, Finset.sum_neg_distrib]
  congr 1
  rw [sum_sum_sum_sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [← Finset.sum_smul]
  rw [sum_quaternionCoords_imaginaryUnits_mul_conjImMatrix hp]
end

end MonopoleEquations.SymbolEquivarianceCoefficients
