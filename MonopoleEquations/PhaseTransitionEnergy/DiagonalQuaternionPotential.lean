import MonopoleEquations.PhaseTransitionEnergy.UniformGeometryBounds
import MonopoleEquations.ConnectionsAndCurvature.CovariantDerivativeCongr
import MonopoleEquations.GaugeRepresentations.GaugeAlgebraAdjointAction
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open Set
noncomputable section
namespace MonopoleEquations
namespace DiagonalQuaternionPotential

def diagonalQuaternionInclusion : ℍ →L[ℝ] InfinitesimalGaugeAlgebra 2 2 :=
  InfinitesimalGaugeAlgebra.ofGaugeAlgebra ∘L ((ContinuousLinearMap.pi fun _ : Fin 2 => ContinuousLinearMap.id ℝ ℍ).prod 0)

theorem diagonalQuaternionInclusion_apply (u : ℍ) : diagonalQuaternionInclusion u = InfinitesimalGaugeAlgebra.ofGaugeAlgebra ((![u, u] : Fin 2 → ℍ), (0 : Fin 2 → ℂ)) := by
  simp only [diagonalQuaternionInclusion, ContinuousLinearMap.coe_comp, Function.comp_apply]
  congr 1
  refine Prod.ext (funext fun c => ?_) rfl
  fin_cases c <;> rfl

theorem diagonalQuaternionInclusion_inl (u : ℍ) (c : Fin 2) (m : Fin 3) : diagonalQuaternionInclusion u (.inl (c, m)) = imCoords u m := by
  rw [diagonalQuaternionInclusion_apply, InfinitesimalGaugeAlgebra.ofGaugeAlgebra_inl]; fin_cases c <;> rfl

theorem diagonalQuaternionInclusion_inr (u : ℍ) (b : Fin 2) : diagonalQuaternionInclusion u (.inr b) = 0 := by
  rw [diagonalQuaternionInclusion_apply, InfinitesimalGaugeAlgebra.ofGaugeAlgebra_inr]; rfl

theorem diagonalQuaternionInclusion_eq_of_imCoords_eq {u v : ℍ} (h : imCoords u = imCoords v) : diagonalQuaternionInclusion u = diagonalQuaternionInclusion v := by
  ext (⟨c, m⟩ | b)
  · rw [diagonalQuaternionInclusion_inl, diagonalQuaternionInclusion_inl, h]
  · rw [diagonalQuaternionInclusion_inr, diagonalQuaternionInclusion_inr]

theorem imCoords_star (u : ℍ) : imCoords (star u) = -imCoords u := by
  funext m; fin_cases m <;> simp [imCoords]

theorem ofGaugeAlgebra_star (g : GaugeAmbientAlgebra 2 2) : InfinitesimalGaugeAlgebra.ofGaugeAlgebra (star g) = -InfinitesimalGaugeAlgebra.ofGaugeAlgebra g := by
  ext (⟨c, m⟩ | b)
  · simp only [InfinitesimalGaugeAlgebra.ofGaugeAlgebra_inl, Prod.fst_star, Pi.star_apply, imCoords_star, PiLp.neg_apply]; rfl
  · simp [InfinitesimalGaugeAlgebra.ofGaugeAlgebra_inr]

theorem adjointAction_ofGaugeAlgebra (g X : GaugeAmbientAlgebra 2 2) : InfinitesimalGaugeAlgebra.adjointAction g (InfinitesimalGaugeAlgebra.ofGaugeAlgebra X) = InfinitesimalGaugeAlgebra.ofGaugeAlgebra (g * X * star g) := by
  rw [GaugeAlgebraBracketFormulas.adjointAction_def, InfinitesimalGaugeAlgebra.toGaugeAlgebra_ofGaugeAlgebra_eq_half_smul_sub_star]
  have : g * ((1 / 2 : ℝ) • (X - star X)) * star g =
      (1 / 2 : ℝ) • (g * X * star g - star (g * X * star g)) := by
    simp only [star_mul, star_star, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, mul_assoc]
  rw [this, map_smul, map_sub, ofGaugeAlgebra_star, sub_neg_eq_add, ← two_smul ℝ, smul_smul]; norm_num

theorem adjointAction_diagonalQuaternionInclusion (p u : ℍ) :
    InfinitesimalGaugeAlgebra.adjointAction (((![p, p] : Fin 2 → ℍ), (1 : Fin 2 → ℂ)) : GaugeAmbientAlgebra 2 2) (diagonalQuaternionInclusion u) = diagonalQuaternionInclusion (p * u * star p) := by
  rw [diagonalQuaternionInclusion_apply, adjointAction_ofGaugeAlgebra, diagonalQuaternionInclusion_apply]
  congr 1
  refine Prod.ext (funext fun c => ?_) (funext fun c => ?_)
  · fin_cases c <;> rfl
  · simp

theorem ofGaugeAlgebra_diagonal_mul_star (p D : ℍ) : InfinitesimalGaugeAlgebra.ofGaugeAlgebra ((((![D, D] : Fin 2 → ℍ), (0 : Fin 2 → ℂ)) : GaugeAmbientAlgebra 2 2) *
    star (((![p, p] : Fin 2 → ℍ), (1 : Fin 2 → ℂ)) : GaugeAmbientAlgebra 2 2)) = diagonalQuaternionInclusion (D * star p) := by
  rw [diagonalQuaternionInclusion_apply]
  congr 1
  refine Prod.ext (funext fun c => ?_) (funext fun c => ?_)
  · fin_cases c <;> rfl
  · simp

theorem selfDualConnectionPotential_apply (e : Frame) (x : RealFourSpace) (i : Fin 4) : e.selfDualConnectionPotential x i = diagonalQuaternionInclusion (e.selfDualConnectionForm x i) := by
  rw [diagonalQuaternionInclusion_apply]; rfl

theorem reducedPotentialDifference_apply (e : Frame) (θ : RealFourSpace → RealFourSpace) (x : RealFourSpace) (i : Fin 4) :
    e.reducedPotentialDifference θ x i = diagonalQuaternionInclusion (θ x i • imaginaryUnits 0 - e.connectionFormJKPart x i) := by
  rw [diagonalQuaternionInclusion_apply]; rfl

theorem connectionFormJKPart_apply (e : Frame) (x : RealFourSpace) (i : Fin 4) :
    e.connectionFormJKPart x i = e.selfDualConnectionForm x i - (e.selfDualConnectionForm x i).imI • imaginaryUnits 0 := rfl

theorem selfDualConnectionPotential_add_smul_reducedPotentialDifference (e : Frame) (θ : RealFourSpace → RealFourSpace) (ζ : ℝ) (y : RealFourSpace) :
    e.selfDualConnectionPotential y + ζ • e.reducedPotentialDifference θ y =
      WithLp.toLp 2 fun j => diagonalQuaternionInclusion (e.selfDualConnectionForm y j + ζ • (θ y j • imaginaryUnits 0 - e.connectionFormJKPart y j)) := by
  ext j : 1
  simp only [PiLp.add_apply, PiLp.smul_apply, selfDualConnectionPotential_apply, reducedPotentialDifference_apply, map_add, map_smul]

theorem cotangentTensorMap_diagonalQuaternionInclusion (O : RealFourSpace →L[ℝ] RealFourSpace) (w : Fin 4 → ℍ) (i : Fin 4) :
    pullbackTensorMap O (ContinuousLinearMap.id ℝ _) (WithLp.toLp 2 fun j => diagonalQuaternionInclusion (w j)) i =
      diagonalQuaternionInclusion (∑ j, O (EuclideanSpace.single i 1) j • w j) := by
  simp [pullbackTensorMap, map_sum, map_smul]

theorem imCoords_add (u v : ℍ) : imCoords (u + v) = imCoords u + imCoords v := by
  funext m; fin_cases m <;> simp [imCoords]

theorem imCoords_smul (c : ℝ) (u : ℍ) : imCoords (c • u) = c • imCoords u := by
  funext m; fin_cases m <;> simp [imCoords]

theorem imCoords_add_smul_eq_conj_sub {p D Z V' spi vi : ℍ} {ζ : ℝ} (hs : spi = p * Z * star p - D * star p)
    (hv : ζ = 0 ∨ imCoords vi = imCoords (p * V' * star p)) :
    imCoords (spi + ζ • vi) = imCoords (p * (Z + ζ • V') * star p - D * star p) := by
  have e1 : p * (Z + ζ • V') * star p - D * star p = spi + ζ • (p * V' * star p) := by
    rw [hs, mul_add, add_mul, mul_smul_comm, smul_mul_assoc]; abel
  rw [e1, imCoords_add, imCoords_add, imCoords_smul, imCoords_smul]
  rcases hv with h | h
  · simp [h]
  · rw [h]

theorem sum_smul_smul_imaginaryUnits_sub_eq (c θ : Fin 4 → ℝ) (z : Fin 4 → ℍ) :
    ∑ j, c j • (θ j • imaginaryUnits 0 - (z j - (z j).imI • imaginaryUnits 0)) =
      ((∑ j, c j * θ j) + (∑ j, c j • z j).imI) • imaginaryUnits 0 - ∑ j, c j • z j := by
  simp only [Fin.sum_univ_four]
  ext <;> simp [imaginaryUnits] <;> ring

theorem imCoords_reduced_eq_imCoords_conj_of_normalizesImagI {p D Z : ℍ} (t : ℝ) (hN : NormalizesImagI p) (hD1 : (D * star p).imJ = 0)
    (hD2 : (D * star p).imK = 0) :
    imCoords ((conjImMatrix p 0 0 * t) • imaginaryUnits 0 - ((p * Z * star p - D * star p) -
        (p * Z * star p - D * star p).imI • imaginaryUnits 0)) =
      imCoords (p * ((t + Z.imI) • imaginaryUnits 0 - Z) * star p) := by
  rcases hN with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> funext m <;> fin_cases m <;>
    simp [imCoords, conjImMatrix, imaginaryUnits, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
      Quaternion.imK_mul, h1, h2] at hD1 hD2 ⊢ <;>
    first | ring1 | linear_combination hD1 | linear_combination -hD1 | linear_combination hD2 |
      linear_combination -hD2

theorem leftRightMulCLM_star_single_apply (p q : ℍ) (i j : Fin 4) :
    leftRightMulCLM (star p) (star q) (EuclideanSpace.single i 1) j = leftRightMulMatrix p q i j := by
  simp [leftRightMulCLM, leftRightMulMatrix_star]

theorem complexStructure_apply (v : RealFourSpace) (m : Fin 4) : complexStructure v m = ∑ n, leftRightMulMatrix (imaginaryUnits 0) 1 m n * v n := by
  simp [complexStructure, leftRightMulCLM]

theorem complexStructure_comm_leftRightMulMatrix_of_normalizesImagI {p : ℍ} (q : ℍ) (hN : NormalizesImagI p) (hp : ‖p‖ = 1) (g : Fin 4 → ℝ) (i : Fin 4) :
    ∑ n, leftRightMulMatrix (imaginaryUnits 0) 1 i n * ∑ j, leftRightMulMatrix p q n j * g j =
      conjImMatrix p 0 0 * ∑ j, leftRightMulMatrix p q i j * ∑ n, leftRightMulMatrix (imaginaryUnits 0) 1 j n * g n := by
  have hs : p.re ^ 2 + p.imI ^ 2 + p.imJ ^ 2 + p.imK ^ 2 = 1 := by
    rw [← quaternion_norm_sq_eq_coords, hp]; norm_num
  have ha : conjImMatrix p 0 0 = p.re ^ 2 + p.imI ^ 2 - p.imJ ^ 2 - p.imK ^ 2 := by
    simp [conjImMatrix, imCoords, imaginaryUnits, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
      Quaternion.imK_mul]; ring
  rcases hN with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have : conjImMatrix p 0 0 = 1 := by rw [ha, h1, h2]; rw [h1, h2] at hs; linarith
    rw [this, one_mul]
    fin_cases i <;> simp [leftRightMulMatrix, quaternionCoords, quaternionBasis, imaginaryUnits, Fin.sum_univ_four, Quaternion.re_mul,
      Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul, h1, h2] <;> ring
  · have : conjImMatrix p 0 0 = -1 := by rw [ha, h1, h2]; rw [h1, h2] at hs; linarith
    rw [this]
    fin_cases i <;> simp [leftRightMulMatrix, quaternionCoords, quaternionBasis, imaginaryUnits, Fin.sum_univ_four, Quaternion.re_mul,
      Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul, h1, h2] <;> ring

end DiagonalQuaternionPotential
end MonopoleEquations
