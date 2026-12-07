import MonopoleEquations.PhaseTransitionEnergy.UniformGeometryBounds
import MonopoleEquations.ConnectionsAndCurvature.CovariantDerivativeCongr
import MonopoleEquations.GaugeRepresentations.GaugeAlgebraAdjointAction
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace DiagonalQuaternionCurvature
open GaugeAlgebraBracketFormulas

def diagonalQuaternionEmbedding : ℍ →L[ℝ] InfinitesimalGaugeAlgebra 2 2 := InfinitesimalGaugeAlgebra.ofGaugeAlgebra ∘L
  (ContinuousLinearMap.prod (ContinuousLinearMap.pi fun _ : Fin 2 => ContinuousLinearMap.id ℝ ℍ) 0)

theorem ofGaugeAlgebra_diagonal_eq_diagonalQuaternionEmbedding (q : ℍ) : InfinitesimalGaugeAlgebra.ofGaugeAlgebra ((![q, q], 0) : GaugeAmbientAlgebra 2 2) = diagonalQuaternionEmbedding q := by
  show InfinitesimalGaugeAlgebra.ofGaugeAlgebra _ = InfinitesimalGaugeAlgebra.ofGaugeAlgebra _
  congr 1
  refine Prod.ext (funext fun a => ?_) rfl
  fin_cases a <;> rfl

@[simp] theorem diagonalQuaternionEmbedding_inl (q : ℍ) (a : Fin 2) (k : Fin 3) : diagonalQuaternionEmbedding q (.inl (a, k)) = imCoords q k := rfl
@[simp] theorem diagonalQuaternionEmbedding_inr (q : ℍ) (b : Fin 2) : diagonalQuaternionEmbedding q (.inr b) = 0 := by
  show ((0 : Fin 2 → ℂ) b).im = 0
  simp

theorem toGaugeAlgebra_diagonalQuaternionEmbedding {q : ℍ} (hq : star q = -q) : InfinitesimalGaugeAlgebra.toGaugeAlgebra (diagonalQuaternionEmbedding q) = ((fun _ => q, 0) : GaugeAmbientAlgebra 2 2) := by
  apply InfinitesimalGaugeAlgebra.toGaugeAlgebra_ofGaugeAlgebra_of_star_eq_neg
  refine Prod.ext (funext fun a => ?_) (funext fun b => ?_)
  · simp [hq]
  · simp

theorem star_commutator_eq_neg_of_star_eq_neg {p q : ℍ} (hp : star p = -p) (hq : star q = -q) : star (p * q - q * p) = -(p * q - q * p) := by
  rw [star_sub, star_mul, star_mul, hp, hq]; noncomm_ring

theorem bracket_diagonalQuaternionEmbedding {p q : ℍ} (hp : star p = -p) (hq : star q = -q) :
    InfinitesimalGaugeAlgebra.bracket (diagonalQuaternionEmbedding p) (diagonalQuaternionEmbedding q) = diagonalQuaternionEmbedding (p * q - q * p) := by
  apply InfinitesimalGaugeAlgebra.toGaugeAlgebra_injective
  rw [InfinitesimalGaugeAlgebra.toGaugeAlgebra_bracket, toGaugeAlgebra_diagonalQuaternionEmbedding hp, toGaugeAlgebra_diagonalQuaternionEmbedding hq, toGaugeAlgebra_diagonalQuaternionEmbedding (star_commutator_eq_neg_of_star_eq_neg hp hq)]
  refine Prod.ext (funext fun a => ?_) (funext fun b => ?_) <;> simp

def quaternionFieldStrength (e : Frame) (w : Fin 4 → RealFourSpace → ℍ) (x : RealFourSpace) (i j : Fin 4) : ℍ :=
  e.directionalDeriv i (w j) x - e.directionalDeriv j (w i) x + (w i x * w j x - w j x * w i x) - ∑ k, e.structureCoeff i j k x • w k x

theorem fieldStrength_diagonalQuaternionEmbedding {e : Frame} {w : Fin 4 → RealFourSpace → ℍ} {x : RealFourSpace} (hw : ∀ k, DifferentiableAt ℝ (w k) x)
    (hs : ∀ k, star (w k x) = -w k x) (i j : Fin 4) :
    fieldStrength e (fun y => WithLp.toLp 2 fun k => diagonalQuaternionEmbedding (w k y)) x i j = diagonalQuaternionEmbedding (quaternionFieldStrength e w x i j) := by
  show e.directionalDeriv i (fun y => diagonalQuaternionEmbedding (w j y)) x - e.directionalDeriv j (fun y => diagonalQuaternionEmbedding (w i y)) x + InfinitesimalGaugeAlgebra.bracket (diagonalQuaternionEmbedding (w i x)) (diagonalQuaternionEmbedding (w j x)) -
    ∑ k, e.structureCoeff i j k x • diagonalQuaternionEmbedding (w k x) = _
  rw [Frame.directionalDeriv_continuousLinearMap diagonalQuaternionEmbedding (hw j), Frame.directionalDeriv_continuousLinearMap diagonalQuaternionEmbedding (hw i), bracket_diagonalQuaternionEmbedding (hs i) (hs j)]
  simp only [quaternionFieldStrength, map_sub, map_add, map_sum, map_smul]

def leftMulRep : QuaternionicRepresentation 0 0 ℍ := ⟨ContinuousLinearMap.mul ℝ ℍ, fun _ => 1⟩

theorem leftMulRep_isQuaternionicUnitary : leftMulRep.IsQuaternionicUnitary where
  quaternionMul_one := by change ContinuousLinearMap.mul ℝ ℍ 1 = 1; ext v : 1; simp
  quaternionMul_mul := fun a b => by
    change ContinuousLinearMap.mul ℝ ℍ (a * b) = ContinuousLinearMap.mul ℝ ℍ a * ContinuousLinearMap.mul ℝ ℍ b
    ext v : 1; simp [mul_assoc]
  inner_quaternionMul_left := fun a v w => by
    change ⟪a * v, w⟫ = ⟪v, star a * w⟫
    simp only [Quaternion.inner_def]
    simp; ring
  contDiff_groupAction := contDiff_const
  groupAction_one := rfl
  groupAction_mul := fun _ _ => by simp [leftMulRep]
  inner_groupAction_left := fun _ _ _ => by simp [leftMulRep]
  groupAction_commute_quaternionMul := fun _ _ => by simp [leftMulRep]

theorem quaternionFieldStrength_selfDualConnectionForm (hG : GaugeConnectionIdentities) {e : Frame} {U : Set RealFourSpace} (he : e.IsSmoothOn U) {x : RealFourSpace} (hx : x ∈ U)
    (i j : Fin 4) : quaternionFieldStrength e (fun k y => e.selfDualConnectionForm y k) x i j = e.selfDualCurvatureQuaternion x i j := by
  have h := (hG.curvature_eq_infinitesimalAction (P := leftMulRep) (A := (0 : GaugePotential 0 0)) leftMulRep_isQuaternionicUnitary he contDiffOn_const x hx i j).2.1
  have hd : ∀ k, DifferentiableAt ℝ (fun y => e.selfDualConnectionForm y k) x := fun k =>
    he.differentiableAt (contDiffOn_pi.1 he.contDiffOn_selfDualConnectionForm k) hx
  have h0 : ∀ ξ : InfinitesimalGaugeAlgebra 0 0, ξ = 0 := fun ξ => by
    ext α; rcases α with ⟨a, _⟩ | b
    · exact a.elim0
    · exact b.elim0
  have hΓ : leftMulRep.positiveSpinorConnection e 0 = fun y k => ContinuousLinearMap.mul ℝ ℍ (e.selfDualConnectionForm y k) := by
    funext y k
    simp only [QuaternionicRepresentation.positiveSpinorConnection]
    rw [h0 ((0 : GaugePotential 0 0) y k), map_zero, add_zero]; rfl
  have hc : curvature e (leftMulRep.positiveSpinorConnection e 0) x i j =
      ContinuousLinearMap.mul ℝ ℍ (quaternionFieldStrength e (fun k y => e.selfDualConnectionForm y k) x i j) := by
    rw [hΓ]
    show e.directionalDeriv i (fun y => ContinuousLinearMap.mul ℝ ℍ (e.selfDualConnectionForm y j)) x -
      e.directionalDeriv j (fun y => ContinuousLinearMap.mul ℝ ℍ (e.selfDualConnectionForm y i)) x +
      (ContinuousLinearMap.mul ℝ ℍ (e.selfDualConnectionForm x i) * ContinuousLinearMap.mul ℝ ℍ (e.selfDualConnectionForm x j) -
        ContinuousLinearMap.mul ℝ ℍ (e.selfDualConnectionForm x j) * ContinuousLinearMap.mul ℝ ℍ (e.selfDualConnectionForm x i)) -
      ∑ k, e.structureCoeff i j k x • ContinuousLinearMap.mul ℝ ℍ (e.selfDualConnectionForm x k) = _
    rw [Frame.directionalDeriv_continuousLinearMap _ (hd j), Frame.directionalDeriv_continuousLinearMap _ (hd i)]
    ext v : 1
    simp [quaternionFieldStrength, mul_assoc, sub_mul, add_mul, Finset.sum_mul, smul_mul_assoc]
  have hF : leftMulRep.infinitesimalAction (fieldStrength e (0 : GaugePotential 0 0) x i j) = 0 := by
    rw [h0 (fieldStrength e (0 : GaugePotential 0 0) x i j), map_zero]
  rw [hc, hF, add_zero] at h
  have h1 := congrArg (fun L : ℍ →L[ℝ] ℍ => L 1) h
  simpa [leftMulRep] using h1

def selfDualPart (G : Fin 4 → Fin 4 → ℍ) : Fin 3 → ℍ := ![G 0 1 + G 2 3, G 0 2 + G 3 1, G 0 3 + G 1 2]
def antiSelfDualPart (G : Fin 4 → Fin 4 → ℍ) : Fin 3 → ℍ := ![G 0 1 - G 2 3, G 0 2 - G 3 1, G 0 3 - G 1 2]
def characteristicDensity (G : Fin 4 → Fin 4 → ℍ) : ℝ := ∑ a, ∑ k, imCoords (selfDualPart G a) k ^ 2 - ∑ a, ∑ k, imCoords (antiSelfDualPart G a) k ^ 2

theorem topologicalChargeDensity_diagonalQuaternionEmbedding {F : CotangentTensor (CotangentTensor (InfinitesimalGaugeAlgebra 2 2))} {G : Fin 4 → Fin 4 → ℍ} (hF : ∀ i j, F i j = diagonalQuaternionEmbedding (G i j)) :
    (∀ b, topologicalChargeDensity (.inr b) F = 0) ∧ ∀ j, topologicalChargeDensity (.inl j) F = characteristicDensity G := by
  have hP : ∀ a α, selfDualComponents _ F a α = diagonalQuaternionEmbedding (selfDualPart G a) α := by
    intro a α; fin_cases a <;> simp [selfDualComponents, selfDualPart, cotangentTensorEntry, hF, piLpCLM_apply, map_add]
  have hM : ∀ a α, antiSelfDualComponents _ F a α = diagonalQuaternionEmbedding (antiSelfDualPart G a) α := by
    intro a α; fin_cases a <;> simp [antiSelfDualComponents, antiSelfDualPart, cotangentTensorEntry, hF, piLpCLM_apply, map_sub]
  constructor
  · intro b
    simp only [topologicalChargeDensity, hP, hM]
    apply Finset.sum_eq_zero; intro a _; apply Finset.sum_eq_zero; intro α _
    rcases α with ⟨c, k⟩ | c
    · simp [GaugeAlgebraBasisIndex.factor]
    · by_cases h : c = b
      · subst h; simp
      · simp [GaugeAlgebraBasisIndex.factor, h]
  · intro j
    simp only [topologicalChargeDensity, characteristicDensity, hP, hM]
    fin_cases j <;> simp [GaugeAlgebraBasisIndex.factor, Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_two,
      Finset.sum_sub_distrib]

theorem sum_imCoords_sq_le_norm_sq (p : ℍ) : ∑ k, imCoords p k ^ 2 ≤ ‖p‖ ^ 2 := by
  have h := Quaternion.normSq_eq_norm_mul_self p
  rw [Quaternion.normSq_def'] at h
  simp only [Fin.sum_univ_three, imCoords, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  nlinarith [sq_nonneg p.re]

theorem abs_characteristicDensity_le {G : Fin 4 → Fin 4 → ℍ} {K : ℝ} (hG : ∀ i j, ‖G i j‖ ≤ K) : |characteristicDensity G| ≤ 12 * K ^ 2 := by
  have hK : 0 ≤ K := (norm_nonneg _).trans (hG 0 0)
  have h2 : ∀ p q : ℍ, ‖p‖ ≤ K → ‖q‖ ≤ K → ∑ k, imCoords (p + q) k ^ 2 ≤ 4 * K ^ 2 ∧
      ∑ k, imCoords (p - q) k ^ 2 ≤ 4 * K ^ 2 := by
    intro p q hp hq
    have a1 := sum_imCoords_sq_le_norm_sq (p + q); have a2 := sum_imCoords_sq_le_norm_sq (p - q)
    have b1 : ‖p + q‖ ≤ 2 * K := (norm_add_le _ _).trans (by linarith)
    have b2 : ‖p - q‖ ≤ 2 * K := (norm_sub_le _ _).trans (by linarith)
    have c1 : ‖p + q‖ ^ 2 ≤ (2 * K) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) b1 2
    have c2 : ‖p - q‖ ^ 2 ≤ (2 * K) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) b2 2
    constructor <;> nlinarith
  have hPs : ∑ a, ∑ k, imCoords (selfDualPart G a) k ^ 2 ≤ 12 * K ^ 2 := by
    rw [Fin.sum_univ_three]
    simp only [selfDualPart, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    linarith [(h2 _ _ (hG 0 1) (hG 2 3)).1, (h2 _ _ (hG 0 2) (hG 3 1)).1, (h2 _ _ (hG 0 3) (hG 1 2)).1]
  have hMs : ∑ a, ∑ k, imCoords (antiSelfDualPart G a) k ^ 2 ≤ 12 * K ^ 2 := by
    rw [Fin.sum_univ_three]
    simp only [antiSelfDualPart, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    linarith [(h2 _ _ (hG 0 1) (hG 2 3)).2, (h2 _ _ (hG 0 2) (hG 3 1)).2, (h2 _ _ (hG 0 3) (hG 1 2)).2]
  have p1 : 0 ≤ ∑ a, ∑ k, imCoords (selfDualPart G a) k ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have p2 : 0 ≤ ∑ a, ∑ k, imCoords (antiSelfDualPart G a) k ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [characteristicDensity, abs_le]; constructor <;> linarith

theorem characteristicDensity_smul_imaginaryUnits_zero (M : CotangentTensor (CotangentTensor ℝ)) :
    characteristicDensity (fun i j => M i j • imaginaryUnits 0) = ‖selfDualComponents ℝ M‖ ^ 2 - ‖antiSelfDualComponents ℝ M‖ ^ 2 := by
  simp [characteristicDensity, selfDualPart, antiSelfDualPart, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, imCoords, imaginaryUnits, selfDualComponents, antiSelfDualComponents, cotangentTensorEntry, piLpCLM_apply]

end DiagonalQuaternionCurvature
end MonopoleEquations
