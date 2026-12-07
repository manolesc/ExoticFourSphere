import MonopoleEquations.WeightedAnalysis.WeightedScaleEstimates
import MonopoleEquations.WeightedAnalysis.ConcreteRealization
open scoped Topology RealInnerProductSpace ContDiff
noncomputable section
namespace MonopoleEquations
namespace SymbolAdjointIdentities
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath

theorem adjoint_eq_of_isAdjointPair {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [CompleteSpace W'] {A : W →L[ℝ] W'} {B : W' →L[ℝ] W}
    (h : IsAdjointPair A B) : ContinuousLinearMap.adjoint (𝕜 := ℝ) A = B := by
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro x y
  rw [real_inner_comm, ← h y x, real_inner_comm]

theorem adjoint_quaternionicSymbolAdjoint_apply_self (hS : SymbolComplexStructureProperties) (x : DeformationTarget) : (ContinuousLinearMap.adjoint (𝕜 := ℝ) quaternionicSymbolAdjoint) (quaternionicSymbolAdjoint x) = x := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h18, -⟩ := hS
  simpa using DFunLike.congr_fun h18 x

theorem quaternionicSymbolAdjoint_adjoint_apply_self (hS : SymbolComplexStructureProperties) (x : FieldSpace) : quaternionicSymbolAdjoint ((ContinuousLinearMap.adjoint (𝕜 := ℝ) quaternionicSymbolAdjoint) x) = x := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h17, -⟩ := hS
  simpa using DFunLike.congr_fun h17 x

theorem quaternionicSymbolAdjoint_conj_symbol_eq_neg_symbolAdjoint (hS : SymbolComplexStructureProperties) (i : Fin 2) (x : DeformationTarget) : quaternionicSymbolAdjoint (symbol i (quaternionicSymbolAdjoint x)) = -symbolAdjoint i x := by
  have hk := adjoint_quaternionicSymbolAdjoint_apply_self hS x
  obtain ⟨h1, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h19, -⟩ := hS
  have e1 : ContinuousLinearMap.adjoint (𝕜 := ℝ) (quaternionicSymbolAdjoint ∘L symbol i) = -(quaternionicSymbolAdjoint ∘L symbol i) := adjoint_eq_of_isAdjointPair (h19 i)
  rw [ContinuousLinearMap.adjoint_comp, adjoint_eq_of_isAdjointPair (h1 i)] at e1
  have := DFunLike.congr_fun e1 (quaternionicSymbolAdjoint x)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.neg_apply, hk] at this
  rw [this, neg_neg]

theorem quaternionicSymbolAdjoint_symbol_eq_fieldQuaternionicUnit (hS : SymbolComplexStructureProperties) : (∀ y, quaternionicSymbolAdjoint (symbol 0 y) = fieldQuaternionicUnit y) ∧ ∀ y, quaternionicSymbolAdjoint (symbol 1 y) = -fieldQuaternionicUnit (fieldSymbolComplexStructure y) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h20, h21, -⟩ := hS
  exact ⟨fun y => by simpa using DFunLike.congr_fun h20 y, fun y => by simpa using DFunLike.congr_fun h21 y⟩

theorem quaternionicSymbolAdjoint_symbol_fieldInfinitesimalAction (hS : SymbolComplexStructureProperties) (i : Fin 2) (ξ : GaugeAlgebra) (x : FieldSpace) :
    quaternionicSymbolAdjoint (symbol i (fieldInfinitesimalAction ξ x)) = fieldInfinitesimalAction ξ (quaternionicSymbolAdjoint (symbol i x)) := by
  obtain ⟨g0, g1'⟩ := quaternionicSymbolAdjoint_symbol_eq_fieldQuaternionicUnit hS
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, h15, -⟩ := hS
  have hI := DFunLike.congr_fun (h15 ξ).2.2.2.1
  have hJ := DFunLike.congr_fun (h15 ξ).2.2.1
  simp only [ContinuousLinearMap.comp_apply] at hI hJ
  match i with
  | 0 => rw [g0, g0, hI]
  | 1 => rw [g1', g1', map_neg, ← hJ, ← hI]

theorem quaternionicSymbolAdjoint_symbol_fieldDiagonal_swap (hS : SymbolComplexStructureProperties) (i : Fin 2) (α β γ : ℝ) (x : FieldSpace) :
    quaternionicSymbolAdjoint (symbol i (fieldDiagonal α β γ x)) = fieldDiagonal β α γ (quaternionicSymbolAdjoint (symbol i x)) := by
  obtain ⟨g0, g1'⟩ := quaternionicSymbolAdjoint_symbol_eq_fieldQuaternionicUnit hS
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, h14, -⟩ := hS
  have hI := DFunLike.congr_fun (h14 α β γ).2.2
  have hJ := DFunLike.congr_fun (h14 α β γ).2.1
  simp only [ContinuousLinearMap.comp_apply] at hI hJ
  match i with
  | 0 => rw [g0, g0, hI]
  | 1 => rw [g1', g1', map_neg, ← hJ, hI]

theorem fieldDiagonal_smul_add_swap_smul_add_smul_eq_zero (hA : FieldComponentProperties) (ℓ e : ℝ) (α β γ : ℝ) (h1 : ℓ * (α + β) + e = 0) (h2 : 2 * ℓ * γ + e = 0) (y : FieldSpace) :
    ℓ • fieldDiagonal α β γ y + ℓ • fieldDiagonal β α γ y + e • y = 0 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h21, -, ⟨L, hL⟩, -⟩ := hA
  have h0 : ℓ • (α, β, γ) + ℓ • (β, α, γ) + e • ((1 : ℝ), (1 : ℝ), (1 : ℝ)) = 0 := by
    ext
    · simp; linear_combination h1
    · simp; linear_combination h1
    · simp; linear_combination h2
  have := congrArg (fun q => L q y) h0
  simp only [map_add, map_smul, map_zero, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.zero_apply] at this
  simp only [hL] at this
  rw [h21] at this
  simpa using this

theorem quaternionicSymbolAdjoint_conj_eq_adjoint_of_isAdjointPair (hS : SymbolComplexStructureProperties) (M : FieldSpace →L[ℝ] DeformationTarget) (hM : IsAdjointPair (quaternionicSymbolAdjoint ∘L M) (quaternionicSymbolAdjoint ∘L M)) (w : DeformationTarget) :
    quaternionicSymbolAdjoint (M (quaternionicSymbolAdjoint w)) = (ContinuousLinearMap.adjoint (𝕜 := ℝ) M) w := by
  have hk := adjoint_quaternionicSymbolAdjoint_apply_self hS w
  have e1 : ContinuousLinearMap.adjoint (𝕜 := ℝ) (quaternionicSymbolAdjoint ∘L M) = quaternionicSymbolAdjoint ∘L M := adjoint_eq_of_isAdjointPair hM
  rw [ContinuousLinearMap.adjoint_comp] at e1
  have := DFunLike.congr_fun e1 (quaternionicSymbolAdjoint w)
  simp only [ContinuousLinearMap.comp_apply, hk] at this
  exact this.symm

theorem quaternionicSymbolAdjoint_conj_eq_adjoint_add_symbolAdjoint (hS : SymbolComplexStructureProperties) (hA : FieldComponentProperties) (M : FieldSpace →L[ℝ] DeformationTarget) (hM : IsAdjointPair (quaternionicSymbolAdjoint ∘L M) (quaternionicSymbolAdjoint ∘L M))
    (ℓ c : ℝ) (ξ : Fin 2 → GaugeAlgebra) (α β γ e : Fin 2 → ℝ) (h1 : ∀ j, ℓ * (α j + β j) + e j = 0)
    (h2 : ∀ j, 2 * ℓ * γ j + e j = 0) (w : DeformationTarget) :
    quaternionicSymbolAdjoint ((ℓ • ∑ j, symbol j ∘L (fieldInfinitesimalAction (ξ j) + fieldDiagonal (α j) (β j) (γ j)) + c • M) (quaternionicSymbolAdjoint w)) =
      (ContinuousLinearMap.adjoint (𝕜 := ℝ)
        (ℓ • ∑ j, symbol j ∘L (fieldInfinitesimalAction (ξ j) + fieldDiagonal (α j) (β j) (γ j)) + c • M)) w + ∑ j, e j • symbolAdjoint j w := by
  have hadj : ∀ j, ContinuousLinearMap.adjoint (𝕜 := ℝ) (symbol j ∘L (fieldInfinitesimalAction (ξ j) + fieldDiagonal (α j) (β j) (γ j))) =
      (-fieldInfinitesimalAction (ξ j) + fieldDiagonal (α j) (β j) (γ j)) ∘L symbolAdjoint j := by
    intro j
    obtain ⟨h1', -, -, -, -, -, -, -, -, -, -, -, -, -, h15, -⟩ := hS
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h20, -⟩ := hA
    rw [ContinuousLinearMap.adjoint_comp, adjoint_eq_of_isAdjointPair (h1' j), map_add, adjoint_eq_of_isAdjointPair (h15 (ξ j)).1,
      adjoint_eq_of_isAdjointPair (h20 (α j) (β j) (γ j)).2.2.1]
  have d0 := fieldDiagonal_smul_add_swap_smul_add_smul_eq_zero hA ℓ (e 0) (α 0) (β 0) (γ 0) (h1 0) (h2 0) (symbolAdjoint 0 w)
  have d1 := fieldDiagonal_smul_add_swap_smul_add_smul_eq_zero hA ℓ (e 1) (α 1) (β 1) (γ 1) (h1 1) (h2 1) (symbolAdjoint 1 w)
  simp only [map_add, map_sum, map_smulₛₗ, hadj, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.sum_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.neg_apply, map_smul,
    quaternionicSymbolAdjoint_symbol_fieldInfinitesimalAction hS, quaternionicSymbolAdjoint_symbol_fieldDiagonal_swap hS, quaternionicSymbolAdjoint_conj_symbol_eq_neg_symbolAdjoint hS, quaternionicSymbolAdjoint_conj_eq_adjoint_of_isAdjointPair hS M hM, map_neg, Fin.sum_univ_two, conj_trivial, RingHom.id_apply]
  linear_combination (norm := module) -d0 - d1

theorem partialLogDeriv_mul {f g : ℂ → ℝ} {z : ℂ} (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z)
    (hf0 : f z ≠ 0) (hg0 : g z ≠ 0) (j : Fin 2) :
    partialLogDeriv (fun x => f x * g x) z j = partialLogDeriv f z j + partialLogDeriv g z j := by
  unfold partialLogDeriv
  rw [show (fun x => f x * g x) = f * g from rfl, (hf.hasFDerivAt.mul hg.hasFDerivAt).fderiv]
  simp only [Pi.mul_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  field_simp
  ring

theorem fderiv_continuousLinearMap_comp {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : E →L[ℝ] F) (f : ℂ → E) (z : ℂ) (hv : DifferentiableAt ℝ f z) :
    fderiv ℝ (fun w => A (f w)) z = A ∘L fderiv ℝ f z :=
  (A.hasFDerivAt.comp z hv.hasFDerivAt).fderiv

def weightRatio (x : ℂ) : ℝ := slowWeight x / lengthScale x

theorem lengthScale_mul_partialLogDeriv_modelWeight_add_eq_zero (hG : ScaleFunctionsProperties) (hW : WeightProperties) {z : ℂ} (hz : z ∈ originComplement) (a : ℝ) (j : Fin 2) :
    lengthScale z * (partialLogDeriv (modelWeight a) z j + partialLogDeriv (modelWeight (-a)) z j) +
      (fderiv ℝ lengthScale z (coordDirection j) - lengthScale z * fderiv ℝ slowWeight z (coordDirection j) / slowWeight z) = 0 ∧
    2 * lengthScale z * partialLogDeriv (modelWeight 0) z j + (fderiv ℝ lengthScale z (coordDirection j) - lengthScale z * fderiv ℝ slowWeight z (coordDirection j) / slowWeight z) = 0 := by
  obtain ⟨-, -, h3, -, -, hℓ, hρ, -⟩ := hG
  obtain ⟨-, -, -, -, hhw, hl1, -⟩ := hW
  have dif : ∀ {f : ℂ → ℝ}, IsWeight f → DifferentiableAt ℝ f z := fun hf =>
    (hf.contDiffOn.contDiffAt (isOpen_puncturedPlane.mem_nhds hz)).differentiableAt (by simp)
  have ℓpos : ∀ x, 0 < lengthScale x := fun x => (h3 x).1
  have ρpos : ∀ x, 0 < slowWeight x := fun x => lt_of_lt_of_le one_pos (h3 x).2.2.1
  have l1pos : ∀ x, 0 < doubledLengthScale x := fun x => (hl1 x).2.2.2.1
  have hq : ∀ x, 0 < slowWeight x / lengthScale x := fun x => div_pos (ρpos x) (ℓpos x)
  have hwpos : ∀ b x, 0 < modelWeight b x := fun b x => mul_pos (Real.sqrt_pos.2 (hq x)) (Real.rpow_pos_of_pos (l1pos x) b)
  have f1 : (fun x => modelWeight a x * modelWeight (-a) x) = weightRatio := by
    funext x
    unfold modelWeight weightRatio
    rw [Real.rpow_neg (l1pos x).le]
    have hne : doubledLengthScale x ^ a ≠ 0 := (Real.rpow_pos_of_pos (l1pos x) a).ne'
    calc √(slowWeight x / lengthScale x) * doubledLengthScale x ^ a * (√(slowWeight x / lengthScale x) * (doubledLengthScale x ^ a)⁻¹)
        = (√(slowWeight x / lengthScale x) * √(slowWeight x / lengthScale x)) * (doubledLengthScale x ^ a * (doubledLengthScale x ^ a)⁻¹) := by ring
      _ = slowWeight x / lengthScale x := by rw [Real.mul_self_sqrt (hq x).le, mul_inv_cancel₀ hne, mul_one]
  have f2 : (fun x => modelWeight 0 x * modelWeight 0 x) = weightRatio := by
    funext x
    unfold modelWeight weightRatio
    rw [Real.rpow_zero, mul_one, Real.mul_self_sqrt (hq x).le]
  have f3 : (fun x => lengthScale x * weightRatio x) = slowWeight := by
    funext x
    unfold weightRatio
    field_simp [(ℓpos x).ne']
  have dq : DifferentiableAt ℝ weightRatio z := by
    have : weightRatio = fun x => slowWeight x * (lengthScale x)⁻¹ := by funext x; simp [weightRatio, div_eq_mul_inv]
    rw [this]
    exact (dif hρ).mul ((dif hℓ).inv (ℓpos z).ne')
  have e1 := partialLogDeriv_mul (dif (hhw a)) (dif (hhw (-a))) (hwpos a z).ne' (hwpos (-a) z).ne' j
  rw [f1] at e1
  have e3 := partialLogDeriv_mul (dif (hhw 0)) (dif (hhw 0)) (hwpos 0 z).ne' (hwpos 0 z).ne' j
  rw [f2] at e3
  have e2 := partialLogDeriv_mul (dif hℓ) dq (ℓpos z).ne' (hq z).ne' j
  rw [f3] at e2
  have key : lengthScale z * partialLogDeriv weightRatio z j = lengthScale z * fderiv ℝ slowWeight z (coordDirection j) / slowWeight z - fderiv ℝ lengthScale z (coordDirection j) := by
    have : partialLogDeriv weightRatio z j = partialLogDeriv slowWeight z j - partialLogDeriv lengthScale z j := by linarith
    rw [this]
    unfold partialLogDeriv
    field_simp [(ℓpos z).ne', (ρpos z).ne']
  exact ⟨by linear_combination key - lengthScale z * e1, by linear_combination key - lengthScale z * e3⟩

def adjointCLM : (FieldSpace →L[ℝ] DeformationTarget) →L[ℝ] (DeformationTarget →L[ℝ] FieldSpace) := LinearMap.mkContinuous
  { toFun := fun A => (ContinuousLinearMap.adjoint (𝕜 := ℝ)) A
    map_add' := fun A B => map_add _ A B
    map_smul' := fun c A => by simp only [map_smulₛₗ, conj_trivial, RingHom.id_apply] }
  1 (fun A => by simp)

theorem adjointCLM_apply (A : FieldSpace →L[ℝ] DeformationTarget) : adjointCLM A = ContinuousLinearMap.adjoint (𝕜 := ℝ) A := rfl

theorem quaternionicSymbolAdjoint_conj_symmetricModelPart (hS : SymbolComplexStructureProperties) (hA : FieldComponentProperties) (hM : MassTermProperties) (hG : ScaleFunctionsProperties) (hW : WeightProperties) (D : CouplingPath) (hD : D.IsAdmissible) (s : ℝ)
    {z : ℂ} (hz : z ∈ originComplement) (w : DeformationTarget) :
    quaternionicSymbolAdjoint (D.symmetricModelPart s z (quaternionicSymbolAdjoint w)) = adjointZerothOrderTerm symbolAdjoint (fun z => ContinuousLinearMap.adjoint (𝕜 := ℝ) (D.symmetricModelPart s z)) z w := by
  have hMM : IsAdjointPair (quaternionicSymbolAdjoint ∘L D.massTerm) (quaternionicSymbolAdjoint ∘L D.massTerm) := (hM D hD).2.2.2.2.2.2.1
  have e := quaternionicSymbolAdjoint_conj_eq_adjoint_add_symbolAdjoint hS hA D.massTerm hMM (lengthScale z) (lengthScale z ^ D.coneExponentAt s * (1 - diskCutoff z)) (D.basePotential s z)
    (fun j => partialLogDeriv (modelWeight (1 / 10 - 1 / 2)) z j) (fun j => partialLogDeriv (modelWeight (1 / 2 - 1 / 10)) z j) (fun j => partialLogDeriv (modelWeight 0) z j)
    (fun j => fderiv ℝ lengthScale z (coordDirection j) - lengthScale z * fderiv ℝ slowWeight z (coordDirection j) / slowWeight z) ?_ ?_ w
  · simp only [adjointZerothOrderTerm, ContinuousLinearMap.add_apply, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply]
    exact e
  · intro j
    have := (lengthScale_mul_partialLogDeriv_modelWeight_add_eq_zero hG hW hz (1 / 10 - 1 / 2) j).1
    rw [show -(1 / 10 - 1 / 2 : ℝ) = 1 / 2 - 1 / 10 by norm_num] at this
    exact this
  · intro j
    exact (lengthScale_mul_partialLogDeriv_modelWeight_add_eq_zero hG hW hz 0 j).2

end SymbolAdjointIdentities
end MonopoleEquations
