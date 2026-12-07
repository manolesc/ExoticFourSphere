import MonopoleEquations.PhaseTransitionEnergy.QuaternionTransitionSign
open scoped Quaternion RealInnerProductSpace ContDiff Topology Manifold
open Set Metric
noncomputable section
namespace MonopoleEquations
namespace QuaternionTransitionSign

theorem toQuaternion_smul (c : ℝ) (v : RealFourSpace) : toQuaternion (c • v) = c • toQuaternion v := by
  ext <;> simp only [Quaternion.re_smul, Quaternion.imI_smul, Quaternion.imJ_smul, Quaternion.imK_smul] <;>
    simp [toQuaternion]

theorem complexStructure_cotangentTensorMap_leftRightMulCLM {P Q : ℍ} {ε : ℝ} (h : IsSignOfTransition ε P) (v : RealFourSpace) :
    complexStructure (pullbackTensorMap (leftRightMulCLM (star P) (star Q)) (1 : ℝ →L[ℝ] ℝ) v) =
      ε • pullbackTensorMap (leftRightMulCLM (star P) (star Q)) (1 : ℝ →L[ℝ] ℝ) (complexStructure v) := by
  apply eq_of_toQuaternion_eq
  rw [toQuaternion_complexStructure, toQuaternion_smul, toQuaternion_cotangentTensorMap_leftRightMulCLM, toQuaternion_cotangentTensorMap_leftRightMulCLM, toQuaternion_complexStructure, star_star]
  simp only [← mul_assoc]
  rw [imaginaryUnits_zero_mul_eq_smul_mul h, smul_mul_assoc, smul_mul_assoc]

theorem antisymmetrize_cotangentTensorMap_cotangentTensorMap (O : RealFourSpace →L[ℝ] RealFourSpace) (G : CotangentTensor (CotangentTensor ℝ)) :
    antisymmetrize ℝ (pullbackTensorMap O (pullbackTensorMap O (1 : ℝ →L[ℝ] ℝ)) G) = pullbackTensorMap O (pullbackTensorMap O (1 : ℝ →L[ℝ] ℝ)) (antisymmetrize ℝ G) := by
  ext i j
  simp [antisymmetrize_apply, cotangentTensorMap_apply, Fin.sum_univ_four]
  ring

theorem norm_selfDualPart_antiSelfDualPart_map_leftRightMulCLM [Fact TwoFormDecomposition] [Fact LocalIsometryNaturality] [Fact LeftRightMulIsDoubleCover] {p q : ℍ} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1)
    (F : CotangentTensor (CotangentTensor ℝ)) (hF : ∀ i j, F j i = -F i j) :
    ‖selfDualComponents ℝ (pullbackTensorMap (leftRightMulCLM (star p) (star q)) (pullbackTensorMap (leftRightMulCLM (star p) (star q)) (1 : ℝ →L[ℝ] ℝ)) F)‖ =
        ‖selfDualComponents ℝ F‖ ∧
      ‖antiSelfDualComponents ℝ (pullbackTensorMap (leftRightMulCLM (star p) (star q)) (pullbackTensorMap (leftRightMulCLM (star p) (star q)) (1 : ℝ →L[ℝ] ℝ)) F)‖ =
        ‖antiSelfDualComponents ℝ F‖ := by
  have hF1 := ((Fact.out : TwoFormDecomposition).eq_selfDual_add_antiSelfDual_of_skew F hF).1
  have hO : ∀ v, ‖leftRightMulCLM (star p) (star q) v‖ = ‖v‖ :=
    ((Fact.out : LeftRightMulIsDoubleCover).2.2.1 (star p) (star q) (by rw [norm_star, hp]) (by rw [norm_star, hq])).1
  have h1 : ∀ v : CotangentTensor ℝ, ‖pullbackTensorMap (leftRightMulCLM (star p) (star q)) (1 : ℝ →L[ℝ] ℝ) v‖ = ‖v‖ :=
    ((Fact.out : LocalIsometryNaturality).norm_cotangentTensorMap (W := ℝ) (W' := ℝ) hO (fun v => by simp)).1
  have h2 : ∀ v : CotangentTensor (CotangentTensor ℝ), ‖pullbackTensorMap (leftRightMulCLM (star p) (star q))
      (pullbackTensorMap (leftRightMulCLM (star p) (star q)) (1 : ℝ →L[ℝ] ℝ)) v‖ = ‖v‖ :=
    ((Fact.out : LocalIsometryNaturality).norm_cotangentTensorMap (W := CotangentTensor ℝ) (W' := CotangentTensor ℝ) hO h1).1
  have hact := fun w => (Fact.out : TwoFormDecomposition).cotangentTensorMap_inclusion_eq (W := ℝ) (W' := ℝ) (1 : ℝ →L[ℝ] ℝ) hp hq w
  have hinn := fun w => (Fact.out : TwoFormDecomposition).parts_of_inclusions (W := ℝ) w
  have hT : pullbackTensorMap (leftRightMulCLM (star p) (star q)) (pullbackTensorMap (leftRightMulCLM (star p) (star q)) (1 : ℝ →L[ℝ] ℝ)) F =
      selfDualToTwoTensor ℝ (selfDualTensorMap p 1 (selfDualComponents ℝ F)) + antiSelfDualInclusion ℝ (selfDualTensorMap q 1 (antiSelfDualComponents ℝ F)) := by
    conv_lhs => rw [hF1]
    rw [map_add, (hact _).1, (hact _).2]
  rw [hT, map_add, map_add, (hinn _).1, (hinn _).2.2.1, (hinn _).2.2.2.1, (hinn _).2.1, add_zero,
    zero_add]
  constructor
  · rw [← (hinn (selfDualTensorMap p 1 (selfDualComponents ℝ F))).2.2.2.2.1, ← (hact _).1, h2, (hinn _).2.2.2.2.1]
  · rw [← (hinn (selfDualTensorMap q 1 (antiSelfDualComponents ℝ F))).2.2.2.2.2.1, ← (hact _).2, h2, (hinn _).2.2.2.2.2.1]

theorem imI_sum_smul (a : Fin 4 → ℝ) (z : Fin 4 → ℍ) : (∑ j, a j • z j).imI = ∑ j, a j * (z j).imI := by
  simp only [imI_eq_inner_imaginaryUnits_zero, inner_sum, inner_smul_right]

theorem re_sum_smul (a : Fin 4 → ℝ) (z : Fin 4 → ℍ) : (∑ j, a j • z j).re = ∑ j, a j * (z j).re := by
  simp only [re_eq_inner_one, inner_sum, inner_smul_right]

theorem isLocalIsometry_of_subset_of_eqOn {e e' : Frame} {U U' V : Set RealFourSpace} {ψ : RealFourSpace → RealFourSpace} {O O' : RealFourSpace → (RealFourSpace →L[ℝ] RealFourSpace)}
    (h : e.IsLocalIsometry U e' U' ψ O) (hV : IsOpen V) (hVU : V ⊆ U) (hO : ∀ y ∈ V, O y = O' y) :
    e.IsLocalIsometry V e' U' ψ O' where
  source_smoothOn := Frame.IsSmoothOn.mono h.source_smoothOn hV hVU
  target_smoothOn := h.target_smoothOn
  contDiffOn := h.contDiffOn.mono hVU
  mapsTo := h.mapsTo.mono_left hVU
  norm_frameChange_apply := fun y hy v => by rw [← hO y hy]; exact h.norm_frameChange_apply y (hVU hy) v
  fderiv_comp_frame_eq := fun y hy => by rw [← hO y hy]; exact h.fderiv_comp_frame_eq y (hVU hy)

end QuaternionTransitionSign
end MonopoleEquations
