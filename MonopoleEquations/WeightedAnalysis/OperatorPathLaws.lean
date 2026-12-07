import MonopoleEquations.WeightedAnalysis.ScaleBoundedBilinearExtension
open scoped Topology ContDiff RealInnerProductSpace
open Filter Set
noncomputable section
namespace MonopoleEquations
open InnerProductScale ScaleBoundedOperators

theorem operatorPathLaws [Fact ContinuousExtensionProperties] [Fact BoundedBilinearLaws] : OperatorPathLaws := by
  intro S _ _ σ S' _ _ σ'
  refine ⟨fun j k => isBoundedLinear_zero σ σ' j k, fun k => NormScaleExtension.isBoundedLinear_id σ le_rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro P P' c
    exact ⟨fun hP hP' => ⟨fun k => isBoundedLinear_add_smul σ σ' c (hP k) (hP' k), fun k => isBoundedLinear_sub σ σ' (hP k) (hP' k)⟩,
      fun hP hP' => ⟨fun k => isBoundedLinear_add_smul σ σ' c (hP k) (hP' k), fun k => isBoundedLinear_sub σ σ' (hP k) (hP' k)⟩⟩
  · intro P j k j' k' hP hj hk
    exact isBoundedLinear_mono σ σ' hP hj hk
  · intro P
    refine ⟨fun hP => ⟨fun k => isBoundedLinear_mono σ σ' (hP k) (Nat.le_succ k) le_rfl,
      fun k => ⟨fun _ => hP k, contDiff_const⟩⟩, fun hP k => ⟨fun _ => hP k, contDiff_const⟩⟩
  · intro P P'
    refine ⟨isSmoothFirstOrderPath_of_isSmoothZerothOrderPath σ σ', fun hP hP' => isBoundedLinear_and_contDiff_path_add σ σ' 0 hP hP', fun hP hP' => isBoundedLinear_and_contDiff_path_add σ σ' 1 hP hP',
      fun c hc => ⟨fun hP => isBoundedLinear_and_contDiff_path_smul σ σ' 0 hc hP, fun hP => isBoundedLinear_and_contDiff_path_smul σ σ' 1 hc hP⟩⟩
  · intro S'' _ _ σ''
    refine ⟨fun P R => ⟨fun hP hR => isBoundedLinear_and_contDiff_path_comp σ σ' σ'' 0 0 hP hR,
      fun hP hR => isBoundedLinear_and_contDiff_path_comp σ σ' σ'' 1 0 hP hR,
      fun hP hR => isBoundedLinear_and_contDiff_path_comp σ σ' σ'' 1 1 (fun k => hP (k + 1)) hR⟩,
      fun P R => ⟨fun hP hR k => isBoundedLinear_comp σ σ' σ'' (hP k) (hR k),
        fun hP hR k => isBoundedLinear_comp σ σ' σ'' (hP k) (hR k),
        fun hP hR k => isBoundedLinear_comp σ σ' σ'' (hP (k + 1)) (hR k)⟩,
      fun Q hQ => ⟨fun _ => hQ, fun m j _ _ => contDiff_const⟩,
      fun Q Q' hQ hQ' => isSmoothBilinearPath_add σ σ' σ'' hQ hQ'⟩

instance instFactOperatorPathLaws [Fact ContinuousExtensionProperties] [Fact BoundedBilinearLaws] : Fact OperatorPathLaws :=
  ⟨operatorPathLaws⟩

end MonopoleEquations
