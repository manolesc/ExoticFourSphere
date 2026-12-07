import MonopoleEquations.ControlledCharts.ScaledExpChartCorrection
open scoped ContDiff Topology Real RealInnerProductSpace Nat
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.TubeChartEstimates
open MonopoleEquations MonopoleEquations.BubbleGluing

section
variable [Fact OrthogonalComplexStructureFacts]

lemma complexStructureCLM_comm_symm (e : RealFourSpace ≃L[ℝ] RealFourSpace) (h : complexStructureCLM ∘L (e : RealFourSpace →L[ℝ] RealFourSpace) = (e : RealFourSpace →L[ℝ] RealFourSpace) ∘L complexStructureCLM) :
    complexStructureCLM ∘L (e.symm : RealFourSpace →L[ℝ] RealFourSpace) = (e.symm : RealFourSpace →L[ℝ] RealFourSpace) ∘L complexStructureCLM := by
  ext1 v
  have h1 : complexStructureCLM (e (e.symm v)) = e (complexStructureCLM (e.symm v)) := by
    have := congrArg (fun L : RealFourSpace →L[ℝ] RealFourSpace => L (e.symm v)) h; simpa using this
  simp only [ContinuousLinearMap.coe_comp', Function.comp_apply, ContinuousLinearEquiv.coe_coe]
  rw [ContinuousLinearEquiv.apply_symm_apply] at h1
  rw [h1, ContinuousLinearEquiv.symm_apply_apply]

lemma conj_holomorphic_one_add_smul_complexLinearPart (eT eS eG : RealFourSpace ≃L[ℝ] RealFourSpace) (dΦ : RealFourSpace →L[ℝ] RealFourSpace)
    (hc : dΦ = (eT : RealFourSpace →L[ℝ] RealFourSpace) ∘L (eS : RealFourSpace →L[ℝ] RealFourSpace) ∘L (eG : RealFourSpace →L[ℝ] RealFourSpace))
    (hΦJ : complexStructureCLM ∘L dΦ = dΦ ∘L complexStructureCLM) (hSJ : complexStructureCLM ∘L (eS : RealFourSpace →L[ℝ] RealFourSpace) = (eS : RealFourSpace →L[ℝ] RealFourSpace) ∘L complexStructureCLM) (b : ℝ) :
    dΦ.inverse ∘L (1 + b • (complexLinearPart (eT : RealFourSpace →L[ℝ] RealFourSpace) ∘L (eT : RealFourSpace →L[ℝ] RealFourSpace).inverse - 1)) ∘L dΦ =
      1 + b • (complexLinearPart (eG : RealFourSpace →L[ℝ] RealFourSpace).inverse ∘L (eG : RealFourSpace →L[ℝ] RealFourSpace) - 1) := by
  set eΦ : RealFourSpace ≃L[ℝ] RealFourSpace := eG.trans (eS.trans eT)
  have hΦ : dΦ = (eΦ : RealFourSpace →L[ℝ] RealFourSpace) := by rw [hc]; ext1 v; rfl
  have hT : (eT : RealFourSpace →L[ℝ] RealFourSpace) = dΦ ∘L (eG.symm : RealFourSpace →L[ℝ] RealFourSpace) ∘L (eS.symm : RealFourSpace →L[ℝ] RealFourSpace) := by
    rw [hc]; ext1 v; simp
  have hBc : complexLinearPart (eT : RealFourSpace →L[ℝ] RealFourSpace) = dΦ ∘L complexLinearPart (eG.symm : RealFourSpace →L[ℝ] RealFourSpace) ∘L (eS.symm : RealFourSpace →L[ℝ] RealFourSpace) := by
    rw [hT]; exact complexLinearPart_comp_of_comm hΦJ (complexStructureCLM_comm_symm eS hSJ)
  rw [ContinuousLinearMap.inverse_equiv, ContinuousLinearMap.inverse_equiv, hΦ,
    ContinuousLinearMap.inverse_equiv, hBc, hΦ]
  ext1 v
  simp only [ContinuousLinearMap.coe_comp', Function.comp_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.one_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearEquiv.coe_coe, map_add, map_smul, map_sub]
  simp [eΦ]

lemma adjointConj_add (A H H' : RealFourSpace →L[ℝ] RealFourSpace) : adjointConj A (H + H') = adjointConj A H + adjointConj A H' := by
  unfold adjointConj; ext1 v; simp
lemma adjointConj_sub (A H H' : RealFourSpace →L[ℝ] RealFourSpace) : adjointConj A (H - H') = adjointConj A H - adjointConj A H' := by
  unfold adjointConj; ext1 v; simp
lemma adjointConj_smul (A H : RealFourSpace →L[ℝ] RealFourSpace) (b : ℝ) : adjointConj A (b • H) = b • adjointConj A H := by
  unfold adjointConj; ext1 v; simp
lemma adjointConj_adjointConj (A B H : RealFourSpace →L[ℝ] RealFourSpace) : adjointConj A (adjointConj B H) = adjointConj (B ∘L A) H := by
  unfold adjointConj; rw [ContinuousLinearMap.adjoint_comp]; ext1 v; simp

lemma adjointConj_holomorphic_complexLinearPart_inverse (eT eS eG eB : RealFourSpace ≃L[ℝ] RealFourSpace) (dΦ : RealFourSpace →L[ℝ] RealFourSpace)
    (hc : dΦ = (eT : RealFourSpace →L[ℝ] RealFourSpace) ∘L (eS : RealFourSpace →L[ℝ] RealFourSpace) ∘L (eG : RealFourSpace →L[ℝ] RealFourSpace))
    (hΦJ : complexStructureCLM ∘L dΦ = dΦ ∘L complexStructureCLM) (hSJ : complexStructureCLM ∘L (eS : RealFourSpace →L[ℝ] RealFourSpace) = (eS : RealFourSpace →L[ℝ] RealFourSpace) ∘L complexStructureCLM)
    (hB : complexLinearPart (eG : RealFourSpace →L[ℝ] RealFourSpace).inverse = (eB : RealFourSpace →L[ℝ] RealFourSpace)) (X : RealFourSpace →L[ℝ] RealFourSpace) :
    adjointConj dΦ (adjointConj (complexLinearPart (eT : RealFourSpace →L[ℝ] RealFourSpace)).inverse X) = adjointConj (complexLinearPart (eG : RealFourSpace →L[ℝ] RealFourSpace).inverse).inverse (adjointConj (eS : RealFourSpace →L[ℝ] RealFourSpace) X) := by
  have hT : (eT : RealFourSpace →L[ℝ] RealFourSpace) = dΦ ∘L (eG.symm : RealFourSpace →L[ℝ] RealFourSpace) ∘L (eS.symm : RealFourSpace →L[ℝ] RealFourSpace) := by
    rw [hc]; ext1 v; simp
  have hBc : complexLinearPart (eT : RealFourSpace →L[ℝ] RealFourSpace) = dΦ ∘L complexLinearPart (eG.symm : RealFourSpace →L[ℝ] RealFourSpace) ∘L (eS.symm : RealFourSpace →L[ℝ] RealFourSpace) := by
    rw [hT]; exact complexLinearPart_comp_of_comm hΦJ (complexStructureCLM_comm_symm eS hSJ)
  simp only [ContinuousLinearMap.inverse_equiv] at hB ⊢
  rw [hBc, hB]
  set eΦ : RealFourSpace ≃L[ℝ] RealFourSpace := eG.trans (eS.trans eT)
  have hΦ : dΦ = (eΦ : RealFourSpace →L[ℝ] RealFourSpace) := by rw [hc]; ext1 v; rfl
  have he : dΦ ∘L (eB : RealFourSpace →L[ℝ] RealFourSpace) ∘L (eS.symm : RealFourSpace →L[ℝ] RealFourSpace) =
      ((eS.symm.trans (eB.trans eΦ)) : RealFourSpace →L[ℝ] RealFourSpace) := by rw [hΦ]; ext1 v; rfl
  rw [he, ContinuousLinearMap.inverse_equiv, adjointConj_adjointConj, adjointConj_adjointConj]
  congr 1
  rw [hΦ]; ext1 v; simp

end

lemma log_abs_det_comp_comp (A B C : RealFourSpace →L[ℝ] RealFourSpace) (hA : A.det ≠ 0) (hB : B.det ≠ 0) (hC : C.det ≠ 0) :
    Real.log |(A ∘L B ∘L C).det| = Real.log |A.det| + Real.log |B.det| + Real.log |C.det| := by
  have : ((A ∘L B ∘L C : RealFourSpace →L[ℝ] RealFourSpace) : RealFourSpace →ₗ[ℝ] RealFourSpace) =
      (A : RealFourSpace →ₗ[ℝ] RealFourSpace) ∘ₗ (B : RealFourSpace →ₗ[ℝ] RealFourSpace) ∘ₗ (C : RealFourSpace →ₗ[ℝ] RealFourSpace) := rfl
  simp only [ContinuousLinearMap.det] at hA hB hC ⊢
  rw [this, LinearMap.det_comp, LinearMap.det_comp]
  rw [abs_mul, abs_mul,
    Real.log_mul (abs_ne_zero.mpr hA) (mul_ne_zero (abs_ne_zero.mpr hB) (abs_ne_zero.mpr hC)),
    Real.log_mul (abs_ne_zero.mpr hB) (abs_ne_zero.mpr hC)]
  ring

lemma det_ne_zero_of_isInvertible {A : RealFourSpace →L[ℝ] RealFourSpace} (h : A.IsInvertible) : A.det ≠ 0 := by
  obtain ⟨e, rfl⟩ := h
  exact (LinearEquiv.isUnit_det' e.toLinearEquiv).ne_zero

end MonopoleEquations.TubeChartEstimates
