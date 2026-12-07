import MonopoleEquations.ControlledCharts.ControlledChartEstimates
open scoped ContDiff Topology Real RealInnerProductSpace
open Set Metric Filter FourManifoldQuotient MonopoleEquations.BubbleGluing
noncomputable section
namespace MonopoleEquations.FaceOverlapCorrection

section
variable [Fact OrthogonalComplexStructureFacts]

def complexPairEquivRealFourSpace : (ℂ × ℂ) ≃L[ℝ] RealFourSpace := (Fact.out : OrthogonalComplexStructureFacts).exists_continuousLinearEquiv_complexPair.choose
theorem coe_complexPairEquivRealFourSpace : (complexPairEquivRealFourSpace : ℂ × ℂ → RealFourSpace) = complexPairToRealFourSpace := (Fact.out : OrthogonalComplexStructureFacts).exists_continuousLinearEquiv_complexPair.choose_spec.1
theorem coe_complexPairEquivRealFourSpace_symm : (complexPairEquivRealFourSpace.symm : RealFourSpace → ℂ × ℂ) = realFourSpaceToComplexPair := (Fact.out : OrthogonalComplexStructureFacts).exists_continuousLinearEquiv_complexPair.choose_spec.2
theorem complexPairEquivRealFourSpace_apply (z : ℂ × ℂ) : complexPairEquivRealFourSpace z = complexPairToRealFourSpace z := congrFun coe_complexPairEquivRealFourSpace z
theorem complexPairEquivRealFourSpace_symm_apply (v : RealFourSpace) : complexPairEquivRealFourSpace.symm v = realFourSpaceToComplexPair v := congrFun coe_complexPairEquivRealFourSpace_symm v
theorem realFourSpaceToComplexPair_complexPairToRealFourSpace (z : ℂ × ℂ) : realFourSpaceToComplexPair (complexPairToRealFourSpace z) = z := by
  rw [← complexPairEquivRealFourSpace_apply, ← complexPairEquivRealFourSpace_symm_apply, ContinuousLinearEquiv.symm_apply_apply]
theorem complexPairToRealFourSpace_realFourSpaceToComplexPair (v : RealFourSpace) : complexPairToRealFourSpace (realFourSpaceToComplexPair v) = v := by
  rw [← complexPairEquivRealFourSpace_apply, ← complexPairEquivRealFourSpace_symm_apply, ContinuousLinearEquiv.apply_symm_apply]
theorem continuous_realFourSpaceToComplexPair : Continuous realFourSpaceToComplexPair := by rw [← coe_complexPairEquivRealFourSpace_symm]; exact complexPairEquivRealFourSpace.symm.continuous
theorem realFourSpaceToComplexPair_add (v w : RealFourSpace) : realFourSpaceToComplexPair (v + w) = realFourSpaceToComplexPair v + realFourSpaceToComplexPair w := by
  rw [← complexPairEquivRealFourSpace_symm_apply, ← complexPairEquivRealFourSpace_symm_apply, ← complexPairEquivRealFourSpace_symm_apply, map_add]
theorem realFourSpaceToComplexPair_sub (v w : RealFourSpace) : realFourSpaceToComplexPair (v - w) = realFourSpaceToComplexPair v - realFourSpaceToComplexPair w := by
  rw [← complexPairEquivRealFourSpace_symm_apply, ← complexPairEquivRealFourSpace_symm_apply, ← complexPairEquivRealFourSpace_symm_apply, map_sub]
theorem realFourSpaceToComplexPair_smul (c : ℝ) (v : RealFourSpace) : realFourSpaceToComplexPair (c • v) = c • realFourSpaceToComplexPair v := by
  rw [← complexPairEquivRealFourSpace_symm_apply, ← complexPairEquivRealFourSpace_symm_apply, map_smul]
theorem complexPairToRealFourSpace_add (v w : ComplexTwoSpace) : complexPairToRealFourSpace (v + w) = complexPairToRealFourSpace v + complexPairToRealFourSpace w := by
  rw [← complexPairEquivRealFourSpace_apply, ← complexPairEquivRealFourSpace_apply, ← complexPairEquivRealFourSpace_apply, map_add]
theorem complexPairToRealFourSpace_sub (v w : ComplexTwoSpace) : complexPairToRealFourSpace (v - w) = complexPairToRealFourSpace v - complexPairToRealFourSpace w := by
  rw [← complexPairEquivRealFourSpace_apply, ← complexPairEquivRealFourSpace_apply, ← complexPairEquivRealFourSpace_apply, map_sub]

theorem realFourSpaceToComplexPair_complexStructure (v : RealFourSpace) : realFourSpaceToComplexPair (complexStructure v) = Complex.I • realFourSpaceToComplexPair v := by
  have := (Fact.out : OrthogonalComplexStructureFacts).complexStructure_complexPairToRealFourSpace (realFourSpaceToComplexPair v); rw [complexPairToRealFourSpace_realFourSpaceToComplexPair] at this; rw [this, realFourSpaceToComplexPair_complexPairToRealFourSpace]
theorem norm_complexStructure (v : RealFourSpace) : ‖complexStructure v‖ = ‖v‖ := (Fact.out : OrthogonalComplexStructureFacts).norm_complexStructure v
end

theorem norm_complexPairToRealFourSpace_sq (z : ComplexTwoSpace) : ‖complexPairToRealFourSpace z‖ ^ 2 = ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
  simp [complexPairToRealFourSpace, Fin.sum_univ_four, Complex.sq_norm, Complex.normSq_apply]
  ring

end MonopoleEquations.FaceOverlapCorrection

namespace MonopoleEquations.FaceOverlapCorrection
section
variable [Fact OrthogonalComplexStructureFacts]

def projFirstComplexCoord : RealFourSpace →L[ℝ] RealFourSpace := (complexPairEquivRealFourSpace : ComplexTwoSpace →L[ℝ] RealFourSpace) ∘L (ContinuousLinearMap.inl ℝ ℂ ℂ) ∘L
  (ContinuousLinearMap.fst ℝ ℂ ℂ) ∘L (complexPairEquivRealFourSpace.symm : RealFourSpace →L[ℝ] ComplexTwoSpace)
def projSecondComplexCoord : RealFourSpace →L[ℝ] RealFourSpace := (complexPairEquivRealFourSpace : ComplexTwoSpace →L[ℝ] RealFourSpace) ∘L (ContinuousLinearMap.inr ℝ ℂ ℂ) ∘L
  (ContinuousLinearMap.snd ℝ ℂ ℂ) ∘L (complexPairEquivRealFourSpace.symm : RealFourSpace →L[ℝ] ComplexTwoSpace)

theorem projFirstComplexCoord_apply (v : RealFourSpace) : projFirstComplexCoord v = complexPairToRealFourSpace ((realFourSpaceToComplexPair v).1, 0) := by
  simp [projFirstComplexCoord, complexPairEquivRealFourSpace_apply, complexPairEquivRealFourSpace_symm_apply]
theorem projSecondComplexCoord_apply (v : RealFourSpace) : projSecondComplexCoord v = complexPairToRealFourSpace (0, (realFourSpaceToComplexPair v).2) := by
  simp [projSecondComplexCoord, complexPairEquivRealFourSpace_apply, complexPairEquivRealFourSpace_symm_apply]
theorem projFirstComplexCoord_add_projSecondComplexCoord (v : RealFourSpace) : projFirstComplexCoord v + projSecondComplexCoord v = v := by
  rw [projFirstComplexCoord_apply, projSecondComplexCoord_apply, ← complexPairToRealFourSpace_add]; simp [complexPairToRealFourSpace_realFourSpaceToComplexPair]
theorem projSecondComplexCoord_apply_eq_sub (v : RealFourSpace) : projSecondComplexCoord v = v - projFirstComplexCoord v := eq_sub_of_add_eq' (projFirstComplexCoord_add_projSecondComplexCoord v)
theorem norm_projFirstComplexCoord (v : RealFourSpace) : ‖projFirstComplexCoord v‖ = ‖(realFourSpaceToComplexPair v).1‖ := by
  have h := norm_complexPairToRealFourSpace_sq ((realFourSpaceToComplexPair v).1, 0); rw [← projFirstComplexCoord_apply] at h
  simpa using h
theorem norm_fst_realFourSpaceToComplexPair_le (v : RealFourSpace) : ‖(realFourSpaceToComplexPair v).1‖ ≤ ‖v‖ := by
  have h := norm_complexPairToRealFourSpace_sq (realFourSpaceToComplexPair v); rw [complexPairToRealFourSpace_realFourSpaceToComplexPair] at h
  nlinarith [norm_nonneg v, norm_nonneg (realFourSpaceToComplexPair v).1, sq_nonneg ‖(realFourSpaceToComplexPair v).2‖]
theorem norm_projSecondComplexCoord_le (v : RealFourSpace) : ‖projSecondComplexCoord v‖ ≤ ‖v‖ := by
  have h := norm_complexPairToRealFourSpace_sq (0, (realFourSpaceToComplexPair v).2); rw [← projSecondComplexCoord_apply] at h
  have h2 := norm_complexPairToRealFourSpace_sq (realFourSpaceToComplexPair v); rw [complexPairToRealFourSpace_realFourSpaceToComplexPair] at h2
  simp at h
  nlinarith [norm_nonneg v, norm_nonneg (projSecondComplexCoord v), sq_nonneg ‖(realFourSpaceToComplexPair v).1‖]
theorem fst_realFourSpaceToComplexPair_projSecondComplexCoord (v : RealFourSpace) : (realFourSpaceToComplexPair (projSecondComplexCoord v)).1 = 0 := by rw [projSecondComplexCoord_apply, realFourSpaceToComplexPair_complexPairToRealFourSpace]
theorem projFirstComplexCoord_eq_zero_of_fst_eq_zero {v : RealFourSpace} (h : (realFourSpaceToComplexPair v).1 = 0) : projFirstComplexCoord v = 0 := by
  rw [projFirstComplexCoord_apply, h]; rw [← complexPairEquivRealFourSpace_apply]; simp
theorem norm_fst_realFourSpaceToComplexPair_complexStructure (v : RealFourSpace) : ‖(realFourSpaceToComplexPair (complexStructure v)).1‖ = ‖(realFourSpaceToComplexPair v).1‖ := by
  rw [realFourSpaceToComplexPair_complexStructure]; simp

theorem fderiv_apply_projSecondComplexCoord_eq_zero {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : RealFourSpace → F} {U : Set RealFourSpace}
    (hU : IsOpen U) {z : RealFourSpace} (hz : z ∈ U) (hz1 : (realFourSpaceToComplexPair z).1 = 0) (hf : DifferentiableAt ℝ f z)
    (h0 : ∀ x ∈ U, (realFourSpaceToComplexPair x).1 = 0 → f x = 0) (w : RealFourSpace) : fderiv ℝ f z (projSecondComplexCoord w) = 0 := by
  have hφ : HasDerivAt (fun t : ℝ => z + t • projSecondComplexCoord w) (projSecondComplexCoord w) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (projSecondComplexCoord w)).const_add z
  have h1 : HasDerivAt (f ∘ fun t : ℝ => z + t • projSecondComplexCoord w) (fderiv ℝ f z (projSecondComplexCoord w)) 0 := by
    exact hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 hφ (by simp)
  have hc : Continuous (fun t : ℝ => z + t • projSecondComplexCoord w) := by fun_prop
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), (f ∘ fun t : ℝ => z + t • projSecondComplexCoord w) t = 0 := by
    have := hc.continuousAt (x := 0) |>.preimage_mem_nhds (by simpa using hU.mem_nhds hz)
    filter_upwards [this] with t ht
    apply h0 _ ht
    rw [realFourSpaceToComplexPair_add, realFourSpaceToComplexPair_smul]; simp [hz1, fst_realFourSpaceToComplexPair_projSecondComplexCoord]
  have h2 : HasDerivAt (f ∘ fun t : ℝ => z + t • projSecondComplexCoord w) 0 0 :=
    (hasDerivAt_const (0 : ℝ) (0 : F)).congr_of_eventuallyEq hev
  exact h1.unique h2

theorem norm_sub_comp_projSecondComplexCoord_le {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : RealFourSpace → F} {ys y : RealFourSpace} {δ C : ℝ}
    (hys : (realFourSpaceToComplexPair ys).1 = 0) (hd : ∀ x ∈ ball ys δ, DifferentiableAt ℝ f x)
    (hb : ∀ x ∈ ball ys δ, ‖fderiv ℝ f x‖ ≤ C) (hy : y ∈ ball ys δ) :
    ‖f y - f (projSecondComplexCoord y)‖ ≤ C * ‖(realFourSpaceToComplexPair y).1‖ ∧ projSecondComplexCoord y ∈ ball ys δ ∧ (realFourSpaceToComplexPair (projSecondComplexCoord y)).1 = 0 := by
  have hP : projSecondComplexCoord y ∈ ball ys δ := by
    rw [mem_ball, dist_eq_norm] at hy ⊢
    have : projSecondComplexCoord y - ys = projSecondComplexCoord (y - ys) := by
      rw [map_sub, projSecondComplexCoord_apply_eq_sub ys, projFirstComplexCoord_eq_zero_of_fst_eq_zero hys, sub_zero]
    rw [this]; exact lt_of_le_of_lt (norm_projSecondComplexCoord_le _) hy
  refine ⟨?_, hP, fst_realFourSpaceToComplexPair_projSecondComplexCoord y⟩
  have := (convex_ball ys δ).norm_image_sub_le_of_norm_fderiv_le hd hb hP hy
  rw [projSecondComplexCoord_apply_eq_sub y, sub_sub_cancel, norm_projFirstComplexCoord] at this; rw [projSecondComplexCoord_apply_eq_sub y]; exact this

theorem contDiffAt_fderiv {f : RealFourSpace → ℝ} {x : RealFourSpace} (h : ContDiffAt ℝ ∞ f x) : ContDiffAt ℝ ∞ (fderiv ℝ f) x :=
  h.fderiv_right (m := ∞) (by simp)
theorem contDiffAt_fderiv_fderiv {f : RealFourSpace → ℝ} {x : RealFourSpace} (h : ContDiffAt ℝ ∞ f x) :
    ContDiffAt ℝ ∞ (fderiv ℝ (fderiv ℝ f)) x :=
  (contDiffAt_fderiv h).fderiv_right (m := ∞) (by simp)

theorem deriv_bounds_of_eq_zero_on_fst_eq_zero {ρ : RealFourSpace → ℝ} {ys y : RealFourSpace} {δ C : ℝ} (hys : (realFourSpaceToComplexPair ys).1 = 0)
    (hsm : ContDiffOn ℝ ∞ ρ (ball ys δ)) (h0 : ∀ x ∈ ball ys δ, (realFourSpaceToComplexPair x).1 = 0 → ρ x = 0)
    (hb1 : ∀ x ∈ ball ys δ, ‖fderiv ℝ ρ x‖ ≤ C) (hb2 : ∀ x ∈ ball ys δ, ‖fderiv ℝ (fderiv ℝ ρ) x‖ ≤ C)
    (hb3 : ∀ x ∈ ball ys δ, ‖fderiv ℝ (fderiv ℝ (fderiv ℝ ρ)) x‖ ≤ C) (hy : y ∈ ball ys δ) :
    |ρ y| ≤ C * ‖(realFourSpaceToComplexPair y).1‖ ∧ (∀ w, |fderiv ℝ ρ y (projSecondComplexCoord w)| ≤ C * ‖(realFourSpaceToComplexPair y).1‖ * ‖w‖) ∧
      ∀ v w, |fderiv ℝ (fderiv ℝ ρ) y (projSecondComplexCoord v) (projSecondComplexCoord w)| ≤ C * ‖(realFourSpaceToComplexPair y).1‖ * ‖v‖ * ‖w‖ := by
  have hcd : ∀ x ∈ ball ys δ, ContDiffAt ℝ ∞ ρ x := fun x hx =>
    hsm.contDiffAt (isOpen_ball.mem_nhds hx)
  have d0 : ∀ x ∈ ball ys δ, DifferentiableAt ℝ ρ x := fun x hx =>
    (hcd x hx).differentiableAt (by simp)
  have d1 : ∀ x ∈ ball ys δ, DifferentiableAt ℝ (fderiv ℝ ρ) x := fun x hx =>
    (contDiffAt_fderiv (hcd x hx)).differentiableAt (by simp)
  have d2 : ∀ x ∈ ball ys δ, DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ ρ)) x := fun x hx =>
    (contDiffAt_fderiv_fderiv (hcd x hx)).differentiableAt (by simp)
  have z1 : ∀ x ∈ ball ys δ, (realFourSpaceToComplexPair x).1 = 0 → ∀ w, fderiv ℝ ρ x (projSecondComplexCoord w) = 0 := fun x hx hx1 w =>
    fderiv_apply_projSecondComplexCoord_eq_zero isOpen_ball hx hx1 (d0 x hx) h0 w
  have z2 : ∀ x ∈ ball ys δ, (realFourSpaceToComplexPair x).1 = 0 → ∀ v w, fderiv ℝ (fderiv ℝ ρ) x (projSecondComplexCoord v) (projSecondComplexCoord w) = 0 := by
    intro x hx hx1 v w
    have hg : HasFDerivAt (fun x => fderiv ℝ ρ x (projSecondComplexCoord w))
        ((fderiv ℝ (fderiv ℝ ρ) x).flip (projSecondComplexCoord w)) x := by
      have := (d1 x hx).hasFDerivAt.clm_apply (hasFDerivAt_const (projSecondComplexCoord w) x)
      simpa using this
    have := fderiv_apply_projSecondComplexCoord_eq_zero (f := fun x => fderiv ℝ ρ x (projSecondComplexCoord w)) isOpen_ball hx hx1
      hg.differentiableAt (fun x hx hx1 => z1 x hx hx1 w) v
    rw [hg.fderiv] at this; simpa using this
  obtain ⟨m0, hP, hP1⟩ := norm_sub_comp_projSecondComplexCoord_le hys d0 hb1 hy
  obtain ⟨m1, -, -⟩ := norm_sub_comp_projSecondComplexCoord_le hys d1 hb2 hy
  obtain ⟨m2, -, -⟩ := norm_sub_comp_projSecondComplexCoord_le hys d2 hb3 hy
  refine ⟨?_, fun w => ?_, fun v w => ?_⟩
  · rw [h0 _ hP hP1, sub_zero, Real.norm_eq_abs] at m0; exact m0
  · have e : fderiv ℝ ρ y (projSecondComplexCoord w) = (fderiv ℝ ρ y - fderiv ℝ ρ (projSecondComplexCoord y)) (projSecondComplexCoord w) := by
      rw [sub_apply, z1 _ hP hP1, sub_zero]
    rw [e, ← Real.norm_eq_abs]
    refine le_trans (ContinuousLinearMap.le_opNorm _ _) ?_
    exact mul_le_mul m1 (norm_projSecondComplexCoord_le w) (norm_nonneg _) (le_trans (norm_nonneg _) m1)
  · have e : fderiv ℝ (fderiv ℝ ρ) y (projSecondComplexCoord v) (projSecondComplexCoord w) =
        (fderiv ℝ (fderiv ℝ ρ) y - fderiv ℝ (fderiv ℝ ρ) (projSecondComplexCoord y)) (projSecondComplexCoord v) (projSecondComplexCoord w) := by
      rw [sub_apply, sub_apply, z2 _ hP hP1, sub_zero]
    rw [e, ← Real.norm_eq_abs]
    refine le_trans (ContinuousLinearMap.le_opNorm _ _) ?_
    refine le_trans (mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)) ?_
    have h1 := norm_projSecondComplexCoord_le v; have h2 := norm_projSecondComplexCoord_le w
    have : 0 ≤ C * ‖(realFourSpaceToComplexPair y).1‖ := le_trans (norm_nonneg _) m2
    calc ‖fderiv ℝ (fderiv ℝ ρ) y - fderiv ℝ (fderiv ℝ ρ) (projSecondComplexCoord y)‖ * ‖projSecondComplexCoord v‖ * ‖projSecondComplexCoord w‖
        ≤ (C * ‖(realFourSpaceToComplexPair y).1‖) * ‖v‖ * ‖w‖ := by gcongr
      _ = _ := by ring
end
end MonopoleEquations.FaceOverlapCorrection
