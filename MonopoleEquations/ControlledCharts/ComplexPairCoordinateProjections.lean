import MonopoleEquations.ControlledCharts.ControlledChartEstimates
open scoped ContDiff Topology Real RealInnerProductSpace
open Set Metric Filter FourManifoldQuotient MonopoleEquations.BubbleGluing
noncomputable section
namespace MonopoleEquations.CornerOverlapCorrection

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
theorem complexPairToRealFourSpace_add (v w : ComplexTwoSpace) : complexPairToRealFourSpace (v + w) = complexPairToRealFourSpace v + complexPairToRealFourSpace w := by
  rw [← complexPairEquivRealFourSpace_apply, ← complexPairEquivRealFourSpace_apply, ← complexPairEquivRealFourSpace_apply, map_add]
theorem realFourSpaceToComplexPair_complexStructure (v : RealFourSpace) : realFourSpaceToComplexPair (complexStructure v) = Complex.I • realFourSpaceToComplexPair v := by
  have := (Fact.out : OrthogonalComplexStructureFacts).complexStructure_complexPairToRealFourSpace (realFourSpaceToComplexPair v); rw [complexPairToRealFourSpace_realFourSpaceToComplexPair] at this; rw [this, realFourSpaceToComplexPair_complexPairToRealFourSpace]
end

theorem norm_complexPairToRealFourSpace_sq (z : ComplexTwoSpace) : ‖complexPairToRealFourSpace z‖ ^ 2 = ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
  simp [complexPairToRealFourSpace, Fin.sum_univ_four, Complex.sq_norm, Complex.normSq_apply]
  ring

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
theorem projSecondComplexCoord_eq_sub (v : RealFourSpace) : projSecondComplexCoord v = v - projFirstComplexCoord v := eq_sub_of_add_eq' (projFirstComplexCoord_add_projSecondComplexCoord v)
theorem projFirstComplexCoord_eq_sub (v : RealFourSpace) : projFirstComplexCoord v = v - projSecondComplexCoord v := eq_sub_of_add_eq (projFirstComplexCoord_add_projSecondComplexCoord v)
theorem norm_projFirstComplexCoord (v : RealFourSpace) : ‖projFirstComplexCoord v‖ = ‖(realFourSpaceToComplexPair v).1‖ := by
  have h := norm_complexPairToRealFourSpace_sq ((realFourSpaceToComplexPair v).1, 0); rw [← projFirstComplexCoord_apply] at h
  simpa using h
theorem norm_projSecondComplexCoord (v : RealFourSpace) : ‖projSecondComplexCoord v‖ = ‖(realFourSpaceToComplexPair v).2‖ := by
  have h := norm_complexPairToRealFourSpace_sq (0, (realFourSpaceToComplexPair v).2); rw [← projSecondComplexCoord_apply] at h
  simpa using h
theorem norm_sq_eq_norm_fst_sq_add_norm_snd_sq (v : RealFourSpace) : ‖v‖ ^ 2 = ‖(realFourSpaceToComplexPair v).1‖ ^ 2 + ‖(realFourSpaceToComplexPair v).2‖ ^ 2 := by
  have h := norm_complexPairToRealFourSpace_sq (realFourSpaceToComplexPair v); rwa [complexPairToRealFourSpace_realFourSpaceToComplexPair] at h
theorem norm_le_norm_fst_add_norm_snd (v : RealFourSpace) : ‖v‖ ≤ ‖(realFourSpaceToComplexPair v).1‖ + ‖(realFourSpaceToComplexPair v).2‖ := by
  have h := norm_sq_eq_norm_fst_sq_add_norm_snd_sq v
  nlinarith [norm_nonneg v, norm_nonneg (realFourSpaceToComplexPair v).1, norm_nonneg (realFourSpaceToComplexPair v).2,
    mul_nonneg (norm_nonneg (realFourSpaceToComplexPair v).1) (norm_nonneg (realFourSpaceToComplexPair v).2)]
theorem norm_fst_realFourSpaceToComplexPair_le (v : RealFourSpace) : ‖(realFourSpaceToComplexPair v).1‖ ≤ ‖v‖ := by
  have h := norm_sq_eq_norm_fst_sq_add_norm_snd_sq v
  nlinarith [norm_nonneg v, norm_nonneg (realFourSpaceToComplexPair v).1, sq_nonneg ‖(realFourSpaceToComplexPair v).2‖]
theorem norm_snd_realFourSpaceToComplexPair_le (v : RealFourSpace) : ‖(realFourSpaceToComplexPair v).2‖ ≤ ‖v‖ := by
  have h := norm_sq_eq_norm_fst_sq_add_norm_snd_sq v
  nlinarith [norm_nonneg v, norm_nonneg (realFourSpaceToComplexPair v).2, sq_nonneg ‖(realFourSpaceToComplexPair v).1‖]
theorem realFourSpaceToComplexPair_projFirstComplexCoord_eq (v : RealFourSpace) : realFourSpaceToComplexPair (projFirstComplexCoord v) = ((realFourSpaceToComplexPair v).1, 0) := by rw [projFirstComplexCoord_apply, realFourSpaceToComplexPair_complexPairToRealFourSpace]
theorem complexPair_projSecondCoord_eq_zero_snd (v : RealFourSpace) : realFourSpaceToComplexPair (projSecondComplexCoord v) = (0, (realFourSpaceToComplexPair v).2) := by rw [projSecondComplexCoord_apply, realFourSpaceToComplexPair_complexPairToRealFourSpace]
theorem norm_projFirstComplexCoord_le (v : RealFourSpace) : ‖projFirstComplexCoord v‖ ≤ ‖v‖ := by rw [norm_projFirstComplexCoord]; exact norm_fst_realFourSpaceToComplexPair_le v
theorem norm_projSecondComplexCoord_le (v : RealFourSpace) : ‖projSecondComplexCoord v‖ ≤ ‖v‖ := by rw [norm_projSecondComplexCoord]; exact norm_snd_realFourSpaceToComplexPair_le v
theorem projFirstComplexCoord_idem (v : RealFourSpace) : projFirstComplexCoord (projFirstComplexCoord v) = projFirstComplexCoord v := by rw [projFirstComplexCoord_apply (projFirstComplexCoord v), realFourSpaceToComplexPair_projFirstComplexCoord_eq, ← projFirstComplexCoord_apply]
theorem projSecondComplexCoord_idem (v : RealFourSpace) : projSecondComplexCoord (projSecondComplexCoord v) = projSecondComplexCoord v := by rw [projSecondComplexCoord_apply (projSecondComplexCoord v), complexPair_projSecondCoord_eq_zero_snd, ← projSecondComplexCoord_apply]
theorem realFourSpaceToComplexPair_projFirstComplexCoord (v : RealFourSpace) : realFourSpaceToComplexPair (projFirstComplexCoord v) = ((realFourSpaceToComplexPair v).1, 0) := by rw [projFirstComplexCoord_apply, realFourSpaceToComplexPair_complexPairToRealFourSpace]
theorem complexPair_projSecondCoord (v : RealFourSpace) : realFourSpaceToComplexPair (projSecondComplexCoord v) = (0, (realFourSpaceToComplexPair v).2) := by rw [projSecondComplexCoord_apply, realFourSpaceToComplexPair_complexPairToRealFourSpace]
theorem norm_fst_realFourSpaceToComplexPair_complexStructure (v : RealFourSpace) : ‖(realFourSpaceToComplexPair (complexStructure v)).1‖ = ‖(realFourSpaceToComplexPair v).1‖ := by rw [realFourSpaceToComplexPair_complexStructure]; simp
theorem norm_snd_realFourSpaceToComplexPair_complexStructure (v : RealFourSpace) : ‖(realFourSpaceToComplexPair (complexStructure v)).2‖ = ‖(realFourSpaceToComplexPair v).2‖ := by rw [realFourSpaceToComplexPair_complexStructure]; simp
end

theorem contDiffAt_fderiv {f : RealFourSpace → ℝ} {x : RealFourSpace} (h : ContDiffAt ℝ ∞ f x) : ContDiffAt ℝ ∞ (fderiv ℝ f) x :=
  h.fderiv_right (m := ∞) (by simp)
theorem contDiffAt_fderiv_fderiv {f : RealFourSpace → ℝ} {x : RealFourSpace} (h : ContDiffAt ℝ ∞ f x) :
    ContDiffAt ℝ ∞ (fderiv ℝ (fderiv ℝ f)) x :=
  (contDiffAt_fderiv h).fderiv_right (m := ∞) (by simp)
theorem contDiffAt_fderiv_fderiv_fderiv {f : RealFourSpace → ℝ} {x : RealFourSpace} (h : ContDiffAt ℝ ∞ f x) :
    ContDiffAt ℝ ∞ (fderiv ℝ (fderiv ℝ (fderiv ℝ f))) x :=
  (contDiffAt_fderiv_fderiv h).fderiv_right (m := ∞) (by simp)

theorem exists_bound_fderiv_upto_three_on_half_ball {f : RealFourSpace → ℝ} {δ : ℝ} (hf : ∀ x ∈ ball (0 : RealFourSpace) δ, ContDiffAt ℝ ∞ f x) :
    ∃ C, 0 ≤ C ∧ ∀ x ∈ ball (0 : RealFourSpace) (δ / 2), |f x| ≤ C ∧ ‖fderiv ℝ f x‖ ≤ C ∧
      ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ C ∧ ‖fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x‖ ≤ C := by
  have hK : closedBall (0 : RealFourSpace) (δ / 2) ⊆ ball 0 δ ∨ δ ≤ 0 := by
    rcases le_or_gt δ 0 with h | h
    · exact Or.inr h
    · exact Or.inl (closedBall_subset_ball (by linarith))
  rcases hK with hK | hK
  · have c0 : ContinuousOn f (closedBall 0 (δ / 2)) := fun x hx =>
      (hf x (hK hx)).continuousAt.continuousWithinAt
    have c1 : ContinuousOn (fderiv ℝ f) (closedBall 0 (δ / 2)) := fun x hx =>
      (contDiffAt_fderiv (hf x (hK hx))).continuousAt.continuousWithinAt
    have c2 : ContinuousOn (fderiv ℝ (fderiv ℝ f)) (closedBall 0 (δ / 2)) := fun x hx =>
      (contDiffAt_fderiv_fderiv (hf x (hK hx))).continuousAt.continuousWithinAt
    have c3 : ContinuousOn (fderiv ℝ (fderiv ℝ (fderiv ℝ f))) (closedBall 0 (δ / 2)) := fun x hx =>
      (contDiffAt_fderiv_fderiv_fderiv (hf x (hK hx))).continuousAt.continuousWithinAt
    obtain ⟨C0, h0⟩ := (isCompact_closedBall (0 : RealFourSpace) (δ / 2)).exists_bound_of_continuousOn c0
    obtain ⟨C1, h1⟩ := (isCompact_closedBall (0 : RealFourSpace) (δ / 2)).exists_bound_of_continuousOn c1
    obtain ⟨C2, h2⟩ := (isCompact_closedBall (0 : RealFourSpace) (δ / 2)).exists_bound_of_continuousOn c2
    obtain ⟨C3, h3⟩ := (isCompact_closedBall (0 : RealFourSpace) (δ / 2)).exists_bound_of_continuousOn c3
    refine ⟨max (max C0 C1) (max (max C2 C3) 0), by simp, fun x hx => ?_⟩
    have hx' := ball_subset_closedBall hx
    have e0 := h0 x hx'; have e1 := h1 x hx'; have e2 := h2 x hx'; have e3 := h3 x hx'
    rw [Real.norm_eq_abs] at e0
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact le_trans e0 (le_trans (le_max_left _ _) (le_max_left _ _))
    · exact le_trans e1 (le_trans (le_max_right _ _) (le_max_left _ _))
    · exact le_trans e2 (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _))
    · exact le_trans e3 (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _))
  · refine ⟨0, le_refl _, fun x hx => ?_⟩
    exfalso; rw [mem_ball] at hx; linarith [dist_nonneg (x := x) (y := 0)]

theorem fderiv_apply_eq_zero_of_eq_zero_on_fixedPoints {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : RealFourSpace → F} {U : Set RealFourSpace}
    {Q : RealFourSpace →L[ℝ] RealFourSpace} (hQQ : ∀ v, Q (Q v) = Q v)
    (hU : IsOpen U) {z : RealFourSpace} (hz : z ∈ U) (hz1 : Q z = z) (hf : DifferentiableAt ℝ f z)
    (h0 : ∀ x ∈ U, Q x = x → f x = 0) (w : RealFourSpace) : fderiv ℝ f z (Q w) = 0 := by
  have hφ : HasDerivAt (fun t : ℝ => z + t • Q w) (Q w) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Q w)).const_add z
  have h1 : HasDerivAt (f ∘ fun t : ℝ => z + t • Q w) (fderiv ℝ f z (Q w)) 0 := by
    exact hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 hφ (by simp)
  have hc : Continuous (fun t : ℝ => z + t • Q w) := by fun_prop
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), (f ∘ fun t : ℝ => z + t • Q w) t = 0 := by
    have := hc.continuousAt (x := 0) |>.preimage_mem_nhds (by simpa using hU.mem_nhds hz)
    filter_upwards [this] with t ht
    apply h0 _ ht
    rw [map_add, map_smul, hz1, hQQ]
  have h2 : HasDerivAt (f ∘ fun t : ℝ => z + t • Q w) 0 0 :=
    (hasDerivAt_const (0 : ℝ) (0 : F)).congr_of_eventuallyEq hev
  exact h1.unique h2

theorem norm_sub_apply_proj_le_mul_and_mem_ball {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : RealFourSpace → F} {Q : RealFourSpace →L[ℝ] RealFourSpace}
    (hQn : ∀ v, ‖Q v‖ ≤ ‖v‖) {y : RealFourSpace} {δ C : ℝ}
    (hd : ∀ x ∈ ball (0 : RealFourSpace) δ, DifferentiableAt ℝ f x)
    (hb : ∀ x ∈ ball (0 : RealFourSpace) δ, ‖fderiv ℝ f x‖ ≤ C) (hy : y ∈ ball (0 : RealFourSpace) δ) :
    ‖f y - f (Q y)‖ ≤ C * ‖y - Q y‖ ∧ Q y ∈ ball (0 : RealFourSpace) δ := by
  have hP : Q y ∈ ball (0 : RealFourSpace) δ := by
    rw [mem_ball, dist_zero_right] at hy ⊢; exact lt_of_le_of_lt (hQn y) hy
  refine ⟨?_, hP⟩
  exact (convex_ball (0 : RealFourSpace) δ).norm_image_sub_le_of_norm_fderiv_le hd hb hP hy

end MonopoleEquations.CornerOverlapCorrection
