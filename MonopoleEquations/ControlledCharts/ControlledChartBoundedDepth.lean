import MonopoleEquations.ControlledCharts.ScaledLinearPart
open scoped ContDiff Topology Real RealInnerProductSpace
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.RescaledHolomorphicChart
open MonopoleEquations MonopoleEquations.BubbleGluing

theorem exists_isControlledHolomorphicChart_of_depth_le [Fact OrthogonalComplexStructureFacts] [Fact LogAbsDetFDerivPullbackProperties] [Fact ComplexSecondDerivCalculus] [Fact UniformDerivBoundsClosedUnderAlgebra] [Fact UniformDerivBoundsClosedUnderComp] (c : ConstantChoice)
    (hMp : IsOpen genericLocus) (hA : 1 ≤ c.lengthOffset)
    (hlam : ∀ D, ∀ u ∈ genericLocus, IsSmoothNear (c.depth D) u ∧ 0 ≤ c.depth D u)
    (hKc : ∀ S, IsCompact {u ∈ genericLocus | ∀ D, c.depth D u ≤ S})
    (hpot : ∀ t : ℝ, 0 ≤ t → ∀ u ∈ c.enlargedRegion t, IsSmoothNear (fun z : ℝ × ComplexTwoSpace => c.potential z.1 z.2) (t, u))
    (hpos0 : ∀ u ∈ genericLocus, complexSecondDeriv (c.potential 0 ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace u) ∈ posDefComplexLinearOperators) (S : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ L in atTop, ∀ u ∈ genericLocus, (∀ D, c.depth D u ≤ S) → ∃ Φ, IsControlledHolomorphicChart c L u Φ C 0 := by
  set K := {u ∈ genericLocus | ∀ D, c.depth D u ≤ S} with hKdef
  have hK := hKc S
  have hKM : K ⊆ genericLocus := fun u hu => hu.1
  obtain ⟨δ, hδ, M0, hM0, hK'c, hK'M, hM0b⟩ := exists_cthickening_subset_genericLocus_depth_le c hMp (fun D u hu => (hlam D u hu).1) K hK hKM
  set K' := cthickening δ K with hK'def
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ComplexTwoSpace)
  have hKR : K ⊆ closedBall 0 (max R 0) := hR.trans (closedBall_subset_closedBall (le_max_left _ _))
  set t0' : ℝ := (2 * (c.lengthOffset + 2 * M0))⁻¹ with ht0'def
  have hAM : 0 < c.lengthOffset + 2 * M0 := by linarith
  have ht0' : 0 < t0' := by positivity
  have ht0'e : t0' * (c.lengthOffset + 2 * M0) = 1 / 2 := by rw [ht0'def]; field_simp
  have hreg : ∀ t, 0 ≤ t → t ≤ t0' → ∀ v ∈ K', v ∈ c.enlargedRegion t := by
    intro t ht0 ht v hv
    have hb : ∀ D, c.depth D v ≤ M0 := hM0b v hv
    have key : ∀ a, a ≤ c.lengthOffset + 2 * M0 → t * a < 9 / 10 := by
      intro a ha
      have h1 : t * a ≤ t * (c.lengthOffset + 2 * M0) := mul_le_mul_of_nonneg_left ha ht0
      have h2 : t * (c.lengthOffset + 2 * M0) ≤ t0' * (c.lengthOffset + 2 * M0) := mul_le_mul_of_nonneg_right ht hAM.le
      linarith
    refine ⟨hK'M hv, fun D => ⟨key _ (by linarith [hb D]), fun j _ => key _ (by linarith [hb D, hb (neighborFace D j)])⟩⟩
  have hF : ∀ z ∈ Icc 0 t0' ×ˢ K', IsSmoothNear (fun z : ℝ × ComplexTwoSpace => c.potential z.1 z.2) z := fun z hz =>
    hpot z.1 hz.1.1 z.2 (hreg z.1 hz.1.1 hz.1.2 z.2 hz.2)
  obtain ⟨c0, hc0, hc0b⟩ := exists_pos_complexSecondDeriv_coercive_of_isCompact (c.potential 0 ∘ realFourSpaceToComplexPair) K' hK'c
    (fun y hy => isSmoothNear_fixed_fst_comp_realFourSpaceToComplexPair (F := fun z : ℝ × ComplexTwoSpace => c.potential z.1 z.2) (t := 0) (hF (0, y) ⟨⟨le_rfl, ht0'.le⟩, hy⟩))
    (fun y hy => hpos0 y (hK'M hy))
  have hfd : ∀ D, ∀ v ∈ K', IsSmoothNear (fun v => Real.log (c.lengthOffset + c.depth D v)) v := fun D v hv =>
    isSmoothNear_log_lengthOffset_add_depth c D hA hMp (hlam D) v (hK'M hv)
  have hM1e : ∀ D, ∃ M, 0 ≤ M ∧ ∀ v ∈ K', ‖fderiv ℝ (fun v => Real.log (c.lengthOffset + c.depth D v)) v‖ ≤ M :=
    fun D => exists_norm_fderiv_le_of_isCompact _ K' hK'c (hfd D)
  choose M1 hM1 hM1b using hM1e
  set M1s := ∑ D, M1 D with hM1s
  have hM1s0 : 0 ≤ M1s := Finset.sum_nonneg fun D _ => hM1 D
  have hM1le : ∀ D, M1 D ≤ M1s := fun D => Finset.single_le_sum (fun D _ => hM1 D) (Finset.mem_univ D)
  set N := ‖(realFourSpaceToComplexPairCLM : RealFourSpace →L[ℝ] ComplexTwoSpace)‖ with hN
  have hN0 : 0 ≤ N := norm_nonneg _
  set m := min δ (1 / (10 ^ 5 * (M1s + 1))) with hm
  have hm0 : 0 < m := lt_min hδ (by positivity)
  set ρ := m / (N + 1) with hρdef
  have hρ : 0 < ρ := by positivity
  have hρN : ρ * N ≤ m := by
    rw [hρdef, div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    nlinarith
  have hρδ : ∀ x ∈ ball (0 : RealFourSpace) 1, ∀ u ∈ K, u + ρ • realFourSpaceToComplexPair x ∈ K' := by
    intro x hx u hu
    apply mem_cthickening_of_dist_le _ u δ K hu
    have hx' : ‖x‖ < 1 := by simpa using hx
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hρ.le, ← realFourSpaceToComplexPairCLM_apply]
    calc ρ * ‖realFourSpaceToComplexPairCLM x‖ ≤ ρ * (N * ‖x‖) := mul_le_mul_of_nonneg_left (realFourSpaceToComplexPairCLM.le_opNorm x) hρ.le
      _ ≤ ρ * N := mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hN0 hx'.le) hρ.le
      _ ≤ m := hρN
      _ ≤ δ := min_le_left _ _
  set ℓ0 := logAbsDetFDeriv (rescaledChart 0 ρ) 0 with hℓ0
  have hℓ : ∀ u p, logAbsDetFDeriv (rescaledChart u ρ) p = ℓ0 := fun u p => by simp only [hℓ0, logAbsDetFDeriv, fderiv_rescaledChart]
  obtain ⟨CB, CD, hCD0, hB⟩ := exists_iteratedFDeriv_bounds_rescaled_time (fun z : ℝ × ComplexTwoSpace => c.potential z.1 z.2) K K' t0' ρ ℓ0 (max R 0) hKR
    (le_max_right _ _) ht0'.le hK'c hρδ hF
  have hCLe : ∀ D, ∃ CL : ℝ, ∀ u ∈ K, ∀ x ∈ ball (0 : RealFourSpace) 1,
      IsSmoothNear (fun y => Real.log (c.lengthOffset + c.depth D (u + ρ • realFourSpaceToComplexPair y))) x ∧
      ∀ j ≤ 12, ‖iteratedFDeriv ℝ j (fun y => Real.log (c.lengthOffset + c.depth D (u + ρ • realFourSpaceToComplexPair y)) -
        Real.log (c.lengthOffset + c.depth D u)) x‖ ≤ CL := fun D =>
    exists_iteratedFDeriv_sub_bound_rescaled (fun v => Real.log (c.lengthOffset + c.depth D v)) K K' ρ (max R 0) hKR (le_max_right _ _) hK'c hρδ (hfd D)
  choose CL hCL using hCLe
  set CLs := ∑ D, |CL D| with hCLs
  have hCLle : ∀ D, CL D ≤ CLs := fun D => (le_abs_self _).trans
    (Finset.single_le_sum (f := fun D => |CL D|) (fun D _ => abs_nonneg _) (Finset.mem_univ D))
  have hρc : 0 < ρ ^ 2 * c0 := by positivity
  set t0 := min t0' (ρ ^ 2 * c0 / (2 * (CD + 1))) with ht0def
  have ht0 : 0 < t0 := lt_min ht0' (by positivity)
  set C := max (max 1 CB) (max CLs (2 / (ρ ^ 2 * c0))) with hCdef
  have hC1 : 1 ≤ C := le_max_of_le_left (le_max_left _ _)
  have hCB : CB ≤ C := le_max_of_le_left (le_max_right _ _)
  have hCL' : CLs ≤ C := le_max_of_le_right (le_max_left _ _)
  have hCinv : C⁻¹ ≤ ρ ^ 2 * c0 / 2 := by
    have h1 : 2 / (ρ ^ 2 * c0) ≤ C := le_max_of_le_right (le_max_right _ _)
    have h2 : 0 < 2 / (ρ ^ 2 * c0) := by positivity
    calc C⁻¹ ≤ (2 / (ρ ^ 2 * c0))⁻¹ := inv_anti₀ h2 h1
      _ = ρ ^ 2 * c0 / 2 := by rw [inv_div]
  refine ⟨C, hC1, ?_⟩
  have hb1 : ∀ᶠ L in atTop, M0 ≤ 2 * errorZoneDepth L ∧ 0 < errorZoneDepth L := by
    have h1 := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 24)).eventually_ge_atTop (M0 / 2 + 1)
    filter_upwards [h1, eventually_gt_atTop 0] with L hL hL0
    have hp : 0 < L ^ (1 / 24 : ℝ) := Real.rpow_pos_of_pos hL0 _
    exact ⟨by unfold errorZoneDepth; linarith, hp⟩
  have htL : ∀ᶠ L in atTop, 0 ≤ scaleParameter c L ∧ scaleParameter c L ≤ t0 := by
    filter_upwards [eventually_ge_atTop t0⁻¹] with L hL
    have ht0i : 0 < t0⁻¹ := inv_pos.2 ht0
    have hpos : 0 < 2 * L + 2 * c.lengthOffset := by linarith
    refine ⟨by unfold scaleParameter; positivity, ?_⟩
    unfold scaleParameter
    exact inv_le_of_inv_le₀ ht0 (by linarith)
  filter_upwards [hb1, htL] with L hL1 hL2
  intro u hu hS
  have huK : u ∈ K := ⟨hu, hS⟩
  set t := scaleParameter c L with htdef
  have ht : t ∈ Icc 0 t0' := ⟨hL2.1, hL2.2.trans (min_le_left _ _)⟩
  have hmem : ∀ x ∈ ball (0 : RealFourSpace) 1, rescaledChart u ρ (realFourSpaceToComplexPair x) ∈ K' := fun x hx => by
    rw [rescaledChart_eq_add_smul]; exact hρδ x hx u huK
  have epb : ∀ s, volumeFormPullback (c.potential s) (rescaledChart u ρ) ∘ realFourSpaceToComplexPair = fun y => c.potential s (u + ρ • realFourSpaceToComplexPair y) + ℓ0 := by
    intro s; funext y
    show c.potential s (rescaledChart u ρ (realFourSpaceToComplexPair y)) + logAbsDetFDeriv (rescaledChart u ρ) (realFourSpaceToComplexPair y) = _
    rw [hℓ, rescaledChart_eq_add_smul]
  refine ⟨rescaledChart u ρ, isControlledHolomorphicChart_rescaledChart_of_bounds c L u ρ C hρ.ne' hC1 hL1.2 (fun x hx => hreg t ht.1 ht.2 _ (hmem x hx))
    (fun x hx D => (hM0b _ (hmem x hx) D).trans hL1.1)
    (fun x hx => isSmoothNear_fixed_fst (F := fun z : ℝ × ComplexTwoSpace => c.potential z.1 z.2) (hF (t, _) ⟨ht, hmem x hx⟩))
    ?_ ?_ ?_ ?_⟩
  · intro x hx
    obtain ⟨h1, h2, -⟩ := hB t ht u huK x hx
    rw [epb]
    exact ⟨h1, fun j hj => (h2 j hj).trans hCB⟩
  · intro x hx
    have hx' := hmem x hx
    have h0 := complexSecondDeriv_pullbackPotential_rescaledChart_coercive u hρ.ne' (c.potential 0) x
      (isSmoothNear_fixed_fst (F := fun z : ℝ × ComplexTwoSpace => c.potential z.1 z.2) (hF (0, _) ⟨⟨le_rfl, ht0'.le⟩, hx'⟩)) c0 (hc0b _ hx')
    have hBt := hB t ht u huK x hx
    have hB0 := hB 0 ⟨le_rfl, ht0'.le⟩ u huK x hx
    have hd : ‖iteratedFDeriv ℝ 2 (fun y => (volumeFormPullback (c.potential t) (rescaledChart u ρ) ∘ realFourSpaceToComplexPair) y -
        (volumeFormPullback (c.potential 0) (rescaledChart u ρ) ∘ realFourSpaceToComplexPair) y) x‖ ≤ CD * t := by
      have e : (fun y => (volumeFormPullback (c.potential t) (rescaledChart u ρ) ∘ realFourSpaceToComplexPair) y - (volumeFormPullback (c.potential 0) (rescaledChart u ρ) ∘ realFourSpaceToComplexPair) y) =
          fun y => c.potential t (u + ρ • realFourSpaceToComplexPair y) - c.potential 0 (u + ρ • realFourSpaceToComplexPair y) := by
        funext y; rw [epb, epb]; ring
      rw [e]; exact hBt.2.2
    have hts : IsSmoothNear (volumeFormPullback (c.potential t) (rescaledChart u ρ) ∘ realFourSpaceToComplexPair) x := by rw [epb]; exact hBt.1
    have h0s : IsSmoothNear (volumeFormPullback (c.potential 0) (rescaledChart u ρ) ∘ realFourSpaceToComplexPair) x := by rw [epb]; exact hB0.1
    have hp := complexSecondDeriv_coercive_of_iteratedFDeriv_sub_le h0s hts h0 hd
    have hCDt : CD * t ≤ ρ ^ 2 * c0 / 2 := by
      have h1 : t ≤ ρ ^ 2 * c0 / (2 * (CD + 1)) := hL2.2.trans (min_le_right _ _)
      have h2 : CD * t ≤ (CD + 1) * t := by nlinarith [ht.1]
      have h3 : (CD + 1) * t ≤ (CD + 1) * (ρ ^ 2 * c0 / (2 * (CD + 1))) :=
        mul_le_mul_of_nonneg_left h1 (by linarith)
      have h4 : (CD + 1) * (ρ ^ 2 * c0 / (2 * (CD + 1))) = ρ ^ 2 * c0 / 2 := by
        field_simp
      linarith
    intro v
    have := hp v
    have hv := sq_nonneg ‖v‖
    have h5 : C⁻¹ ≤ ρ ^ 2 * c0 - CD * t := by linarith
    nlinarith
  · intro D x hx
    obtain ⟨h1, h2⟩ := hCL D u huK x hx
    have e : logDepth c D ∘ realMapOfComplexPairMap (rescaledChart u ρ) = fun y => Real.log (c.lengthOffset + c.depth D (u + ρ • realFourSpaceToComplexPair y)) := by
      funext y
      simp only [Function.comp, logDepth, realMapOfComplexPairMap, realFourSpaceToComplexPair_complexPairToRealFourSpace, rescaledChart_eq_add_smul]
    have e2 : (fun y => logDepth c D (realMapOfComplexPairMap (rescaledChart u ρ) y) - logDepth c D (complexPairToRealFourSpace u)) =
        fun y => Real.log (c.lengthOffset + c.depth D (u + ρ • realFourSpaceToComplexPair y)) - Real.log (c.lengthOffset + c.depth D u) := by
      funext y
      simp only [Function.comp, logDepth, realMapOfComplexPairMap, realFourSpaceToComplexPair_complexPairToRealFourSpace, rescaledChart_eq_add_smul]
    refine ⟨by rw [e]; exact h1, ?_, fun j hj => by rw [e2]; exact (h2 j hj).trans ((hCLle D).trans hCL')⟩
    rw [e]
    have hp : u + ρ • realFourSpaceToComplexPair x ∈ K' := hρδ x hx u huK
    have hdf : DifferentiableAt ℝ (fun v => Real.log (c.lengthOffset + c.depth D v)) (u + ρ • realFourSpaceToComplexPair x) :=
      ((hfd D _ hp).self_of_nhds).differentiableAt (by simp)
    have hh : HasFDerivAt (fun y : RealFourSpace => u + ρ • realFourSpaceToComplexPair y) (ρ • realFourSpaceToComplexPairCLM) x := by
      have : (fun y : RealFourSpace => u + ρ • realFourSpaceToComplexPair y) = fun y => u + ρ • realFourSpaceToComplexPairCLM y := funext fun y => by rw [realFourSpaceToComplexPairCLM_apply]
      rw [this]
      exact (realFourSpaceToComplexPairCLM.hasFDerivAt.const_smul ρ).const_add u
    have hcomp := hdf.hasFDerivAt.comp x hh
    rw [show (fun y => Real.log (c.lengthOffset + c.depth D (u + ρ • realFourSpaceToComplexPair y))) =
      (fun v => Real.log (c.lengthOffset + c.depth D v)) ∘ (fun y : RealFourSpace => u + ρ • realFourSpaceToComplexPair y) from rfl, hcomp.fderiv]
    calc ‖(fderiv ℝ (fun v => Real.log (c.lengthOffset + c.depth D v)) (u + ρ • realFourSpaceToComplexPair x)).comp (ρ • realFourSpaceToComplexPairCLM)‖
        ≤ ‖fderiv ℝ (fun v => Real.log (c.lengthOffset + c.depth D v)) (u + ρ • realFourSpaceToComplexPair x)‖ * ‖ρ • realFourSpaceToComplexPairCLM‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ M1s * (ρ * N) := by
          rw [norm_smul, Real.norm_of_nonneg hρ.le]
          exact mul_le_mul ((hM1b D _ hp).trans (hM1le D)) le_rfl (by positivity) hM1s0
      _ ≤ M1s * m := mul_le_mul_of_nonneg_left hρN hM1s0
      _ ≤ M1s * (1 / (10 ^ 5 * (M1s + 1))) := mul_le_mul_of_nonneg_left (min_le_right _ _) hM1s0
      _ ≤ 1 / 10 ^ 5 := by
          rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
  · calc (1 : ℝ) = ∏ D : TubeFace, (1 : ℝ) := by simp
      _ ≤ ∏ D, (c.lengthOffset + c.depth D u) := Finset.prod_le_prod (fun _ _ => zero_le_one)
          (fun D _ => by linarith [(hlam D u hu).2])

end MonopoleEquations.RescaledHolomorphicChart
