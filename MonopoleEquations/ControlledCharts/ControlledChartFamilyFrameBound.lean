import MonopoleEquations.ControlledCharts.UniformDerivativeBounds
open scoped ContDiff Topology Real RealInnerProductSpace
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations
namespace ControlledHolomorphicCharts
open BubbleGluing

theorem exists_uniform_frameBoundedOn_of_chart_family [hU : Fact UniformDerivBoundsClosedUnderAlgebra] [hO : Fact UniformBoundsInvLogDetInvSqrt] [hF : Fact FrameBoundsOfUniformBounds] [hN : Fact NearPotentialFrameBounds]
    [hLv : Fact ComplexSecondDerivCalculus] [hFo : Fact FrameOfMetricCalculus] [hLj : Fact LogAbsDetFDerivPullbackProperties]
    (c : ConstantChoice) (C : ℝ) (hC : 1 ≤ C) {ι : Type} (L : ι → ℝ) (u : ι → ComplexTwoSpace) (Φ : ι → ComplexTwoSpace → ComplexTwoSpace) (ε : ι → ℝ)
    (hε0 : ∀ i, 0 ≤ ε i) (hε : ∀ i, ε i ≤ 1 / (2 * C))
    (hch : ∀ i, IsControlledHolomorphicChart c (L i) (u i) (Φ i) C (ε i))
    (hR : ∀ i, ∀ x ∈ ball (0 : RealFourSpace) 1, pullbackGluedMetricOperator c (L i) (Φ i) x ∈ posDefComplexLinearOperators ∧ (pullbackGluedStructureMap c (L i) (Φ i) x).IsInvertible) :
    ∃ C', 1 ≤ C' ∧ ∀ i, (frameOfMetric (pullbackGluedStructureMap c (L i) (Φ i)) (pullbackGluedMetricOperator c (L i) (Φ i))).IsSmoothOn (ball 0 1) ∧
      FrameBoundedOn (frameOfMetric (pullbackGluedStructureMap c (L i) (Φ i)) (pullbackGluedMetricOperator c (L i) (Φ i))) (ball 0 1) 12 C' ∧
      IteratedFDerivBoundedOn (c.gluedLogVolume (L i) ∘ realMapOfComplexPairMap (Φ i)) (ball 0 1) 12 C' ∧
      (frameOfMetric (pullbackGluedStructureMap c (L i) (Φ i)) (pullbackGluedMetricOperator c (L i) (Φ i))).IsApproxParallelComplexStructureAt (c.gluedLogVolume (L i) ∘ realMapOfComplexPairMap (Φ i)) (C' * ε i) 0 := by
  set S : ι → Set RealFourSpace := fun _ => ball (0 : RealFourSpace) 1 with hS
  set U : ι → RealFourSpace → ℝ := fun i => volumeFormPullback (c.potential (scaleParameter c (L i))) (Φ i) ∘ realFourSpaceToComplexPair with hUdef
  set θ : ι → RealFourSpace → (RealFourSpace →L[ℝ] RealFourSpace) := fun i => pullbackGluedStructureMap c (L i) (Φ i) with hθdef
  set Hh : ι → RealFourSpace → (RealFourSpace →L[ℝ] RealFourSpace) := fun i => pullbackGluedMetricOperator c (L i) (Φ i) with hHdef
  set f : ι → RealFourSpace → ℝ := fun i => c.gluedLogVolume (L i) ∘ realMapOfComplexPairMap (Φ i) with hfdef
  have hC0 : 0 < C := by linarith
  have h2C : 1 / (2 * C) ≤ 1 / 2 := by
    apply div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  have hε1 : ∀ i, ε i ≤ 1 := fun i => (hε i).trans (h2C.trans (by norm_num))
  have hn := fun i => pullback_near_potential_of_isControlledHolomorphicChart (hch i)
  have hUsm : ∀ i, ∀ x ∈ S i, IsSmoothNear (U i) x := fun i x hx => ((hch i).pullbackPotential_deriv_bounded x hx).1
  have hU16 : HasUniformDerivBounds 16 S (fun _ => 1) U := hasUniformDerivBounds_of_iteratedFDeriv_le 16 S _ U C (by linarith) hUsm
    (fun i x hx j hj => by simpa using ((hch i).pullbackPotential_deriv_bounded x hx).2 j hj)
  have hlevU : HasUniformDerivBounds 12 S (fun _ => 1) (fun i => complexSecondDeriv (U i)) :=
    hLv.out.hasUniformDerivBounds_complexSecondDeriv 12 S _ U (hasUniformDerivBounds_mono 16 14 S _ _ U hU16 (by norm_num) 1 zero_le_one (fun _ => by simp))
  have hUpos : ∀ i, ∀ x ∈ S i, ∀ v, C⁻¹ * ‖v‖ ^ 2 ≤ ⟪complexSecondDeriv (U i) x v, v⟫ :=
    fun i x hx v => (hch i).complexSecondDeriv_coercive x hx v
  have hlevH : ∀ i, ∀ x ∈ S i, complexSecondDeriv (U i) x ∈ posDefComplexLinearOperators := fun i x hx =>
    (hLj.out.mem_posDefComplexLinearOperators_iff (U i) x (hUsm i x hx)).1.1 fun v hv => by
      have := hUpos i x hx v
      have : 0 < C⁻¹ * ‖v‖ ^ 2 := mul_pos (inv_pos.2 hC0) (pow_pos (norm_pos_iff.2 hv) 2)
      linarith
  have hθ1 : HasUniformDerivBounds 12 S ε (fun i y => θ i y - 1) := hasUniformDerivBounds_of_iteratedFDeriv_le 12 S ε _ 1 zero_le_one
    (fun i x hx => isSmoothNear_sub_const (hn i x hx).1 1)
    (fun i x hx j hj => by simpa using ((hn i x hx).2.2.2 j hj).1)
  have hθ : HasUniformDerivBounds 12 S (fun _ => 1) θ := by
    have h1 := hasUniformDerivBounds_mono 12 12 S ε (fun _ => 1) _ hθ1 le_rfl 1 zero_le_one (fun i => by simpa using hε1 i)
    have h2 := hasUniformDerivBounds_const (ι := ι) 12 S (fun _ => (1 : RealFourSpace →L[ℝ] RealFourSpace)) 1
      (fun _ => ContinuousLinearMap.norm_id_le)
    exact hasUniformDerivBounds_congr 12 S _ _ θ (hasUniformDerivBounds_add 12 S _ _ _ h1 h2) (fun i x => by simp)
  have hθlow : ∀ i, ∀ x ∈ S i, ∀ v, 1 / (2 * C) * ‖v‖ ≤ ‖θ i x v‖ := by
    intro i x hx v
    have h0 := ((hn i x hx).2.2.2 0 (by norm_num)).1
    rw [norm_iteratedFDeriv_zero] at h0
    have := one_sub_mul_norm_le_norm_apply_of_norm_sub_one_le h0 v
    have : 1 / (2 * C) ≤ 1 - ε i := by linarith [hε i]
    nlinarith [norm_nonneg v]
  have hH1 : HasUniformDerivBounds 12 S ε (fun i y => Hh i y - complexSecondDeriv (U i) y) := hasUniformDerivBounds_of_iteratedFDeriv_le 12 S ε _ 1 zero_le_one
    (fun i x hx => isSmoothNear_sub (hn i x hx).2.1 (hLv.out.isSmoothNear_complexSecondDeriv (hUsm i x hx)))
    (fun i x hx j hj => by simpa using ((hn i x hx).2.2.2 j hj).2.1)
  have hH : HasUniformDerivBounds 12 S (fun _ => 1) Hh := by
    have h1 := hasUniformDerivBounds_mono 12 12 S ε (fun _ => 1) _ hH1 le_rfl 1 zero_le_one (fun i => by simpa using hε1 i)
    exact hasUniformDerivBounds_congr 12 S _ _ Hh (hasUniformDerivBounds_add 12 S _ _ _ h1 hlevU) (fun i x => by simp)
  have hHlow : ∀ i, ∀ x ∈ S i, Hh i x ∈ posDefOperators ∧ ∀ v, 1 / (2 * C) * ‖v‖ ^ 2 ≤ ⟪Hh i x v, v⟫ := by
    intro i x hx
    refine ⟨(hR i x hx).1.1, fun v => ?_⟩
    have h0 := ((hn i x hx).2.2.2 0 (by norm_num)).2.1
    rw [norm_iteratedFDeriv_zero] at h0
    have := sub_mul_norm_sq_le_inner_of_norm_sub_le h0 v (hUpos i x hx v)
    have : 1 / (2 * C) ≤ C⁻¹ - ε i := by
      have : C⁻¹ = 2 * (1 / (2 * C)) := by field_simp
      linarith [hε i]
    nlinarith [pow_two_nonneg ‖v‖]
  have N : NearPotentialFrameBounds := hN.out; unfold NearPotentialFrameBounds at N
  obtain ⟨-, -, ⟨CF, hCF, hFB⟩, hKV⟩ :=
    N (ι := ι) 12 S ε θ Hh (1 / (2 * C)) (by positivity) hθ hH hθlow hHlow
  have O : UniformBoundsInvLogDetInvSqrt := hO.out; unfold UniformBoundsInvLogDetInvSqrt at O
  obtain ⟨hisq, ⟨c2, hc2, hlow2⟩, -⟩ := (O (ι := ι) (E := RealFourSpace) 12 S 1 C⁻¹ (fun i => complexSecondDeriv (U i))
    (fun i => complexSecondDeriv (U i)) (inv_pos.2 hC0) hlevU).2 (fun i x hx => ⟨(hlevH i x hx).1, hUpos i x hx⟩)
  have Fr : FrameBoundsOfUniformBounds := hF.out; unfold FrameBoundsOfUniformBounds at Fr
  obtain ⟨-, -, hlogvol, -⟩ := (Fr (ι := ι) 12 S).1 (fun i => potentialFrame (U i)) c2 hc2 hisq hlow2
  have hf1 : HasUniformDerivBounds 12 S ε (fun i y => f i y - potentialLogVolume (U i) y) := hasUniformDerivBounds_of_iteratedFDeriv_le 12 S ε _ 1 zero_le_one
    (fun i x hx => isSmoothNear_sub (hn i x hx).2.2.1
      ((hLj.out.mem_posDefComplexLinearOperators_iff (U i) x (hUsm i x hx)).2 (hlevH i x hx)).2.2)
    (fun i x hx j hj => by simpa [hfdef] using ((hn i x hx).2.2.2 j hj).2.2)
  have hf : HasUniformDerivBounds 12 S (fun _ => 1) f := by
    have h1 := hasUniformDerivBounds_mono 12 12 S ε (fun _ => 1) _ hf1 le_rfl 1 zero_le_one (fun i => by simpa using hε1 i)
    have h2 := hasUniformDerivBounds_sub 12 S _ _ _ hlogvol (hasUniformDerivBounds_mono 16 12 S _ _ U hU16 (by norm_num) 1 zero_le_one
      (fun _ => by simp))
    exact hasUniformDerivBounds_congr 12 S _ _ f (hasUniformDerivBounds_add 12 S _ _ _ h1 h2) (fun i x => by simp only [potentialLogVolume]; ring)
  obtain ⟨Cf, hCf, hfB⟩ := (Fr (ι := ι) 12 S).2.1 f hf
  obtain ⟨CK, hCK, hK⟩ := hKV U f (fun _ => 0) (by norm_num) hUsm
    (hasUniformDerivBounds_mono 12 2 S _ _ _ hlevU (by norm_num) 1 zero_le_one (fun _ => by simp))
    (fun i x hx v => by
      have h := hUpos i x hx v
      have : 1 / (2 * C) ≤ C⁻¹ := by
        rw [one_div, mul_inv]; have := inv_pos.2 hC0; nlinarith
      nlinarith [pow_two_nonneg ‖v‖, real_inner_self_nonneg (x := v)])
    (hasUniformDerivBounds_mono 12 2 S _ _ _ hf (by norm_num) 1 zero_le_one (fun _ => by simp))
    (hasUniformDerivBounds_congr 2 S _ U _ (hasUniformDerivBounds_mono 16 2 S _ _ U hU16 (by norm_num) 1 zero_le_one (fun _ => by simp))
      (fun i x => by simp))
    (hasUniformDerivBounds_mono 12 2 S _ _ _ hθ1 (by norm_num) 1 zero_le_one (fun _ => by simp))
    (hasUniformDerivBounds_mono 12 2 S _ _ _ hH1 (by norm_num) 1 zero_le_one (fun _ => by simp))
    (hasUniformDerivBounds_congr 2 S _ _ _ (hasUniformDerivBounds_mono 12 2 S _ _ _ hf1 (by norm_num) 1 zero_le_one (fun _ => by simp))
      (fun i x => by simp [potentialLogVolume]))
  refine ⟨max (max CF Cf) (max CK 1), le_trans (le_max_right _ _) (le_max_right _ _), fun i => ?_⟩
  refine ⟨hFo.out.frameOfMetric_isSmoothOn isOpen_ball
      (fun x hx => ((hn i x hx).1).self_of_nhds.contDiffWithinAt)
      (fun x hx => ((hn i x hx).2.1).self_of_nhds.contDiffWithinAt)
      (fun x hx => ⟨(hR i x hx).2, (hR i x hx).1.1⟩), ?_, ?_, ?_⟩
  · exact (Fr (ι := ι) 12 S).2.2.1 _ _ CF _ (le_trans (le_max_left _ _) (le_max_left _ _)) (hFB i)
  · exact (Fr (ι := ι) 12 S).2.2.2.1 _ _ Cf _ (le_trans (le_max_right _ _) (le_max_left _ _)) (hfB i)
  · have h := hK i 0 (mem_ball_self one_pos)
    have hle : CK * ε i ≤ max (max CF Cf) (max CK 1) * ε i :=
      mul_le_mul_of_nonneg_right (le_trans (le_max_left _ _) (le_max_right _ _)) (hε0 i)
    exact ⟨h.1.trans hle, h.2.1.trans hle, h.2.2.trans hle⟩

end ControlledHolomorphicCharts
end MonopoleEquations
