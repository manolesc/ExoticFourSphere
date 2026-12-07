import MonopoleEquations.ControlledCharts.PullbackPotentialDerivBounds
open scoped ContDiff Topology Real RealInnerProductSpace
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.ScaledChartPotentialBounds
open MonopoleEquations MonopoleEquations.BubbleGluing

section
variable [Fact OrthogonalComplexStructureFacts] [Fact UniformDerivBoundsClosedUnderAlgebra] [Fact UniformDerivBoundsClosedUnderComp] [Fact UniformDerivBoundsSpecialFunctions] [Fact ProfileFunctionProperties] [Fact LogAbsDetFDerivPullbackProperties]
  {c : ConstantChoice} {K K1 : Set ℂ} {β T1 S1 Gmax Bmax : ℝ}

def basePotentialIncrement (c : ConstantChoice) (β : ℝ) (i : DeepPointIndex c K T1 S1) (x : RealFourSpace) : ℝ :=
  ∑ j, (regularizedLogSincProfile (i.time * (c.lengthOffset + c.neighbourDepth i.face j (i.point.2 + β * (realFourSpaceToComplexPair x).2))) - regularizedLogSincProfile (i.time * c.lengthOffset) +
    if cornerInTriangle i.face j then 0 else farInteractionTerm c.lengthOffset i.time (c.neighbourDepth i.face j (i.point.2 + β * (realFourSpaceToComplexPair x).2)))

theorem hasUniformDerivBounds_basePotentialIncrement (h : CompactBoundConstants c K K1 β T1 S1 Gmax Bmax) (k : ℕ) :
    HasUniformDerivBounds k (fun _ : DeepPointIndex c K T1 S1 => ball (0 : RealFourSpace) 2) (fun i => i.time) (fun i x => basePotentialIncrement c β i x) := by
  set SB := fun _ : DeepPointIndex c K T1 S1 => ball (0 : RealFourSpace) 2
  have hj : ∀ j : Fin 3, HasUniformDerivBounds k SB (fun i => i.time) (fun i x =>
      regularizedLogSincProfile (i.time * (c.lengthOffset + c.neighbourDepth i.face j (i.point.2 + β * (realFourSpaceToComplexPair x).2))) - regularizedLogSincProfile (i.time * c.lengthOffset) +
      if cornerInTriangle i.face j then 0 else farInteractionTerm c.lengthOffset i.time (c.neighbourDepth i.face j (i.point.2 + β * (realFourSpaceToComplexPair x).2))) := by
    intro j
    set g := fun (i : DeepPointIndex c K T1 S1) (x : RealFourSpace) => i.time * (c.lengthOffset + c.neighbourDepth i.face j (i.point.2 + β * (realFourSpaceToComplexPair x).2)) with hgdef
    set g' := fun (i : DeepPointIndex c K T1 S1) (_ : RealFourSpace) => i.time * c.lengthOffset with hg'def
    have hwt : ∃ C, 0 ≤ C ∧ ∀ i : DeepPointIndex c K T1 S1, (SB i).Nonempty → |i.time| * 1 ≤ C * 1 :=
      ⟨1, zero_le_one, fun i _ => by rw [abs_of_nonneg i.time_nonneg]; have := h.maxTime_le; have := i.time_le; linarith⟩
    have hg : HasUniformDerivBounds k SB 1 g := by
      have hc := hasUniformDerivBounds_const k SB 1 (fun _ : DeepPointIndex c K T1 S1 => c.lengthOffset) ⟨c.lengthOffset, fun i => by
        simp [abs_of_pos (by linarith [h.admissible.one_le_lengthOffset] : (0 : ℝ) < c.lengthOffset)]⟩ (fun _ => zero_le_one)
      have := hasUniformDerivBounds_smul k SB 1 _ (fun i => i.time) (hasUniformDerivBounds_add k SB 1 _ _ hc (hasUniformDerivBounds_neighbourDepth h k j))
      exact hasUniformDerivBounds_mono k SB _ 1 _ k SB this le_rfl (fun _ => subset_rfl) hwt
    have hm : ∀ i, MapsTo (g i) (SB i) (Icc 0 (1 / 100)) := fun i x hx =>
      h.time_mul_lengthOffset_add_neighbourDepth_bounds i j _ (h.add_mul_snd_mem_enlargedSet _ i.point_snd_mem x hx)
    have hg' : HasUniformDerivBounds k SB 1 g' := hasUniformDerivBounds_const k SB 1 (fun i => i.time * c.lengthOffset) ⟨1, fun i => by
      have := h.time_mul_lengthOffset_bounds i; rw [Real.norm_eq_abs, abs_of_nonneg this.1]; simp; linarith⟩ (fun _ => zero_le_one)
    have hm' : ∀ i, MapsTo (g' i) (SB i) (Icc 0 (1 / 100)) := fun i x _ => h.time_mul_lengthOffset_bounds i
    have hd : HasUniformDerivBounds k SB (fun i => i.time) (fun i x => g i x - g' i x) := by
      have h1 := hasUniformDerivBounds_smul k SB 1 _ (fun i => i.time) (hasUniformDerivBounds_neighbourDepth h k j)
      have h2 := hasUniformDerivBounds_mono k SB _ (fun i => i.time) _ k SB h1 le_rfl (fun _ => subset_rfl)
        ⟨1, zero_le_one, fun i _ => by rw [abs_of_nonneg i.time_nonneg]; simp⟩
      refine hasUniformDerivBounds_congr k SB _ _ _ h2 fun i x _ => Filter.Eventually.of_forall fun y => ?_
      simp only [hgdef, hg'def, smul_eq_mul]; ring
    have hrk : ∀ y ∈ Icc (0 : ℝ) (1 / 100), IsSmoothNear regularizedLogSincProfile y := fun y hy =>
      (Fact.out : ProfileFunctionProperties).regularizedProfile_isSmoothNear y ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have hkf : ∀ y ∈ Icc (0 : ℝ) (1 / 100), IsSmoothNear (fun s => logSincProfile (1 - s)) y := fun y hy =>
      isSmoothNear_comp (f := fun s : ℝ => 1 - s) (g := logSincProfile) (isSmoothNear_of_contDiff (contDiff_const.sub contDiff_id) y)
        ((Fact.out : ProfileFunctionProperties).profile_isSmoothNear _ ⟨by linarith [hy.2], by linarith [hy.1]⟩)
    have E1 := hasUniformDerivBounds_comp_sub_comp k SB (fun i => i.time) (Icc (0 : ℝ) (1 / 100)) regularizedLogSincProfile g g' isCompact_Icc hrk hg hm hg' hm' hd
    have E2 := hasUniformDerivBounds_comp_sub_comp k SB (fun i => i.time) (Icc (0 : ℝ) (1 / 100)) (fun s => logSincProfile (1 - s)) g g' isCompact_Icc
      hkf hg hm hg' hm' hd
    have E3 := hasUniformDerivBounds_smul k SB (fun i => i.time) _ (fun i : DeepPointIndex c K T1 S1 => if cornerInTriangle i.face j then (0 : ℝ) else 1) E2
    have E4' := hasUniformDerivBounds_mono k SB _ (fun i => i.time) _ k SB E3 le_rfl (fun _ => subset_rfl)
      ⟨1, zero_le_one, fun i _ => by
        have := i.time_nonneg
        split_ifs <;> simp [this]⟩
    refine hasUniformDerivBounds_congr k SB _ _ _ (hasUniformDerivBounds_add k SB _ _ _ E1 E4') fun i x _ => Filter.Eventually.of_forall fun y => ?_
    simp only [hgdef, hg'def, farInteractionTerm, smul_eq_mul]
    split_ifs <;> simp
  exact hasUniformDerivBounds_sum k SB (fun i => i.time) 3 _ (fun i => i.time_nonneg) hj

end
end MonopoleEquations.ScaledChartPotentialBounds
