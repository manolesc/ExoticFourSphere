import MonopoleEquations.NeckSplicingLimits.SplicePieces
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace BubbleSplicingSum
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [T2Space X] [CompactSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}

theorem isApproximateKernelElement_sum_splicePieces [Fact IntegralPropertiesHold] [Fact HasSmoothSectionCalculus] [Fact DeformationOperatorGlobalProperties] (hP : P.IsQuaternionicUnitary) {B : LiftedPrincipalBundle P 𝒜}
    (p : ThickeningChoice 𝒜 r s V) (M : CompatibleMetric B) (c : Configuration 𝒜 r s V) (hc : M.IsSmoothConfiguration c) {I : Type} [Fintype I] (ε : ℝ)
    (ϖr : ThickenedDeformationTargetSpace 𝒜 r s V p.numWords) (σ : I → 𝒜.LocalFamily (DeformationTargetFiber r s V)) (hr : p.IsApproximateKernelElement M c ε ϖr)
    (hb : ∀ v, p.IsApproximateKernelElement M c ε ((σ v, 0, 0) : ThickenedDeformationTargetSpace 𝒜 r s V p.numWords))
    (hs : ∀ a, ∀ x ∈ 𝒜.chartTarget a, ∃ k₀, ∀ k, k ≠ k₀ → (splicePieces ϖr σ k).1 a =ᶠ[𝓝 x] 0) :
    p.IsApproximateKernelElement M c ((Fintype.card I + 1) * ε) (∑ k, splicePieces ϖr σ k) := by
  have D := (Fact.out (p := DeformationOperatorGlobalProperties)) r s V X P 𝒜 B M hP
  have hWp : B.positiveFieldCocycle.IsOrthogonalCocycle := D.1
  have hDm := (D.2.2.2.2.2.2.2.2 c.potential hc.isConnection).2.2.2.1
  have CA := (Fact.out (p := HasSmoothSectionCalculus)) M.frameGeometry B.positiveFieldCocycle B.positiveFieldCocycle
  refine ⟨?_, fun u hu => ?_⟩
  · rw [Prod.fst_sum]
    refine Submodule.sum_mem _ fun k _ => ?_
    cases k with
    | none => exact hr.1
    | some v => exact (hb v).1
  · have hcf : ∀ v, 𝒜.IsContinuous fun a x => ⟪p.thickenedAdjointOperator M c ((σ v, 0, 0) : ThickenedDeformationTargetSpace 𝒜 r s V p.numWords) a x, u a x⟫ := by
      intro v
      have := (CA.isSmooth_inner hWp (hDm (σ v) (hb v).1.1) hu.1).1
      simpa only [thickenedAdjointOperator_mk_zero_zero] using this
    have hsplit := integral_eq_of_eqOn_add_sum M.frameGeometry (fun a x => ⟪p.thickenedAdjointOperator M c ϖr a x, u a x⟫)
      (fun v a x => ⟪p.thickenedAdjointOperator M c ((σ v, 0, 0) : ThickenedDeformationTargetSpace 𝒜 r s V p.numWords) a x, u a x⟫) hcf
      (fun a x => ⟪p.thickenedAdjointOperator M c (∑ k, splicePieces ϖr σ k) a x, u a x⟫) (by
        intro a x hx
        obtain ⟨k₀, hk⟩ := hs a x hx
        simp only
        rw [thickenedAdjointOperator_sum_splicePieces p M c ϖr σ a x k₀ hk, Fintype.sum_option, inner_add_left, sum_inner]
        rfl)
    change |M.l2Inner (p.thickenedAdjointOperator M c (∑ k, splicePieces ϖr σ k)) u| ≤ |M.l2Inner (p.thickenedAdjointOperator M c ϖr) u| +
      ∑ v, |M.l2Inner (p.thickenedAdjointOperator M c ((σ v, 0, 0) : ThickenedDeformationTargetSpace 𝒜 r s V p.numWords)) u| at hsplit
    have h0 : 0 ≤ ε ^ 2 * M.l2OneNormSq c.potential u := (sq_nonneg _).trans (hr.2 u hu)
    have hq : ∀ w : ThickenedDeformationTargetSpace 𝒜 r s V p.numWords, p.IsApproximateKernelElement M c ε w →
        |M.l2Inner (p.thickenedAdjointOperator M c w) u| ≤ √(ε ^ 2 * M.l2OneNormSq c.potential u) := fun w hw => Real.abs_le_sqrt (hw.2 u hu)
    have htot : |M.l2Inner (p.thickenedAdjointOperator M c (∑ k, splicePieces ϖr σ k)) u| ≤
        (Fintype.card I + 1) * √(ε ^ 2 * M.l2OneNormSq c.potential u) := by
      refine hsplit.trans ?_
      have := Finset.sum_le_sum (s := Finset.univ) fun v _ => hq _ (hb v)
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
      linarith [hq _ hr]
    have hq2 : √(ε ^ 2 * M.l2OneNormSq c.potential u) ^ 2 = ε ^ 2 * M.l2OneNormSq c.potential u := Real.sq_sqrt h0
    calc M.l2Inner (p.thickenedAdjointOperator M c (∑ k, splicePieces ϖr σ k)) u ^ 2
        = |M.l2Inner (p.thickenedAdjointOperator M c (∑ k, splicePieces ϖr σ k)) u| ^ 2 := (sq_abs _).symm
      _ ≤ ((Fintype.card I + 1) * √(ε ^ 2 * M.l2OneNormSq c.potential u)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) htot 2
      _ = ((Fintype.card I + 1) * ε) ^ 2 * M.l2OneNormSq c.potential u := by rw [mul_pow, hq2]; ring

theorem blockInner_sum_splicePieces [Fact IntegralPropertiesHold] [Fact HasSmoothSectionCalculus] [Fact DeformationOperatorGlobalProperties] (hP : P.IsQuaternionicUnitary) {B : LiftedPrincipalBundle P 𝒜} (M : CompatibleMetric B)
    {N : ℕ} {I : Type} [Fintype I] (ϖa ϖb : ThickenedDeformationTargetSpace 𝒜 r s V N) (σa σb : I → 𝒜.LocalFamily (DeformationTargetFiber r s V))
    (ha : ∀ k, (splicePieces ϖa σa k).1 ∈ B.negativeFieldCocycle.smoothSections) (hb : ∀ k, (splicePieces ϖb σb k).1 ∈ B.negativeFieldCocycle.smoothSections)
    (hs : ∀ a, ∀ x ∈ 𝒜.chartTarget a, ∃ k₀, ∀ k, k ≠ k₀ → (splicePieces ϖa σa k).1 a x = 0 ∧ (splicePieces ϖb σb k).1 a x = 0) :
    M.spinorBlockInner (∑ k, splicePieces ϖa σa k) (∑ k, splicePieces ϖb σb k) =
        M.spinorBlockInner ϖa ϖb + ∑ v, M.spinorBlockInner ((σa v, 0, 0) : ThickenedDeformationTargetSpace 𝒜 r s V N) (σb v, 0, 0) ∧
      M.formBlockInner (∑ k, splicePieces ϖa σa k) (∑ k, splicePieces ϖb σb k) =
        M.formBlockInner ϖa ϖb + ∑ v, M.formBlockInner ((σa v, 0, 0) : ThickenedDeformationTargetSpace 𝒜 r s V N) (σb v, 0, 0) := by
  have D := (Fact.out (p := DeformationOperatorGlobalProperties)) r s V X P 𝒜 B M hP
  have hV : B.negativeFieldCocycle.IsOrthogonalCocycle := D.2.1
  have hs' : ∀ a, ∀ x ∈ 𝒜.chartTarget a, ∃ k₀, ∀ k, k ≠ k₀ →
      ((splicePieces ϖa σa k).1 a x).fst = 0 ∧ ((splicePieces ϖb σb k).1 a x).fst = 0 ∧
      ((splicePieces ϖa σa k).1 a x).snd = 0 ∧ ((splicePieces ϖb σb k).1 a x).snd = 0 := by
    intro a x hx
    obtain ⟨k₀, hk⟩ := hs a x hx
    exact ⟨k₀, fun k hkk => by simp [(hk k hkk).1, (hk k hkk).2]⟩
  have I1 := integral_inner_sum_eq_sum_of_disjoint_support M.frameGeometry (fun k a x => ((splicePieces ϖa σa k).1 a x).fst)
    (fun k a x => ((splicePieces ϖb σb k).1 a x).fst) (fun k => isContinuous_inner_fst_of_isSmoothSection M.frameGeometry hV (ha k).1 (hb k).1)
    (fun a x hx => let ⟨k₀, hk⟩ := hs' a x hx; ⟨k₀, fun k hkk => ⟨(hk k hkk).1, (hk k hkk).2.1⟩⟩)
  have I2 := integral_inner_sum_eq_sum_of_disjoint_support M.frameGeometry (fun k a x => ((splicePieces ϖa σa k).1 a x).snd)
    (fun k a x => ((splicePieces ϖb σb k).1 a x).snd) (fun k => isContinuous_inner_snd_of_isSmoothSection M.frameGeometry hV (ha k).1 (hb k).1)
    (fun a x hx => let ⟨k₀, hk⟩ := hs' a x hx; ⟨k₀, fun k hkk => ⟨(hk k hkk).2.2.1, (hk k hkk).2.2.2⟩⟩)
  have e1 : ∀ (ϖ : ThickenedDeformationTargetSpace 𝒜 r s V N) (σ : I → 𝒜.LocalFamily (DeformationTargetFiber r s V)) a x,
      (∑ k, splicePieces ϖ σ k).1 a x = ∑ k, (splicePieces ϖ σ k).1 a x := by
    intro ϖ σ a x; simp [Prod.fst_sum, Finset.sum_apply]
  have e2 : ∀ (ϖ : ThickenedDeformationTargetSpace 𝒜 r s V N) (σ : I → 𝒜.LocalFamily (DeformationTargetFiber r s V)), (∑ k, splicePieces ϖ σ k).2 = ϖ.2 := by
    intro ϖ σ; rw [Prod.snd_sum, Fintype.sum_option]; simp [splicePieces]
  constructor
  · simp only [CompatibleMetric.spinorBlockInner, CompatibleMetric.l2Inner, e1, fst_sum, e2]
    rw [I1, Fintype.sum_option]
    simp [splicePieces]
    ring
  · simp only [CompatibleMetric.formBlockInner, CompatibleMetric.l2Inner, e1, snd_sum, e2]
    rw [I2, Fintype.sum_option]
    simp [splicePieces]
    ring

end BubbleSplicingSum
end MonopoleEquations
