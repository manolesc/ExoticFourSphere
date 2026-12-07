import MonopoleEquations.SectionSpacesAndFibreAlgebras.CoordinateScaleIntegralInnerProduct
open scoped Topology ContDiff RealInnerProductSpace Manifold
open MeasureTheory Set Filter
noncomputable section
namespace MonopoleEquations
namespace CoordinateScaleExistence

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X}
  {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] {κ : TransitionCocycle 𝒜 W}

theorem setIntegral_jetSqNormSum_le_four_pow_mul (K0 : CompactShrinking 𝒜) (u : κ.smoothSections) (k : ℕ) (a : Fin 𝒜.numCharts) :
    ∫ x in K0.compactPiece a, jetSqNormSum k (u.1 a) x ≤ 4 ^ k * integralJetNormSq (K0.compactPiece a) k (u.1 a) := by
  rw [integralJetNormSq, ← integral_const_mul]
  refine integral_mono_of_nonneg (Eventually.of_forall fun x => jetSqNormSum_nonneg _ _ _) ?_
    (Eventually.of_forall fun x => jetSqNormSum_le_four_pow_mul_jetNormSq _ _ _)
  exact (((continuousOn_jetNormSq (isOpen_chartTarget a) (contDiffOn_smoothSection u a) k).mono (K0.subset_chartTarget a)).integrableOn_compact
    (K0.isCompact a)).const_mul _

theorem integralJetNormSq_le_four_pow_mul_setIntegral (K0 : CompactShrinking 𝒜) (u : κ.smoothSections) (k : ℕ) (a : Fin 𝒜.numCharts) :
    integralJetNormSq (K0.compactPiece a) k (u.1 a) ≤ 4 ^ k * ∫ x in K0.compactPiece a, jetSqNormSum k (u.1 a) x := by
  rw [integralJetNormSq, ← integral_const_mul]
  refine integral_mono_of_nonneg (Eventually.of_forall fun x => zero_le_jetNormSq _ _ _) ?_
    (Eventually.of_forall fun x => jetNormSq_le_four_pow_mul_jetSqNormSum _ _ _)
  exact (((continuousOn_jetSqNormSum (isOpen_chartTarget a) (contDiffOn_smoothSection u a) k).mono (K0.subset_chartTarget a)).integrableOn_compact
    (K0.isCompact a)).const_mul _

theorem setIntegral_inner_self_le_integralJetNormSq (K0 : CompactShrinking 𝒜) (u : κ.smoothSections) (k : ℕ) (a : Fin 𝒜.numCharts) :
    ∫ x in K0.compactPiece a, ⟪u.1 a x, u.1 a x⟫ ≤ integralJetNormSq (K0.compactPiece a) k (u.1 a) := by
  rw [integralJetNormSq]
  refine integral_mono_of_nonneg (Eventually.of_forall fun x => real_inner_self_nonneg) ?_
    (Eventually.of_forall fun x => ?_)
  · exact ((continuousOn_jetNormSq (isOpen_chartTarget a) (contDiffOn_smoothSection u a) k).mono (K0.subset_chartTarget a)).integrableOn_compact (K0.isCompact a)
  · simp only
    rw [real_inner_self_eq_norm_sq]; exact norm_sq_le_jetNormSq _ _ _

theorem integralJetNormSq_zero_eq_setIntegral_inner (K0 : CompactShrinking 𝒜) (u : κ.smoothSections) (a : Fin 𝒜.numCharts) :
    integralJetNormSq (K0.compactPiece a) 0 (u.1 a) = ∫ x in K0.compactPiece a, ⟪u.1 a x, u.1 a x⟫ := by
  rw [integralJetNormSq]
  congr 1; funext x
  rw [jetNormSq_zero, real_inner_self_eq_norm_sq]

theorem exists_inner_self_le_and_jetNormSq_le [Fact IntegralOfCompatibleFamily] (hκ : κ.IsOrthogonalCocycle) (G : OrthonormalFrameMetric 𝒜) (K0 : CompactShrinking 𝒜) (σ : InnerProductScale κ.smoothSections)
    (hσ : ∀ k (u : κ.smoothSections), σ.innerForm k u u = (G.integral fun a x => ⟪u.1 a x, u.1 a x⟫) +
      if k = 0 then 0 else ∑ a, ∫ x in K0.compactPiece a, jetSqNormSum k (u.1 a) x) (k : ℕ) :
    ∃ A, 0 < A ∧ ∀ u : κ.smoothSections, σ.innerForm k u u ≤ A * K0.jetNormSq k u.1 ∧ K0.jetNormSq k u.1 ≤ A * σ.innerForm k u u := by
  obtain ⟨C0, hC0, hC0'⟩ := ((Fact.out : IntegralOfCompatibleFamily) X 𝒜 G).2.2.2 K0
  have hI : ∀ u : κ.smoothSections, _ := fun u => hC0' _ (isCompatible_inner hκ u u) (fun a => continuousOn_inner_smoothSection u u a)
    (fun a x _ => real_inner_self_nonneg)
  have hGnn : ∀ u : κ.smoothSections, 0 ≤ G.integral fun a x => ⟪u.1 a x, u.1 a x⟫ := fun u =>
    integral_nonneg fun p => real_inner_self_nonneg
  have hsq : ∀ u : κ.smoothSections, ∑ a, ∫ x in K0.compactPiece a, ⟪u.1 a x, u.1 a x⟫ ≤ K0.jetNormSq k u.1 := fun u =>
    Finset.sum_le_sum fun a _ => setIntegral_inner_self_le_integralJetNormSq K0 u k a
  by_cases hk : k = 0
  · subst hk
    refine ⟨C0, hC0, fun u => ?_⟩
    have hcn : K0.jetNormSq 0 u.1 = ∑ a, ∫ x in K0.compactPiece a, ⟪u.1 a x, u.1 a x⟫ :=
      Finset.sum_congr rfl fun a _ => integralJetNormSq_zero_eq_setIntegral_inner K0 u a
    rw [hσ, if_pos rfl, add_zero, hcn]
    exact hI u
  · refine ⟨C0 + 4 ^ k, by positivity, fun u => ?_⟩
    rw [hσ, if_neg hk]
    have hH : ∑ a, ∫ x in K0.compactPiece a, jetSqNormSum k (u.1 a) x ≤ 4 ^ k * K0.jetNormSq k u.1 := by
      rw [CompactShrinking.jetNormSq, Finset.mul_sum]
      exact Finset.sum_le_sum fun a _ => setIntegral_jetSqNormSum_le_four_pow_mul K0 u k a
    have hH' : K0.jetNormSq k u.1 ≤ 4 ^ k * ∑ a, ∫ x in K0.compactPiece a, jetSqNormSum k (u.1 a) x := by
      rw [CompactShrinking.jetNormSq, Finset.mul_sum]
      exact Finset.sum_le_sum fun a _ => integralJetNormSq_le_four_pow_mul_setIntegral K0 u k a
    have hHnn : 0 ≤ ∑ a, ∫ x in K0.compactPiece a, jetSqNormSum k (u.1 a) x :=
      Finset.sum_nonneg fun a _ => integral_nonneg fun x => jetSqNormSum_nonneg _ _ _
    have h1 := (hI u).1
    have h2 := hsq u
    have hcn := compactShrinking_jetNormSq_nonneg K0 k u.1
    have hG := hGnn u
    have h4 : (0 : ℝ) < 4 ^ k := by positivity
    constructor
    · nlinarith
    · nlinarith

theorem isEquivalentToCoordinateNorm_of_inner_eq [Fact IntegralOfCompatibleFamily] [Fact ChartJetNormBound] (hκ : κ.IsOrthogonalCocycle) (G : OrthonormalFrameMetric 𝒜) (K0 : CompactShrinking 𝒜)
    (σ : InnerProductScale κ.smoothSections)
    (hσ : ∀ k (u : κ.smoothSections), σ.innerForm k u u = (G.integral fun a x => ⟪u.1 a x, u.1 a x⟫) +
      if k = 0 then 0 else ∑ a, ∫ x in K0.compactPiece a, jetSqNormSum k (u.1 a) x) : IsEquivalentToCoordinateNorm σ := by
  intro K k
  obtain ⟨A, hA, hA'⟩ := exists_inner_self_le_and_jetNormSq_le hκ G K0 σ hσ k
  obtain ⟨D1, hD1, hD1'⟩ := exists_compactShrinking_jetNormSq_le_mul hκ K K0 k
  obtain ⟨D2, hD2, hD2'⟩ := exists_compactShrinking_jetNormSq_le_mul hκ K0 K k
  refine ⟨A * D1 + A * D2 + 1, by positivity, fun u => ?_⟩
  have hip0 : 0 ≤ σ.innerForm k u u := (σ.inner_zero_self_nonneg u).trans (σ.inner_zero_le k u)
  have hcn := compactShrinking_jetNormSq_nonneg K k u.1
  have hcn0 := compactShrinking_jetNormSq_nonneg K0 k u.1
  obtain ⟨h1, h2⟩ := hA' u
  have h3 := hD1' u
  have h4 := hD2' u
  constructor
  · have : A * K0.jetNormSq k u.1 ≤ A * (D1 * K.jetNormSq k u.1) := mul_le_mul_of_nonneg_left h3 hA.le
    nlinarith [mul_nonneg (mul_nonneg hA.le hD2) hcn]
  · have : D2 * K0.jetNormSq k u.1 ≤ D2 * (A * σ.innerForm k u u) := mul_le_mul_of_nonneg_left h2 hD2
    nlinarith [mul_nonneg (mul_nonneg hA.le hD1) hip0]

end CoordinateScaleExistence
end MonopoleEquations
