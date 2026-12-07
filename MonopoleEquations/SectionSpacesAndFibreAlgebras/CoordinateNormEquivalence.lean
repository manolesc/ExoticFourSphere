import MonopoleEquations.SectionSpacesAndFibreAlgebras.CoordinateScaleNormEquivalence

open scoped Topology ContDiff RealInnerProductSpace Manifold
open MeasureTheory Set Filter
noncomputable section
namespace MonopoleEquations
namespace SuperpositionOperatorSmoothness
open CoordinateScaleExistence

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X}
  {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] {κ : TransitionCocycle 𝒜 W}

theorem eq_zero_of_integral_inner_self_eq_zero (K0 : CompactShrinking 𝒜) (u : κ.smoothSections) (h0 : ∀ a, ∫ x in K0.compactPiece a, ⟪u.1 a x, u.1 a x⟫ = 0) :
    u = 0 := by
  have hz : ∀ a, ∀ x ∈ interior (K0.compactPiece a), u.1 a x = 0 := by
    intro a
    have hint : IntegrableOn (fun x => ⟪u.1 a x, u.1 a x⟫) (K0.compactPiece a) :=
      ((continuousOn_inner_smoothSection u u a).mono (K0.subset_chartTarget a)).integrableOn_compact (K0.isCompact a)
    have hae := (setIntegral_eq_zero_iff_of_nonneg_ae
      (Eventually.of_forall fun x => real_inner_self_nonneg) hint).1 (h0 a)
    have hae' : (fun x => ⟪u.1 a x, u.1 a x⟫) =ᵐ[volume.restrict (interior (K0.compactPiece a))] 0 :=
      ae_restrict_of_ae_restrict_of_subset interior_subset hae
    have heq := Measure.eqOn_open_of_ae_eq hae' isOpen_interior
      ((continuousOn_inner_smoothSection u u a).mono (interior_subset.trans (K0.subset_chartTarget a))) continuousOn_const
    intro x hx
    exact inner_self_eq_zero.1 (heq hx)
  apply Subtype.ext
  funext a x
  show u.1 a x = 0
  by_cases hx : x ∈ 𝒜.chartTarget a
  · obtain ⟨b, hb, hbK⟩ := K0.exists_mem_interior ((𝒜.chart a).symm x)
    have hov : x ∈ 𝒜.overlap a b := ⟨hx, hb⟩
    rw [(isSmoothSection_and_eq_zero_off_chartTarget u).1.2 a b x hov]
    have hψ : 𝒜.transition a b x = 𝒜.chart b ((𝒜.chart a).symm x) := rfl
    rw [hψ, hz b _ hbK, map_zero]
  · exact (isSmoothSection_and_eq_zero_off_chartTarget u).2 a x hx

theorem exists_isEquivalentToCoordinateNorm [Fact AtlasShrinkingExists] [Fact ChartJetNormBound] (hκ : κ.IsOrthogonalCocycle) : ∃ σ : InnerProductScale κ.smoothSections, IsEquivalentToCoordinateNorm σ := by
  obtain ⟨K0⟩ := ((Fact.out : AtlasShrinkingExists) X 𝒜).2.1
  choose Bk hB hBs using fun (k : ℕ) (a : Fin 𝒜.numCharts) => exists_symm_bilinear_eq_setIntegral_jetInner (κ := κ) K0 k a
  let ip : ℕ → κ.smoothSections →ₗ[ℝ] κ.smoothSections →ₗ[ℝ] ℝ := fun k => ∑ a, Bk k a
  have hip_eq : ∀ k u v, ip k u v = ∑ a, Bk k a u v := by
    intro k u v; simp [ip, LinearMap.sum_apply]
  have hBuu : ∀ k a (u : κ.smoothSections), Bk k a u u = ∫ x in K0.compactPiece a, jetSqNormSum k (u.1 a) x := fun k a u => by
    rw [hB]; congr 1; funext x; exact jetInner_self _ _ _
  have hBnn : ∀ k a (u : κ.smoothSections), 0 ≤ Bk k a u u := fun k a u => by
    rw [hBuu]; exact integral_nonneg fun x => jetSqNormSum_nonneg _ _ _
  have hBmono : ∀ k a (u : κ.smoothSections), Bk k a u u ≤ Bk (k + 1) a u u := fun k a u => by
    rw [hBuu, hBuu]
    refine integral_mono_of_nonneg (Eventually.of_forall fun x => jetSqNormSum_nonneg _ _ _) ?_
      (Eventually.of_forall fun x => jetSqNormSum_le_jetSqNormSum_succ _ _ _)
    exact ((continuousOn_jetSqNormSum (isOpen_chartTarget a) (contDiffOn_smoothSection u a) (k + 1)).mono (K0.subset_chartTarget a)).integrableOn_compact (K0.isCompact a)
  have hup : ∀ k (u : κ.smoothSections), ip k u u ≤ 4 ^ k * K0.jetNormSq k u.1 := fun k u => by
    rw [hip_eq, CompactShrinking.jetNormSq, Finset.mul_sum]
    exact Finset.sum_le_sum fun a _ => by rw [hBuu]; exact setIntegral_jetSqNormSum_le_four_pow_mul K0 u k a
  have hlo : ∀ k (u : κ.smoothSections), K0.jetNormSq k u.1 ≤ 4 ^ k * ip k u u := fun k u => by
    rw [hip_eq, CompactShrinking.jetNormSq, Finset.mul_sum]
    exact Finset.sum_le_sum fun a _ => by rw [hBuu]; exact integralJetNormSq_le_four_pow_mul_setIntegral K0 u k a
  let σ : InnerProductScale κ.smoothSections :=
    { innerForm := ip
      inner_symm := fun k u v => by
        rw [hip_eq, hip_eq]; exact Finset.sum_congr rfl fun a _ => hBs k a u v
      inner_zero_self_nonneg := fun u => by rw [hip_eq]; exact Finset.sum_nonneg fun a _ => hBnn 0 a u
      eq_zero_of_inner_self_eq_zero := fun u h => by
        have h1 := hlo 0 u
        rw [h, mul_zero] at h1
        have hnn : ∀ a, 0 ≤ integralJetNormSq (K0.compactPiece a) 0 (u.1 a) := fun a =>
          integral_nonneg fun x => zero_le_jetNormSq _ _ _
        refine eq_zero_of_integral_inner_self_eq_zero K0 u fun a => ?_
        rw [← integralJetNormSq_zero_eq_setIntegral_inner]
        exact le_antisymm ((Finset.single_le_sum (fun b _ => hnn b) (Finset.mem_univ a)).trans h1)
          (hnn a)
      inner_self_le_succ := fun k u => by
        rw [hip_eq, hip_eq]; exact Finset.sum_le_sum fun a _ => hBmono k a u }
  refine ⟨σ, fun K k => ?_⟩
  obtain ⟨D1, hD1, hD1'⟩ := exists_compactShrinking_jetNormSq_le_mul hκ K K0 k
  obtain ⟨D2, hD2, hD2'⟩ := exists_compactShrinking_jetNormSq_le_mul hκ K0 K k
  have h4 : (0 : ℝ) < 4 ^ k := by positivity
  refine ⟨4 ^ k * (D1 + D2) + 1, by positivity, fun u => ?_⟩
  have hip0 : 0 ≤ σ.innerForm k u u := (σ.inner_zero_self_nonneg u).trans (σ.inner_zero_le k u)
  have hcn := compactShrinking_jetNormSq_nonneg K k u.1
  have hcn0 := compactShrinking_jetNormSq_nonneg K0 k u.1
  have h1 : σ.innerForm k u u ≤ 4 ^ k * K0.jetNormSq k u.1 := hup k u
  have h2 : K0.jetNormSq k u.1 ≤ 4 ^ k * σ.innerForm k u u := hlo k u
  have h3 := hD1' u
  have h5 := hD2' u
  constructor
  · have : (4 : ℝ) ^ k * K0.jetNormSq k u.1 ≤ 4 ^ k * (D1 * K.jetNormSq k u.1) := mul_le_mul_of_nonneg_left h3 h4.le
    nlinarith [mul_nonneg (mul_nonneg h4.le hD2) hcn]
  · have : D2 * K0.jetNormSq k u.1 ≤ D2 * (4 ^ k * σ.innerForm k u u) := mul_le_mul_of_nonneg_left h2 hD2
    nlinarith [mul_nonneg (mul_nonneg h4.le hD1) hip0]

end SuperpositionOperatorSmoothness
end MonopoleEquations
