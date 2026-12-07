import MonopoleEquations.SectionSpacesAndFibreAlgebras.CoordinateScaleNormEquivalence
open scoped Topology ContDiff RealInnerProductSpace Manifold
open MeasureTheory Set Filter
noncomputable section
namespace MonopoleEquations
namespace CoordinateScaleExistence

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X}
  {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] {κ : TransitionCocycle 𝒜 W}

theorem exists_isEquivalentToCoordinateNorm_zerothInnerEqIntegral [Fact IntegralOfCompatibleFamily] [Fact AtlasShrinkingExists] [Fact ChartJetNormBound] (hκ : κ.IsOrthogonalCocycle) (G : OrthonormalFrameMetric 𝒜) :
    ∃ σ : InnerProductScale κ.smoothSections, IsEquivalentToCoordinateNorm σ ∧ ZerothInnerEqIntegral G σ := by
  obtain ⟨K0⟩ := ((Fact.out : AtlasShrinkingExists) X 𝒜).2.1
  obtain ⟨L2, hL2, hL2s⟩ := exists_symm_bilinear_eq_integral_inner hκ G
  choose Bk hB hBs using fun (k : ℕ) (a : Fin 𝒜.numCharts) => exists_symm_bilinear_eq_setIntegral_jetInner (κ := κ) K0 k a
  let ip : ℕ → κ.smoothSections →ₗ[ℝ] κ.smoothSections →ₗ[ℝ] ℝ := fun k => L2 + if k = 0 then 0 else ∑ a, Bk k a
  have hip_eq : ∀ k u v, ip k u v = L2 u v + if k = 0 then 0 else ∑ a, Bk k a u v := by
    intro k u v
    by_cases hk : k = 0 <;> simp [ip, hk, LinearMap.sum_apply]
  have hBnn : ∀ k a (u : κ.smoothSections), 0 ≤ Bk k a u u := fun k a u => by
    rw [hB]; exact integral_nonneg fun x => by rw [jetInner_self]; exact jetSqNormSum_nonneg _ _ _
  have hBmono : ∀ k a (u : κ.smoothSections), Bk k a u u ≤ Bk (k + 1) a u u := fun k a u => by
    rw [hB, hB]
    refine integral_mono_of_nonneg (Eventually.of_forall fun x => ?_) ?_
      (Eventually.of_forall fun x => ?_)
    · show (0 : ℝ) ≤ jetInner k (u.1 a) (u.1 a) x
      rw [jetInner_self]; exact jetSqNormSum_nonneg _ _ _
    · exact ((continuousOn_jetInner (isOpen_chartTarget a) (contDiffOn_smoothSection u a) (contDiffOn_smoothSection u a) (k + 1)).mono (K0.subset_chartTarget a)).integrableOn_compact
        (K0.isCompact a)
    · show jetInner k (u.1 a) (u.1 a) x ≤ jetInner (k + 1) (u.1 a) (u.1 a) x
      rw [jetInner_self, jetInner_self]; exact jetSqNormSum_le_jetSqNormSum_succ _ _ _
  have hL2nn : ∀ u : κ.smoothSections, 0 ≤ L2 u u := fun u => by
    rw [hL2]; exact integral_nonneg fun p => real_inner_self_nonneg
  let σ : InnerProductScale κ.smoothSections :=
    { innerForm := ip
      inner_symm := fun k u v => by
        rw [hip_eq, hip_eq, hL2s u v]
        congr 1
        split_ifs
        · rfl
        · exact Finset.sum_congr rfl fun a _ => hBs k a u v
      inner_zero_self_nonneg := fun u => by rw [hip_eq, if_pos rfl, add_zero]; exact hL2nn u
      eq_zero_of_inner_self_eq_zero := fun u h => by
        rw [hip_eq, if_pos rfl, add_zero, hL2] at h
        exact eq_zero_of_integral_inner_self_eq_zero hκ G K0 u h
      inner_self_le_succ := fun k u => by
        rw [hip_eq, hip_eq, if_neg (Nat.succ_ne_zero k)]
        by_cases hk : k = 0
        · rw [if_pos hk, hk]
          exact add_le_add (le_refl _) (Finset.sum_nonneg fun a _ => hBnn _ a u)
        · rw [if_neg hk]
          exact add_le_add (le_refl _) (Finset.sum_le_sum fun a _ => hBmono k a u) }
  refine ⟨σ, isEquivalentToCoordinateNorm_of_inner_eq hκ G K0 σ fun k u => ?_, fun u v => ?_⟩
  · show ip k u u = _
    rw [hip_eq, hL2]
    congr 1
    split_ifs
    · rfl
    · refine Finset.sum_congr rfl fun a _ => ?_
      rw [hB]
      congr 1; funext x; exact jetInner_self _ _ _
  · show ip 0 u v = _
    rw [hip_eq, if_pos rfl, add_zero, hL2]

theorem isEquivalent_of_isEquivalentToCoordinateNorm [Fact AtlasShrinkingExists] (σ τ : InnerProductScale κ.smoothSections) (hσ : IsEquivalentToCoordinateNorm σ) (hτ : IsEquivalentToCoordinateNorm τ) : σ.IsEquivalent τ := by
  obtain ⟨K⟩ := ((Fact.out : AtlasShrinkingExists) X 𝒜).2.1
  have key : ∀ (σ τ : InnerProductScale κ.smoothSections), IsEquivalentToCoordinateNorm σ → IsEquivalentToCoordinateNorm τ → ∀ k, σ.IsBoundedLinear τ k k LinearMap.id := by
    intro σ τ hσ hτ k
    obtain ⟨C1, hC1, h1⟩ := hσ K k
    obtain ⟨C2, hC2, h2⟩ := hτ K k
    refine ⟨√(C2 * C1), fun u => ?_⟩
    simp only [InnerProductScale.levelNorm, LinearMap.id_apply]
    rw [← Real.sqrt_mul (by positivity)]
    refine Real.sqrt_le_sqrt ?_
    calc τ.innerForm k u u ≤ C2 * K.jetNormSq k u.1 := (h2 u).1
      _ ≤ C2 * (C1 * σ.innerForm k u u) := mul_le_mul_of_nonneg_left (h1 u).2 hC2.le
      _ = C2 * C1 * σ.innerForm k u u := by ring
  exact fun k => ⟨key σ τ hσ hτ k, key τ σ hτ hσ k⟩

end CoordinateScaleExistence

theorem existsCoordinateScale_of_integralOfCompatibleFamily [Fact IntegralOfCompatibleFamily] [Fact AtlasShrinkingExists] [Fact ChartJetNormBound] : ExistsCoordinateScale := by
  intro X _ _ _ _ _ _ _ 𝒜 W _ _ _ κ hκ
  exact ⟨fun G => CoordinateScaleExistence.exists_isEquivalentToCoordinateNorm_zerothInnerEqIntegral hκ G, fun σ τ hσ hτ => CoordinateScaleExistence.isEquivalent_of_isEquivalentToCoordinateNorm σ τ hσ hτ⟩

instance instFactExistsCoordinateScale [Fact IntegralOfCompatibleFamily] [Fact AtlasShrinkingExists]
    [Fact ChartJetNormBound] : Fact ExistsCoordinateScale := ⟨existsCoordinateScale_of_integralOfCompatibleFamily⟩

end MonopoleEquations
