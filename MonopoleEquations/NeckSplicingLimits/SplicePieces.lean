import MonopoleEquations.NeckSplicingLimits.SplicedBubbleSupport
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace BubbleSplicingSum
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}

def splicePieces {N : ℕ} {I : Type} (ϖr : ThickenedDeformationTargetSpace 𝒜 r s V N) (σ : I → 𝒜.LocalFamily (DeformationTargetFiber r s V)) : Option I → ThickenedDeformationTargetSpace 𝒜 r s V N
  | none => ϖr
  | some v => (σ v, 0, 0)

theorem fst_sum {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W']
    [InnerProductSpace ℝ W'] {K : Type} [Fintype K] (w : K → OrthogonalSum W W') :
    (∑ k, w k).fst = ∑ k, (w k).fst := map_sum (orthogonalSumFst W W') w _
theorem snd_sum {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W']
    [InnerProductSpace ℝ W'] {K : Type} [Fintype K] (w : K → OrthogonalSum W W') :
    (∑ k, w k).snd = ∑ k, (w k).snd := map_sum (orthogonalSumSnd W W') w _

theorem exists_splicePieces_eventuallyEq_zero_of_ne [Fact AtlasPropertiesHold] [T2Space X] [CompactSpace X] [IsManifold (𝓡 4) ∞ X] {N : ℕ} {I J : Type}
    (O : Set X) (hO : IsOpen O) (Z : I → Set X)
    (hZ : ∀ v, IsClosed (Z v) ∧ Z v ⊆ O ∧ ∀ w, v ≠ w → Disjoint (Z v) (Z w))
    (ϖr : J → ThickenedDeformationTargetSpace 𝒜 r s V N) (σ : I → J → 𝒜.LocalFamily (DeformationTargetFiber r s V)) (hr : ∀ j, 𝒜.VanishesOn O (ϖr j).1)
    (hb : ∀ v j, 𝒜.VanishesOn (Z v)ᶜ (σ v j)) :
    ∀ a, ∀ x ∈ 𝒜.chartTarget a, ∃ k₀, ∀ k, k ≠ k₀ → ∀ j,
      (splicePieces (ϖr j) (fun v => σ v j) k).1 a =ᶠ[𝓝 x] 0 := by
  have AA := (Fact.out (p := AtlasPropertiesHold)) 𝒜
  intro a x hx
  have van : ∀ (W : Set X), IsOpen W → ∀ f : 𝒜.LocalFamily (DeformationTargetFiber r s V), 𝒜.VanishesOn W f →
      (𝒜.chart a).symm x ∈ W → f a =ᶠ[𝓝 x] 0 := by
    intro W hW f hf hxW
    filter_upwards [(AA.isOpen_chartImage W hW a).mem_nhds ⟨hx, hxW⟩] with y hy using hf a y hy
  by_cases h : ∃ v, (𝒜.chart a).symm x ∈ Z v
  · obtain ⟨v, hv⟩ := h
    refine ⟨some v, fun k hk j => ?_⟩
    cases k with
    | none => exact van O hO _ (hr j) ((hZ v).2.1 hv)
    | some w =>
      have hwv : v ≠ w := fun e => hk (by rw [e])
      exact van _ (hZ w).1.isOpen_compl (σ w j) (hb w j)
        (fun hw => Set.disjoint_left.1 ((hZ v).2.2 w hwv) hv hw)
  · push Not at h
    refine ⟨none, fun k hk j => ?_⟩
    cases k with
    | none => exact absurd rfl hk
    | some w => exact van _ (hZ w).1.isOpen_compl (σ w j) (hb w j) (h w)

theorem adjointChiralCodiffOperator_sum_of_eventually_single (e : Frame) (A : GaugePotential r s) {K : Type} [Fintype K] (f : K → RealFourSpace → DeformationTargetFiber r s V) (x : RealFourSpace)
    (k₀ : K) (h : ∀ k, k ≠ k₀ → f k =ᶠ[𝓝 x] 0) :
    P.adjointChiralCodiffOperator e A (fun y => ∑ k, f k y) x = ∑ k, P.adjointChiralCodiffOperator e A (f k) x := by
  have hall : ∀ᶠ y in 𝓝 x, ∀ k, k ≠ k₀ → f k y = 0 := by
    refine eventually_all.2 fun k => ?_
    by_cases hk : k = k₀
    · exact Eventually.of_forall fun _ h' => absurd hk h'
    · exact (h k hk).mono fun y hy _ => hy
  have h1 : (fun y => ∑ k, f k y) =ᶠ[𝓝 x] f k₀ := by
    filter_upwards [hall] with y hy
    exact Finset.sum_eq_single k₀ (fun k _ hk => hy k hk) (by simp)
  rw [adjointChiralCodiffOperator_congr_of_eventuallyEq P e A h1, Finset.sum_eq_single k₀ (fun k _ hk => by
    rw [adjointChiralCodiffOperator_congr_of_eventuallyEq P e A (h k hk)]; exact adjointChiralCodiffOperator_const_zero P e A x) (by simp)]

variable {B : LiftedPrincipalBundle P 𝒜}

theorem wordCombination_zero (p : ThickeningChoice 𝒜 r s V) (M : CompatibleMetric B) (c : Configuration 𝒜 r s V) (a : Fin 𝒜.numCharts) (x : RealFourSpace) :
    p.wordCombination M c 0 a x = 0 := by simp [ThickeningChoice.wordCombination]

theorem thickenedAdjointOperator_mk_zero_zero (p : ThickeningChoice 𝒜 r s V) (M : CompatibleMetric B) (c : Configuration 𝒜 r s V) (σ : 𝒜.LocalFamily (DeformationTargetFiber r s V)) (a : Fin 𝒜.numCharts)
    (x : RealFourSpace) : p.thickenedAdjointOperator M c ((σ, 0, 0) : ThickenedDeformationTargetSpace 𝒜 r s V p.numWords) a x = M.localDeformationAdjoint c.potential σ a x := by
  simp [ThickeningChoice.thickenedAdjointOperator, wordCombination_zero, CompatibleMetric.localDeformationAdjoint, orthogonalSumMk]

theorem thickenedAdjointOperator_sum_splicePieces (p : ThickeningChoice 𝒜 r s V) (M : CompatibleMetric B) (c : Configuration 𝒜 r s V) {I : Type} [Fintype I]
    (ϖr : ThickenedDeformationTargetSpace 𝒜 r s V p.numWords) (σ : I → 𝒜.LocalFamily (DeformationTargetFiber r s V)) (a : Fin 𝒜.numCharts) (x : RealFourSpace) (k₀ : Option I)
    (h : ∀ k, k ≠ k₀ → (splicePieces ϖr σ k).1 a =ᶠ[𝓝 x] 0) :
    p.thickenedAdjointOperator M c (∑ k, splicePieces ϖr σ k) a x = ∑ k, p.thickenedAdjointOperator M c (splicePieces ϖr σ k) a x := by
  have e1 : (∑ k, splicePieces ϖr σ k).1 a = fun y => ∑ k, (splicePieces ϖr σ k).1 a y := by
    ext1 y; simp [Prod.fst_sum, Finset.sum_apply]
  have e2 : (∑ k, splicePieces ϖr σ k).2 = ϖr.2 := by
    rw [Prod.snd_sum, Fintype.sum_option]; simp [splicePieces]
  simp only [ThickeningChoice.thickenedAdjointOperator]
  rw [Finset.sum_sub_distrib, e1, e2, adjointChiralCodiffOperator_sum_of_eventually_single (M.frame a) (c.potential a) _ x k₀ h, Fintype.sum_option]
  simp [splicePieces, wordCombination_zero, orthogonalSumMk]
  rw [Prod.mk_zero_zero, WithLp.toLp_zero, smul_zero]

end BubbleSplicingSum
end MonopoleEquations
