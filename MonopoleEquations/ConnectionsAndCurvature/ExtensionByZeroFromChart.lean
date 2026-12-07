import MonopoleEquations.ConnectionsAndCurvature.SmoothSectionOperations
open scoped RealInnerProductSpace ContDiff Topology Manifold
noncomputable section
namespace MonopoleEquations
namespace CocycleBundleSections
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X}
  {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {κ : TransitionCocycle 𝒜 W}

def extendByZeroFromChart (κ : TransitionCocycle 𝒜 W) (a : Fin 𝒜.numCharts) (u : RealFourSpace → W) : 𝒜.LocalFamily W := fun b =>
  (𝒜.overlap b a).indicator fun x => κ b a x (u (𝒜.transition b a x))

theorem extendByZeroFromChart_eq_zero_of_not_mem (hA : 𝒜.IsAdmissible) (a : Fin 𝒜.numCharts) {u : RealFourSpace → W} {K : Set RealFourSpace}
    (hu0 : ∀ x ∈ 𝒜.chartTarget a, x ∉ K → u x = 0) (b : Fin 𝒜.numCharts) (x : RealFourSpace)
    (hn : (𝒜.chart b).symm x ∉ (𝒜.chart a).symm '' K) : extendByZeroFromChart κ a u b x = 0 := by
  by_cases hx : x ∈ 𝒜.overlap b a
  · rw [extendByZeroFromChart, Set.indicator_of_mem hx]
    have : u (𝒜.transition b a x) = 0 := by
      apply hu0 _ (hA.overlap_subset a b (hA.transition_mem_overlap b a x hx))
      intro hk
      exact hn ⟨_, hk, (𝒜.chart a).left_inv hx.2⟩
    simp [this]
  · rw [extendByZeroFromChart, Set.indicator_of_notMem hx]

theorem eqOn_extendByZeroFromChart_self (hA : 𝒜.IsAdmissible) (hκ : κ.IsOrthogonalCocycle) (a : Fin 𝒜.numCharts) (u : RealFourSpace → W) :
    Set.EqOn (extendByZeroFromChart κ a u a) u (𝒜.chartTarget a) := fun x hx => by
  have hx' : x ∈ 𝒜.overlap a a := by rw [hA.overlap_self]; exact hx
  rw [extendByZeroFromChart, Set.indicator_of_mem hx', hκ.apply_self_eq_one a x hx, hA.transition_self a x hx]; rfl

theorem isSection_extendByZeroFromChart (hA : 𝒜.IsAdmissible) (hκ : κ.IsOrthogonalCocycle) (a : Fin 𝒜.numCharts) (u : RealFourSpace → W) :
    κ.IsSection (extendByZeroFromChart κ a u) := fun b c x hx => by
  by_cases hba : x ∈ 𝒜.overlap b a
  · have hy : 𝒜.transition b c x ∈ 𝒜.overlap c a := hA.transition_mem_overlap_of_mem_inter b c a x ⟨hx, hba⟩
    rw [extendByZeroFromChart, extendByZeroFromChart, Set.indicator_of_mem hba, Set.indicator_of_mem hy, hA.transition_transition b c a x hx,
      ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, hκ.mul_comp_eq b c a x ⟨hx, hba⟩]
  · have hy : 𝒜.transition b c x ∉ 𝒜.overlap c a := by
      intro hy
      apply hba
      refine ⟨hx.1, ?_⟩
      have h2 := hy.2
      simp only [Set.mem_preimage, FiniteAtlas.transition, Function.comp_apply] at h2
      rw [(𝒜.chart c).left_inv hx.2] at h2
      exact h2
    rw [extendByZeroFromChart, extendByZeroFromChart, Set.indicator_of_notMem hba, Set.indicator_of_notMem hy, map_zero]

theorem contDiffOn_extendByZeroFromChart [T2Space X] (hA : 𝒜.IsAdmissible) (hκ : κ.IsOrthogonalCocycle) (a : Fin 𝒜.numCharts) {u : RealFourSpace → W}
    {K : Set RealFourSpace} (hu : ContDiffOn ℝ ∞ u (𝒜.chartTarget a)) (hK : IsCompact K) (hKU : K ⊆ 𝒜.chartTarget a)
    (hu0 : ∀ x ∈ 𝒜.chartTarget a, x ∉ K → u x = 0) (b : Fin 𝒜.numCharts) :
    ContDiffOn ℝ ∞ (extendByZeroFromChart κ a u b) (𝒜.chartTarget b) := by
  intro x hxb
  refine ContDiffAt.contDiffWithinAt ?_
  by_cases hba : x ∈ 𝒜.overlap b a
  · have hs : ContDiffOn ℝ ∞ (fun y => κ b a y (u (𝒜.transition b a y))) (𝒜.overlap b a) :=
      (hκ.contDiffOn b a).clm_apply (hu.comp (hA.contDiffOn_transition b a)
        fun y hy => hA.overlap_subset a b (hA.transition_mem_overlap b a y hy))
    have hev : extendByZeroFromChart κ a u b =ᶠ[𝓝 x] fun y => κ b a y (u (𝒜.transition b a y)) :=
      Filter.eventually_of_mem ((hA.isOpen_overlap b a).mem_nhds hba) fun y hy =>
        Set.indicator_of_mem hy _
    exact (hs.contDiffAt ((hA.isOpen_overlap b a).mem_nhds hba)).congr_of_eventuallyEq hev
  · have hC : IsCompact ((𝒜.chart a).symm '' K) :=
      hK.image_of_continuousOn ((𝒜.chart a).continuousOn_symm.mono hKU)
    have hN : IsOpen ((𝒜.chart b).target ∩ (𝒜.chart b).symm ⁻¹' ((𝒜.chart a).symm '' K)ᶜ) :=
      (𝒜.chart b).continuousOn_symm.isOpen_inter_preimage (𝒜.chart b).open_target hC.isClosed.isOpen_compl
    have hxN : x ∈ (𝒜.chart b).target ∩ (𝒜.chart b).symm ⁻¹' ((𝒜.chart a).symm '' K)ᶜ := by
      refine ⟨hxb, ?_⟩
      rintro ⟨k, hk, hkx⟩
      apply hba
      refine ⟨hxb, ?_⟩
      show (𝒜.chart b).symm x ∈ (𝒜.chart a).source
      rw [← hkx]
      exact (𝒜.chart a).map_target (hKU hk)
    have hev : extendByZeroFromChart κ a u b =ᶠ[𝓝 x] fun _ => 0 :=
      Filter.eventually_of_mem (hN.mem_nhds hxN) fun y hy => extendByZeroFromChart_eq_zero_of_not_mem hA a hu0 b y hy.2
    exact contDiffAt_const.congr_of_eventuallyEq hev

theorem exists_isSmoothSection_eqOn_of_compact_support [T2Space X] (hA : 𝒜.IsAdmissible) (hκ : κ.IsOrthogonalCocycle) (a : Fin 𝒜.numCharts) {u : RealFourSpace → W}
    {K : Set RealFourSpace} (hu : ContDiffOn ℝ ∞ u (𝒜.chartTarget a)) (hK : IsCompact K) (hKU : K ⊆ 𝒜.chartTarget a)
    (hu0 : ∀ x ∈ 𝒜.chartTarget a, x ∉ K → u x = 0) : ∃ s, κ.IsSmoothSection s ∧ Set.EqOn (s a) u (𝒜.chartTarget a) ∧
      ∀ b, ∀ x ∈ 𝒜.chartTarget b, (𝒜.chart b).symm x ∉ (𝒜.chart a).symm '' K → s b x = 0 :=
  ⟨extendByZeroFromChart κ a u, ⟨fun b => contDiffOn_extendByZeroFromChart hA hκ a hu hK hKU hu0 b, isSection_extendByZeroFromChart hA hκ a u⟩,
    eqOn_extendByZeroFromChart_self hA hκ a u, fun b x _ hn => extendByZeroFromChart_eq_zero_of_not_mem hA a hu0 b x hn⟩

end CocycleBundleSections
end MonopoleEquations
