import MonopoleEquations.SectionSpacesAndFibreAlgebras.LocalizedMollification
open scoped Topology RealInnerProductSpace ContDiff Manifold
open Filter MeasureTheory
noncomputable section
namespace MonopoleEquations
namespace SectionMollification

theorem levelNorm_sum_le {S α : Type} [AddCommGroup S] [Module ℝ S] (σ : InnerProductScale S) (k : ℕ) (s : Finset α)
    (f : α → S) : σ.levelNorm k (∑ a ∈ s, f a) ≤ ∑ a ∈ s, σ.levelNorm k (f a) := by
  have h : ∀ u : σ.Level k, ‖u‖ = σ.levelNorm k u := fun u => norm_eq_sqrt_real_inner u
  have := norm_sum_le (E := σ.Level k) s f
  simp only [h] at this
  exact this

theorem integral_inner_localizedMollification_adjoint {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {L U : Set RealFourSpace} {ρ : RealFourSpace → ℝ} [Fact MollifierConvolutionEstimates] (hρ : IsMollifierProfile ρ) (hL : IsCompact L) (hU : IsOpen U)
    (hLU : L ⊆ U) {χ α β m : RealFourSpace → ℝ} (hχ : χ ∈ smoothVanishingOff ℝ L) (hβ : β ∈ smoothVanishingOff ℝ L)
    (h1 : ∀ x ∈ L, α x * m x = χ x) (h2 : ∀ x ∈ L, β x = χ x * m x) (n : ℕ) {u v : RealFourSpace → W}
    (hu : ContDiffOn ℝ ∞ u U) (hv : ContDiffOn ℝ ∞ v U) :
    ∫ x in L, ⟪localizedMollification χ χ ρ n u x, v x⟫ * m x = ∫ x in L, ⟪localizedMollification α β ρ n v x, u x⟫ * m x := by
  have hf := smul_mem_smoothVanishingOff hL.isClosed hU hLU hχ hu
  have hg := smul_mem_smoothVanishingOff hL.isClosed hU hLU hβ hv
  have h := ((Fact.out : MollifierConvolutionEstimates) W ρ L hρ hL).2.2.2.2 n _ _ hf.1 (smoothVanishingOff.tsupport_subset hL.isClosed hf)
    hg.1 (smoothVanishingOff.tsupport_subset hL.isClosed hg)
  refine Eq.trans ?_ (((setIntegral_eq_integral_of_forall_compl_eq_zero (s := L)
      (fun x hx => by simp only [hβ.2 x hx, zero_smul, inner_zero_right])).trans (h.trans
    (setIntegral_eq_integral_of_forall_compl_eq_zero (s := L)
      (fun x hx => by simp only [hχ.2 x hx, zero_smul, inner_zero_left])).symm)).trans ?_)
  · refine setIntegral_congr_fun hL.measurableSet fun x hx => ?_
    simp only [localizedMollification, real_inner_smul_left, real_inner_smul_right, h2 x hx]
    ring
  · refine setIntegral_congr_fun hL.measurableSet fun x hx => ?_
    simp only [localizedMollification, real_inner_smul_left, ← h1 x hx]
    rw [real_inner_comm]
    ring

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X}
  {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [FiniteDimensional ℝ W']
  {κ : TransitionCocycle 𝒜 W} {κ' : TransitionCocycle 𝒜 W'} {ι : Type} {ρ : RealFourSpace → ℝ}

def extendByZeroLinear [Fact ExtensionByZeroProperties] (hκ : κ.IsOrthogonalCocycle) (a : Fin 𝒜.numCharts) {L : Set RealFourSpace} (hL : IsCompact L)
    (hLU : L ⊆ 𝒜.chartTarget a) : smoothVanishingOff W L →ₗ[ℝ] κ.smoothSections where
  toFun f := ⟨κ.extendByZero a f.1, (((Fact.out : ExtensionByZeroProperties) X 𝒜 W κ hκ a L hL hLU).1 f.1 f.2.1
    (smoothVanishingOff.tsupport_subset hL.isClosed f.2)).1⟩
  map_add' f g := by
    refine Subtype.ext ?_
    funext b x
    simp only [TransitionCocycle.extendByZero, Submodule.coe_add, Pi.add_apply]
    split_ifs <;> simp
  map_smul' c f := by
    refine Subtype.ext ?_
    funext b x
    simp only [TransitionCocycle.extendByZero, Submodule.coe_smul, Pi.smul_apply, RingHom.id_apply]
    split_ifs <;> simp

theorem extendByZeroLinear_apply_self [Fact ExtensionByZeroProperties] (hκ : κ.IsOrthogonalCocycle) (a : Fin 𝒜.numCharts) {L : Set RealFourSpace} (hL : IsCompact L)
    (hLU : L ⊆ 𝒜.chartTarget a) (f : smoothVanishingOff W L) {x : RealFourSpace} (hx : x ∈ 𝒜.chartTarget a) :
    (extendByZeroLinear hκ a hL hLU f).1 a x = f.1 x :=
  (((Fact.out : ExtensionByZeroProperties) X 𝒜 W κ hκ a L hL hLU).1 f.1 f.2.1 (smoothVanishingOff.tsupport_subset hL.isClosed f.2)).2 x hx

theorem uniformlyDominated_inner_extendByZeroLinear [Fact ExtensionByZeroProperties] [Fact AtlasShrinkingExists] (hκ : κ.IsOrthogonalCocycle) {σ : InnerProductScale κ.smoothSections} (hσ : IsEquivalentToCoordinateNorm σ)
    (a : Fin 𝒜.numCharts) {L : Set RealFourSpace} (hL : IsCompact L) (hLU : L ⊆ 𝒜.chartTarget a) (k : ℕ) :
    UniformlyDominated (fun f : smoothVanishingOff W L => σ.innerForm k (extendByZeroLinear hκ a hL hLU f) (extendByZeroLinear hκ a hL hLU f))
      fun f => integralJetNormSq L k f.1 := by
  obtain ⟨K⟩ := ((Fact.out : AtlasShrinkingExists) X 𝒜).2.1
  obtain ⟨C, hC, h⟩ := hσ K k
  obtain ⟨D, hD⟩ := ((Fact.out : ExtensionByZeroProperties) X 𝒜 W κ hκ a L hL hLU).2.1 K k
  exact UniformlyDominated.uniformlyDominated_trans ⟨C, hC.le, fun f => (h _).1⟩ (UniformlyDominated.of_exists_le_mul (fun _ => integralJetNormSq_nonneg _ _ _)
    ⟨D, fun f => hD f.1 f.2.1 (smoothVanishingOff.tsupport_subset hL.isClosed f.2)⟩)

theorem uniformlyDominated_levelNorm_sum_extendByZeroLinear [Fact ExtensionByZeroProperties] [Fact AtlasShrinkingExists] (hκ : κ.IsOrthogonalCocycle) {σ : InnerProductScale κ.smoothSections} (hσ : IsEquivalentToCoordinateNorm σ)
    {L : Fin 𝒜.numCharts → Set RealFourSpace} (hL : ∀ a, IsCompact (L a)) (hLU : ∀ a, L a ⊆ 𝒜.chartTarget a) (k : ℕ)
    (f : ι → ∀ a, smoothVanishingOff W (L a)) {G : ι → ℝ} (h : ∀ a, UniformlyDominated (fun i => integralJetNormSq (L a) k (f i a).1) G) :
    UniformlyDominated (fun i => σ.levelNorm k (∑ a, extendByZeroLinear hκ a (hL a) (hLU a) (f i a))) fun i => √(G i) :=
  (UniformlyDominated.of_le fun _ => levelNorm_sum_le σ k _ _).uniformlyDominated_trans (UniformlyDominated.sum _ fun a =>
    (((uniformlyDominated_inner_extendByZeroLinear hκ hσ a (hL a) (hLU a) k).comp fun i => f i a).uniformlyDominated_trans (h a)).sqrt)

theorem uniformlyDominated_integralJetNormSq_by_inner [Fact ChartJetNormBound] [Fact AtlasShrinkingExists] (hκ : κ.IsOrthogonalCocycle) {σ : InnerProductScale κ.smoothSections} (hσ : IsEquivalentToCoordinateNorm σ)
    (a : Fin 𝒜.numCharts) {L : Set RealFourSpace} (hL : IsCompact L) (hLU : L ⊆ 𝒜.chartTarget a) (k : ℕ) :
    UniformlyDominated (fun u : κ.smoothSections => integralJetNormSq L k (u.1 a)) fun u => σ.innerForm k u u := by
  obtain ⟨K⟩ := ((Fact.out : AtlasShrinkingExists) X 𝒜).2.1
  obtain ⟨C, hC, h⟩ := hσ K k
  obtain ⟨D, hD⟩ := (Fact.out : ChartJetNormBound) X 𝒜 W κ hκ K a L k hL hLU
  exact UniformlyDominated.uniformlyDominated_trans (UniformlyDominated.of_exists_le_mul (fun _ => Finset.sum_nonneg fun _ _ => integralJetNormSq_nonneg _ _ _)
    ⟨D, fun u => (hD u).1⟩) ⟨C, hC.le, fun f => (h _).2⟩

theorem inner_zero_extendByZeroLinear_eq_integral [Fact ExtensionByZeroProperties] [Fact IntegralOfCompatibleFamily] (hκ : κ.IsOrthogonalCocycle) {G : OrthonormalFrameMetric 𝒜} {σ : InnerProductScale κ.smoothSections}
    (hσ : ZerothInnerEqIntegral G σ) (a : Fin 𝒜.numCharts) {L : Set RealFourSpace} (hL : IsCompact L) (hLU : L ⊆ 𝒜.chartTarget a)
    (f : smoothVanishingOff W L) (v : κ.smoothSections) :
    σ.innerForm 0 (extendByZeroLinear hκ a hL hLU f) v = ∫ x in L, ⟪f.1 x, v.1 a x⟫ * (G.frame a).volumeDensity x := by
  set u := extendByZeroLinear hκ a hL hLU f with hu
  rw [hσ, ((Fact.out : IntegralOfCompatibleFamily) X 𝒜 G).2.2.1 _ a L ?_ ?_ hL hLU ?_]
  · refine setIntegral_congr_fun hL.measurableSet fun x hx => ?_
    simp only [hu, extendByZeroLinear_apply_self hκ a hL hLU f (hLU hx)]
  · intro b c x hx
    show ⟪u.1 b x, v.1 b x⟫ = ⟪u.1 c _, v.1 c _⟫
    rw [u.2.1.2 b c x hx, v.2.1.2 b c x hx]
    exact (LinearIsometry.mk (κ b c x).toLinearMap (hκ.norm_apply_eq b c x hx)).inner_map_map _ _
  · intro b
    exact ContinuousOn.inner (𝕜 := ℝ) (u.2.1.1 b).continuousOn (v.2.1.1 b).continuousOn
  · intro p hp
    have hp0 : p ∈ (𝒜.chart (𝒜.chartIndex p)).source := (𝒜.exists_mem_chart_source p).choose_spec
    have h1 : κ.extendByZero a f.1 (𝒜.chartIndex p) (𝒜.chart (𝒜.chartIndex p) p) ≠ 0 := by
      intro h
      apply hp
      show ⟪κ.extendByZero a f.1 (𝒜.chartIndex p) (𝒜.chart (𝒜.chartIndex p) p), _⟫ = 0
      rw [h, inner_zero_left]
    unfold TransitionCocycle.extendByZero at h1
    split_ifs at h1 with h2
    · have h3 := h2.2
      simp only [Set.mem_preimage, (𝒜.chart _).left_inv hp0] at h3
      refine ⟨h3, by_contra fun h4 => h1 ?_⟩
      simp only [FiniteAtlas.transition, Function.comp, (𝒜.chart _).left_inv hp0, f.2.2 _ h4, map_zero]
    · exact absurd rfl h1

omit [CompactSpace X] [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X]
  [FiniteDimensional ℝ W] in
theorem extendByZero_eventuallyEq_zero_of_not_mem_overlap {a b : Fin 𝒜.numCharts} {L : Set RealFourSpace} (hL : IsCompact L) (hLU : L ⊆ 𝒜.chartTarget a) {f : RealFourSpace → W}
    (hf : f ∈ smoothVanishingOff W L) {x : RealFourSpace} (hx : x ∈ 𝒜.chartTarget b) (hx' : x ∉ 𝒜.overlap b a) :
    κ.extendByZero a f b =ᶠ[𝓝 x] fun _ => 0 := by
  have hM : IsClosed ((𝒜.chart a).symm '' L) :=
    (hL.image_of_continuousOn ((𝒜.chart a).continuousOn_symm.mono hLU)).isClosed
  have hp : (𝒜.chart b).symm x ∈ ((𝒜.chart a).symm '' L)ᶜ := by
    rintro ⟨y, hy, h⟩
    exact hx' ⟨hx, by rw [Set.mem_preimage, ← h]; exact (𝒜.chart a).map_target (hLU hy)⟩
  have := ((𝒜.chart b).continuousAt_symm hx).eventually (hM.isOpen_compl.mem_nhds hp)
  filter_upwards [this] with y hy
  unfold TransitionCocycle.extendByZero
  split_ifs with h
  · rw [hf.2, map_zero]
    intro h'
    exact hy ⟨_, h', (𝒜.chart a).left_inv h.2⟩
  · rfl

theorem map_extendByZeroLinear_of_isFirstOrderRepresentedBy [Fact ExtensionByZeroProperties] (hκ : κ.IsOrthogonalCocycle) (hκ' : κ'.IsOrthogonalCocycle) {P : κ.smoothSections →ₗ[ℝ] κ'.smoothSections}
    {A : 𝒜.LocalFamily ((RealFourSpace →L[ℝ] W) →L[ℝ] W')} {B : 𝒜.LocalFamily (W →L[ℝ] W')} (hP : IsFirstOrderRepresentedBy P A B)
    (a : Fin 𝒜.numCharts) {L : Set RealFourSpace} (hL : IsCompact L) (hLU : L ⊆ 𝒜.chartTarget a) (f : smoothVanishingOff W L) (g : smoothVanishingOff W' L)
    (hg : ∀ x ∈ 𝒜.chartTarget a, g.1 x = firstOrderOp (A a) (B a) f.1 x) :
    P (extendByZeroLinear hκ a hL hLU f) = extendByZeroLinear hκ' a hL hLU g := by
  refine Subtype.ext ?_
  funext b x
  by_cases hx : x ∈ 𝒜.chartTarget b
  · by_cases hx' : x ∈ 𝒜.overlap b a
    · have hy : 𝒜.transition b a x ∈ 𝒜.chartTarget a := (𝒜.chart a).map_source hx'.2
      rw [(P _).2.1.2 b a x hx', (extendByZeroLinear hκ' a hL hLU g).2.1.2 b a x hx', hP _ a _ hy,
        extendByZeroLinear_apply_self hκ' a hL hLU g hy, hg _ hy, firstOrderOp_congr]
      exact Filter.eventually_of_mem ((𝒜.chart a).open_target.mem_nhds hy)
        fun z hz => extendByZeroLinear_apply_self hκ a hL hLU f hz
    · rw [hP _ b x hx]
      exact (firstOrderOp_eq_zero_of_eventuallyEq (extendByZero_eventuallyEq_zero_of_not_mem_overlap (κ := κ) hL hLU f.2 hx hx')).trans
        ((extendByZero_eventuallyEq_zero_of_not_mem_overlap (κ := κ') hL hLU g.2 hx hx').eq_of_nhds).symm
  · rw [(P _).2.2 b x hx, (extendByZeroLinear hκ' a hL hLU g).2.2 b x hx]

end SectionMollification
end MonopoleEquations
