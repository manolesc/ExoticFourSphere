import MonopoleEquations.SectionSpacesAndFibreAlgebras.MollifierAdjointExtensionByZero
open scoped Topology RealInnerProductSpace ContDiff Manifold
open Filter MeasureTheory
noncomputable section
namespace MonopoleEquations
namespace SectionMollification

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X}
  {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [FiniteDimensional ℝ W']
  {κ : TransitionCocycle 𝒜 W} {κ' : TransitionCocycle 𝒜 W'} {ι : Type} {ρ : RealFourSpace → ℝ}

def localMollifier [Fact MollifierConvolutionEstimates] (κ : TransitionCocycle 𝒜 W) (hρ : IsMollifierProfile ρ) (a : Fin 𝒜.numCharts) {L : Set RealFourSpace} (hL : IsCompact L)
    (hLU : L ⊆ 𝒜.chartTarget a) {α β : RealFourSpace → ℝ} (hα : α ∈ smoothVanishingOff ℝ L) (hβ : β ∈ smoothVanishingOff ℝ L) (n : ℕ) :
    κ.smoothSections →ₗ[ℝ] smoothVanishingOff W L where
  toFun u := ⟨localizedMollification α β ρ n (u.1 a), localizedMollification_mem_smoothVanishingOff hρ hL (𝒜.chart a).open_target hLU hα hβ n (u.2.1.1 a)⟩
  map_add' u v := by
    refine Subtype.ext ?_
    funext x
    simp only [localizedMollification, Submodule.coe_add, Pi.add_apply, smul_add]
    rw [convolve_add (continuous_rescaledMollifier hρ n) hL (smul_mem_smoothVanishingOff hL.isClosed (𝒜.chart a).open_target hLU hβ (u.2.1.1 a))
      (smul_mem_smoothVanishingOff hL.isClosed (𝒜.chart a).open_target hLU hβ (v.2.1.1 a)), smul_add]
  map_smul' c u := by
    refine Subtype.ext ?_
    funext x
    simp only [localizedMollification, Submodule.coe_smul, Pi.smul_apply, RingHom.id_apply, smul_comm _ c, convolve_smul]

section
variable [Fact MollifierConvolutionEstimates] [Fact ExtensionByZeroProperties] {L : Fin 𝒜.numCharts → Set RealFourSpace} {α β χ : 𝒜.LocalFamily ℝ}

def mollifier (hκ : κ.IsOrthogonalCocycle) (hρ : IsMollifierProfile ρ) (hL : ∀ a, IsCompact (L a)) (hLU : ∀ a, L a ⊆ 𝒜.chartTarget a)
    (hα : ∀ a, α a ∈ smoothVanishingOff ℝ (L a)) (hβ : ∀ a, β a ∈ smoothVanishingOff ℝ (L a)) (n : ℕ) : κ.smoothSections →ₗ[ℝ] κ.smoothSections :=
  ∑ a, extendByZeroLinear hκ a (hL a) (hLU a) ∘ₗ localMollifier κ hρ a (hL a) (hLU a) (hα a) (hβ a) n

variable (hκ : κ.IsOrthogonalCocycle) (hρ : IsMollifierProfile ρ) (hL : ∀ a, IsCompact (L a)) (hLU : ∀ a, L a ⊆ 𝒜.chartTarget a)
  (hα : ∀ a, α a ∈ smoothVanishingOff ℝ (L a)) (hβ : ∀ a, β a ∈ smoothVanishingOff ℝ (L a)) (hχ : ∀ a, χ a ∈ smoothVanishingOff ℝ (L a))

theorem mollifier_apply (n : ℕ) (u : κ.smoothSections) : mollifier hκ hρ hL hLU hα hβ n u =
    ∑ a, extendByZeroLinear hκ a (hL a) (hLU a) (localMollifier κ hρ a (hL a) (hLU a) (hα a) (hβ a) n u) := by
  simp only [mollifier, LinearMap.sum_apply, LinearMap.comp_apply]

theorem inner_zero_mollifier_left_eq_right [Fact IntegralOfCompatibleFamily] {G : OrthonormalFrameMetric 𝒜} {σ : InnerProductScale κ.smoothSections} (hσ : ZerothInnerEqIntegral G σ)
    (h1 : ∀ a, ∀ x ∈ L a, α a x * (G.frame a).volumeDensity x = χ a x)
    (h2 : ∀ a, ∀ x ∈ L a, β a x = χ a x * (G.frame a).volumeDensity x) (n : ℕ) (u v : κ.smoothSections) :
    σ.innerForm 0 (mollifier hκ hρ hL hLU hχ hχ n u) v = σ.innerForm 0 u (mollifier hκ hρ hL hLU hα hβ n v) := by
  rw [σ.inner_symm 0 u, mollifier_apply, mollifier_apply, map_sum, map_sum, LinearMap.sum_apply, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [inner_zero_extendByZeroLinear_eq_integral hκ hσ, inner_zero_extendByZeroLinear_eq_integral hκ hσ]
  exact integral_inner_localizedMollification_adjoint hρ (hL a) (𝒜.chart a).open_target (hLU a) (hχ a) (hβ a) (h1 a) (h2 a) n
    (u.2.1.1 a) (v.2.1.1 a)

variable [Fact AtlasShrinkingExists] [Fact ChartJetNormBound] [Fact LocalJetEstimates] {σ : InnerProductScale κ.smoothSections} (hσ : IsEquivalentToCoordinateNorm σ)
include hσ

theorem mollifier_isBoundedLinear (n m : ℕ) : σ.IsBoundedLinear σ 0 m (mollifier hκ hρ hL hLU hα hβ n) := by
  obtain ⟨C, -, h⟩ := uniformlyDominated_levelNorm_sum_extendByZeroLinear hκ hσ hL hLU m
    (fun (u : κ.smoothSections) a => localMollifier κ hρ a (hL a) (hLU a) (hα a) (hβ a) n u) fun a =>
    (uniformlyDominated_localizedMollification_by_zeroth hρ (hL a) (𝒜.chart a).open_target (hLU a) (hα a) (hβ a) m n
      fun u : κ.smoothSections => u.2.1.1 a).uniformlyDominated_trans (uniformlyDominated_integralJetNormSq_by_inner hκ hσ a (hL a) (hLU a) 0)
  exact ⟨C, fun u => by rw [mollifier_apply]; exact h u⟩

theorem exists_levelNorm_mollifier_le_uniform (k : ℕ) :
    ∃ C, ∀ n u, σ.levelNorm k (mollifier hκ hρ hL hLU hα hβ n u) ≤ C * σ.levelNorm k u := by
  obtain ⟨C, -, h⟩ := uniformlyDominated_levelNorm_sum_extendByZeroLinear hκ hσ hL hLU k
    (fun (i : ℕ × κ.smoothSections) a => localMollifier κ hρ a (hL a) (hLU a) (hα a) (hβ a) i.1 i.2) fun a =>
    (uniformlyDominated_localizedMollification hρ (hL a) (𝒜.chart a).open_target (hLU a) (hα a) (hβ a) k Prod.fst
      fun i : ℕ × κ.smoothSections => i.2.2.1.1 a).uniformlyDominated_trans ((uniformlyDominated_integralJetNormSq_by_inner hκ hσ a (hL a) (hLU a) k).comp Prod.snd)
  exact ⟨C, fun n u => by rw [mollifier_apply]; exact h (n, u)⟩

omit [Fact ChartJetNormBound] in
theorem tendsto_levelNorm_mollifier_sub_self (hs : IsSquarePartitionOfUnity 𝒜 χ) (u : κ.smoothSections) :
    Tendsto (fun n => σ.levelNorm 0 (mollifier hκ hρ hL hLU hχ hχ n u - u)) atTop (𝓝 0) := by
  have hm : ∀ a, (fun x => χ a x ^ 2 • u.1 a x) ∈ smoothVanishingOff W (L a) := fun a =>
    mem_smoothVanishingOff_of_contDiffOn (hL a).isClosed (𝒜.chart a).open_target (hLU a)
      (((hχ a).1.contDiffOn.pow 2).smul (u.2.1.1 a)) fun x hx => by simp [(hχ a).2 x hx]
  have hu : ∑ a, extendByZeroLinear hκ a (hL a) (hLU a) ⟨_, hm a⟩ = u := by
    refine Subtype.ext ?_
    rw [Submodule.coe_sum]
    funext a
    have h := ((Fact.out : ExtensionByZeroProperties) X 𝒜 W κ hκ a ∅ isCompact_empty
      (Set.empty_subset _)).2.2 χ hs u
    refine Eq.trans (congrFun (Finset.sum_congr rfl fun b _ => ?_) a) (congrFun h a)
    rfl
  obtain ⟨C, -, h⟩ := uniformlyDominated_levelNorm_sum_extendByZeroLinear hκ hσ hL hLU 0
    (fun (n : ℕ) a => localMollifier κ hρ a (hL a) (hLU a) (hχ a) (hχ a) n u - ⟨_, hm a⟩)
    (G := fun n => (1 / ((n : ℝ) + 1)) ^ 2) fun a => by
      simp only [Submodule.coe_sub]
      exact uniformlyDominated_localizedMollification_sub_sq_smul hρ (hL a) (𝒜.chart a).open_target (hLU a) (hχ a) (u.2.1.1 a)
  have h0 : Tendsto (fun n : ℕ => C * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul C
    rwa [mul_zero] at this
  refine squeeze_zero (fun _ => Real.sqrt_nonneg _) (fun n => ?_) h0
  have := h n
  simp only [map_sub, Finset.sum_sub_distrib, hu] at this
  rw [Real.sqrt_sq (by positivity)] at this
  rw [mollifier_apply]
  exact this

theorem exists_levelNorm_commutator_firstOrderDiffOp_le [Fact FirstOrderCommutatorEstimate] (hκ' : κ'.IsOrthogonalCocycle) {σ' : InnerProductScale κ'.smoothSections} (hσ' : IsEquivalentToCoordinateNorm σ')
    {P : κ.smoothSections →ₗ[ℝ] κ'.smoothSections} (hP : IsFirstOrderDiffOp P) (k : ℕ) : ∃ C, ∀ n u,
    σ'.levelNorm k (P (mollifier hκ hρ hL hLU hχ hχ n u) - mollifier hκ' hρ hL hLU hχ hχ n (P u)) ≤
      C * σ.levelNorm k u := by
  obtain ⟨A, B, hA, hB, hP⟩ := hP
  choose L' θ hL' hLU' hθ h1 using fun a => exists_smooth_cutoff_eq_one_on (hL a) (𝒜.chart a).open_target (hLU a)
  have hA' := fun a => smul_mem_smoothVanishingOff (hL' a).isClosed (𝒜.chart a).open_target (hLU' a) (hθ a) (hA a)
  have hB' := fun a => smul_mem_smoothVanishingOff (hL' a).isClosed (𝒜.chart a).open_target (hLU' a) (hθ a) (hB a)
  have he : ∀ a (f : RealFourSpace → W), ∀ x ∈ L a, firstOrderOp (fun x => θ a x • A a x) (fun x => θ a x • B a x) f x =
      firstOrderOp (A a) (B a) f x := fun a f x hx => by simp only [firstOrderOp, h1 a x hx, one_smul]
  have hm := fun a (f : smoothVanishingOff W (L a)) => firstOrderOp_mem_smoothVanishingOff (hL a).isClosed isOpen_univ (Set.subset_univ _)
    (hA' a).1.contDiffOn (hB' a).1.contDiffOn f.2
  have hPe : ∀ a (f : smoothVanishingOff W (L a)), P (extendByZeroLinear hκ a (hL a) (hLU a) f) =
      extendByZeroLinear hκ' a (hL a) (hLU a) ⟨_, hm a f⟩ := fun a f => by
    refine map_extendByZeroLinear_of_isFirstOrderRepresentedBy hκ hκ' hP a (hL a) (hLU a) f _ fun x _ => ?_
    by_cases hx : x ∈ L a
    · exact he a _ x hx
    · exact ((hm a f).2 x hx).trans (firstOrderOp_eq_zero_of_eventuallyEq (eventuallyEq_zero_of_not_mem (hL a).isClosed f.2.2 hx)).symm
  obtain ⟨C, -, h⟩ := uniformlyDominated_levelNorm_sum_extendByZeroLinear hκ' hσ' hL hLU k
    (fun (i : ℕ × κ.smoothSections) a => ⟨_, hm a (localMollifier κ hρ a (hL a) (hLU a) (hχ a) (hχ a) i.1 i.2)⟩ -
      localMollifier κ' hρ a (hL a) (hLU a) (hχ a) (hχ a) i.1 (P i.2)) fun a =>
    (uniformlyDominated_firstOrderOp_localizedMollification_sub hρ (hL a) (𝒜.chart a).open_target (hLU a) (hL' a) (hA' a) (hB' a) (hχ a) k Prod.fst
      (fun i : ℕ × κ.smoothSections => i.2.2.1.1 a) (fun i : ℕ × κ.smoothSections => (P i.2).2.1.1 a)
      fun i x hx => (hP i.2 a x (hLU a hx)).trans (he a _ x hx).symm).uniformlyDominated_trans
      ((uniformlyDominated_integralJetNormSq_by_inner hκ hσ a (hL a) (hLU a) k).comp Prod.snd)
  refine ⟨C, fun n u => ?_⟩
  have := h (n, u)
  simp only [map_sub, Finset.sum_sub_distrib] at this
  rw [mollifier_apply, mollifier_apply, map_sum]
  simp only [hPe]
  exact this
end
end SectionMollification
open SectionMollification

theorem existsAdaptedMollifier [Fact AtlasShrinkingExists] [Fact LocalJetEstimates] [Fact ChartJetNormBound] [Fact ExtensionByZeroProperties] [Fact IntegralOfCompatibleFamily]
    [Fact MollifierConvolutionEstimates] [Fact FirstOrderCommutatorEstimate] : ExistsAdaptedMollifier := by
  intro X _ _ _ _ _ _ _ 𝒜 W _ _ _ κ hκ W' _ _ _ κ' hκ' G σ σ' hσ hσ' h2 h2' P hP
  obtain ⟨χ, hs⟩ := ((Fact.out : AtlasShrinkingExists) X 𝒜).1
  obtain ⟨ρ, hρ⟩ := exists_isMollifierProfile
  have hL : ∀ a, IsCompact (tsupport (χ a)) := hs.hasCompactSupport
  have hχ : ∀ a, χ a ∈ smoothVanishingOff ℝ (tsupport (χ a)) := fun a =>
    ⟨hs.contDiff a, fun x hx => image_eq_zero_of_notMem_tsupport hx⟩
  have hα : ∀ a, (fun x => χ a x • ((G.frame a).volumeDensity x)⁻¹) ∈ smoothVanishingOff ℝ (tsupport (χ a)) := fun a =>
    smul_mem_smoothVanishingOff (hL a).isClosed (𝒜.chart a).open_target (hs.tsupport_subset a) (hχ a)
      ((contDiffOn_volumeDensity (G.frame_isSmoothOn a)).inv fun _ hx => volumeDensity_ne_zero (G.frame_isSmoothOn a) hx)
  have hβ : ∀ a, (fun x => χ a x • (G.frame a).volumeDensity x) ∈ smoothVanishingOff ℝ (tsupport (χ a)) := fun a =>
    smul_mem_smoothVanishingOff (hL a).isClosed (𝒜.chart a).open_target (hs.tsupport_subset a) (hχ a) (contDiffOn_volumeDensity (G.frame_isSmoothOn a))
  have h1 : ∀ a, ∀ x ∈ tsupport (χ a), (χ a x • ((G.frame a).volumeDensity x)⁻¹) * (G.frame a).volumeDensity x = χ a x :=
    fun a x hx => by
      rw [smul_eq_mul, mul_assoc, inv_mul_cancel₀ (volumeDensity_ne_zero (G.frame_isSmoothOn a) (hs.tsupport_subset a hx)), mul_one]
  exact ⟨mollifier hκ hρ hL hs.tsupport_subset hχ hχ, mollifier hκ hρ hL hs.tsupport_subset hα hβ, mollifier hκ' hρ hL hs.tsupport_subset hχ hχ,
    mollifier hκ' hρ hL hs.tsupport_subset hα hβ,
    inner_zero_mollifier_left_eq_right hκ hρ hL hs.tsupport_subset hα hβ hχ h2 h1 fun _ _ _ => rfl,
    inner_zero_mollifier_left_eq_right hκ' hρ hL hs.tsupport_subset hα hβ hχ h2' h1 fun _ _ _ => rfl,
    mollifier_isBoundedLinear hκ hρ hL hs.tsupport_subset hχ hχ hσ, mollifier_isBoundedLinear hκ' hρ hL hs.tsupport_subset hχ hχ hσ',
    exists_levelNorm_mollifier_le_uniform hκ hρ hL hs.tsupport_subset hχ hχ hσ, exists_levelNorm_mollifier_le_uniform hκ' hρ hL hs.tsupport_subset hχ hχ hσ',
    tendsto_levelNorm_mollifier_sub_self hκ hρ hL hs.tsupport_subset hχ hσ hs, exists_levelNorm_commutator_firstOrderDiffOp_le hκ hρ hL hs.tsupport_subset hχ hσ hκ' hσ' hP⟩

instance instFactSectionMollifier
    [Fact AtlasShrinkingExists] [Fact LocalJetEstimates] [Fact ChartJetNormBound] [Fact ExtensionByZeroProperties] [Fact IntegralOfCompatibleFamily]
    [Fact MollifierConvolutionEstimates] [Fact FirstOrderCommutatorEstimate] : Fact ExistsAdaptedMollifier := ⟨existsAdaptedMollifier⟩

end MonopoleEquations
