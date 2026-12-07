import MonopoleEquations.LinearizationLimits.FunctionLinearPointwiseMap
open scoped ContDiff Topology RealInnerProductSpace Manifold
open Filter Set Metric
noncomputable section
namespace MonopoleEquations
namespace FunctionLinearTensoriality

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X}
  {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] {κ : TransitionCocycle 𝒜 W}

theorem apply_eq_pointwiseMapOfSections (hA : AtlasPropertiesHold) (hE : ExtensionByZeroProperties) {Q : κ.smoothSections →ₗ[ℝ] κ.smoothSections} (hQ : IsFunctionLinear Q)
    (S : Fin 𝒜.numCharts → RealFourSpace → W → 𝒜.LocalFamily W) (hS : ∀ a x w, S a x w ∈ κ.smoothSections)
    (hSe : ∀ a, ∀ x ∈ 𝒜.chartTarget a, ∀ w, ∀ᶠ y in 𝓝 x, S a x w a y = w)
    (u : κ.smoothSections) (a : Fin 𝒜.numCharts) {x : RealFourSpace} (hx : x ∈ 𝒜.chartTarget a) :
    (Q u).1 a x = pointwiseMapOfSections Q S hS a x (u.1 a x) := by
  set e := stdOrthonormalBasis ℝ W with he
  have hUo := (hA 𝒜).isOpen_chartTarget a
  obtain ⟨b, hb, hbc, hbs, hb1⟩ := exists_contDiff_hasCompactSupport_eventually_eq_one (hUo.mem_nhds hx)
  obtain ⟨⟨hus, -⟩, -⟩ := mem_smoothSections_iff.1 u.2
  have hg : ∀ i, ContDiff ℝ ∞ (fun y => b y • ⟪e i, u.1 a y⟫) := fun i =>
    contDiff_smul_of_tsupport_subset hUo hb hbs (contDiffOn_const.inner ℝ (hus a))
  have hgc : ∀ i, HasCompactSupport (fun y => b y • ⟪e i, u.1 a y⟫) := fun i => hbc.smul_right
  have hgs : ∀ i, tsupport (fun y => b y • ⟪e i, u.1 a y⟫) ⊆ 𝒜.chartTarget a := fun i =>
    (tsupport_smul_subset_left b (fun y => ⟪e i, u.1 a y⟫)).trans hbs
  have hex : ∀ i, ∃ f : X → ℝ, ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ f ∧
      ∀ c, ∀ z ∈ 𝒜.chartTarget c, 𝒜.localize f c z = (TransitionCocycle.trivial 𝒜 ℝ).extendByZero a (fun y => b y • ⟪e i, u.1 a y⟫) c z :=
    fun i => exists_contMDiff_localize_eq_extendByZero hA hE a (hg i) (hgc i) (hgs i)
  choose f hf hfl using hex
  have hext : ∀ i, ∀ y ∈ 𝒜.chartTarget a, 𝒜.localize (f i) a y = b y • ⟪e i, u.1 a y⟫ := fun i y hy => by
    rw [hfl i a y hy, (extendByZero_mem_smoothSections hE (trivial_isOrthogonalCocycle (𝒜 := 𝒜)) a (hg i) (hgc i) (hgs i)).2 y hy]
  let σ : Fin _ → κ.smoothSections := fun i => ⟨S a x (e i), hS a x _⟩
  let v : Fin _ → κ.smoothSections := fun i => ⟨fun c z => 𝒜.localize (f i) c z • (σ i).1 c z, localize_smul_mem_smoothSections hA (hf i) (σ i).2⟩
  have hv : ∀ i, (Q (v i)).1 a x = 𝒜.localize (f i) a x • (Q (σ i)).1 a x := fun i =>
    hQ (f i) (hf i) (σ i) (v i) (fun _ _ => rfl) a x
  have hloc : (Q u).1 a x = (Q (∑ i, v i)).1 a x := by
    refine apply_eq_of_eventually_eq hA hE hQ u _ a hx ?_
    filter_upwards [hb1, hUo.mem_nhds hx, eventually_all.2 fun i => hSe a x hx (e i)]
      with y hy1 hyU hyS
    rw [Submodule.coe_sum, Finset.sum_apply, Finset.sum_apply]
    have : ∀ i, (v i).1 a y = ⟪e i, u.1 a y⟫ • e i := fun i => by
      show 𝒜.localize (f i) a y • S a x (e i) a y = _
      rw [hext i y hyU, hyS i, hy1, one_smul]
    simp only [this]
    exact (e.sum_repr' _).symm
  rw [hloc, map_sum, Submodule.coe_sum, Finset.sum_apply, Finset.sum_apply, pointwiseMapOfSections_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hv i, hext i x hx, hb1.self_of_nhds, one_smul]

end FunctionLinearTensoriality
end MonopoleEquations
