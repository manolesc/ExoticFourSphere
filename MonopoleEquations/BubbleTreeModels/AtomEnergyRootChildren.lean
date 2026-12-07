import MonopoleEquations.BubbleTreeModels.UniformApproxIntegralConvergence
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion Uniformity
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace EnergyMeasureConvergence

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [T2Space X] [CompactSpace X] [IsManifold (𝓡 4) ∞ X]
  [MeasurableSpace X] [BorelSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}
  {B : LiftedPrincipalBundle P 𝒜} {hB : GaugeEquivalentOffFinite B B} {𝒟 : DeformationPath B} {p : ThickeningChoice 𝒜 r s V} {ε₀ : ℝ} {k : ℕ} {ι : Type}
  {l : Filter ι} {z : ι → StabilizedConfiguration 𝒜 r s V p.numWords} {χ : ι → Fin k → ThickenedTargetSpace 𝒜 V p.numWords} {T : BubbleTree B p.numWords k} {S : Finset X}
  {g : ι → 𝒜.LocalFamily (GaugeAmbientAlgebra r s)} {m : X → GaugeFactor r s → ℕ} {lam : Fin T.numVertices → ι → ℝ} {ch : Fin 𝒜.numCharts → Fin T.numVertices → Fin 𝒜.numCharts}
  {zv : Fin 𝒜.numCharts → Fin T.numVertices → ι → RealFourSpace} {gv : Fin 𝒜.numCharts → Fin T.numVertices → ι → RealFourSpace → GaugeAmbientAlgebra r s}

theorem isContinuous_mul {f h : 𝒜.LocalFamily ℝ} (hf : 𝒜.IsContinuous f) (hh : 𝒜.IsContinuous h) : 𝒜.IsContinuous fun b x => f b x * h b x :=
  ⟨fun b b' x hx => by show f b x * h b x = f b' _ * h b' _; rw [hf.1 b b' x hx, hh.1 b b' x hx],
    fun b => (hf.2 b).mul (hh.2 b)⟩

theorem isContinuous_sum {κ : Type} (s : Finset κ) {f : κ → 𝒜.LocalFamily ℝ} (hf : ∀ i, 𝒜.IsContinuous (f i)) :
    𝒜.IsContinuous fun b x => ∑ i ∈ s, f i b x :=
  ⟨fun b b' x hx => Finset.sum_congr rfl fun i _ => (hf i).1 b b' x hx,
    fun b => continuousOn_finsetSum _ fun i _ => (hf i).2 b⟩

open Classical in
def extendByZero (𝒜 : FiniteAtlas X) (a : Fin 𝒜.numCharts) (Ψ : RealFourSpace → ℝ) : X → ℝ := fun q => if q ∈ (𝒜.chart a).source then Ψ (𝒜.chart a q) else 0

theorem continuous_extendByZero (a : Fin 𝒜.numCharts) {Ψ : RealFourSpace → ℝ} (hΨ : Continuous Ψ) (hc : HasCompactSupport Ψ)
    (hs : tsupport Ψ ⊆ 𝒜.chartTarget a) : Continuous (extendByZero 𝒜 a Ψ) := continuous_ite_chart_of_tsupport_subset (𝒜.chart a) hΨ hc hs

theorem sum_integral_extendByZero_mul_factorNormSq (hA : 𝒜.IsAdmissible) (G : OrthonormalFrameMetric 𝒜) (hG : G.IntegralProperties) (a : Fin 𝒜.numCharts) {Ψ : RealFourSpace → ℝ} (hΨ : Continuous Ψ)
    (hc : HasCompactSupport Ψ) (hs : tsupport Ψ ⊆ 𝒜.chartTarget a) (w : 𝒜.LocalFamily (SelfDualTensor (InfinitesimalGaugeAlgebra r s)))
    (hw : ∀ f, 𝒜.IsContinuous fun b x => factorNormSq f (w b x)) :
    ∑ f, G.integral (fun b x => 𝒜.localize (extendByZero 𝒜 a Ψ) b x * factorNormSq f (w b x)) =
      ∫ u, Ψ u * (‖w a u‖ ^ 2 * (G.frame a).volumeDensity u) := by
  classical
  have hL : 𝒜.IsContinuous (𝒜.localize (extendByZero 𝒜 a Ψ)) := hA.continuous_localize (continuous_extendByZero a hΨ hc hs)
  have hcf : ∀ f, 𝒜.IsContinuous fun b x => 𝒜.localize (extendByZero 𝒜 a Ψ) b x * factorNormSq f (w b x) := fun f => isContinuous_mul hL (hw f)
  rw [← hG.integral_finset_sum Finset.univ fun f _ => hcf f]
  have he : (fun b x => ∑ f ∈ Finset.univ, 𝒜.localize (extendByZero 𝒜 a Ψ) b x * factorNormSq f (w b x)) =
      fun b x => 𝒜.localize (extendByZero 𝒜 a Ψ) b x * ‖w b x‖ ^ 2 := by
    funext b x; rw [← Finset.mul_sum, sum_factorNormSq]
  have hcF : 𝒜.IsContinuous fun b x => 𝒜.localize (extendByZero 𝒜 a Ψ) b x * ‖w b x‖ ^ 2 := by
    rw [← he]; exact isContinuous_sum _ hcf
  rw [he, hG.int_eq_setIntegral_chart_of_isCompact a hcF hc.isCompact hs]
  · rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := 𝒜.chartTarget a) (μ := volume)
      (f := fun u => Ψ u * (‖w a u‖ ^ 2 * (G.frame a).volumeDensity u))]
    · refine setIntegral_congr_fun (hA.isOpen_chartTarget a).measurableSet fun x hx => ?_
      have hx' : (𝒜.chart a).symm x ∈ (𝒜.chart a).source := (𝒜.chart a).map_target hx
      simp only [FiniteAtlas.localize, Function.comp_apply, extendByZero, if_pos hx', (𝒜.chart a).right_inv hx]
      ring
    · intro x hx
      have : Ψ x = 0 := image_eq_zero_of_notMem_tsupport fun h => hx (hs h)
      simp [this]
  · intro q hq
    have hq0 : extendByZero 𝒜 a Ψ q = 0 := by
      unfold extendByZero
      split_ifs with h
      · by_contra hne
        exact hq ⟨𝒜.chart a q, subset_tsupport _ hne, (𝒜.chart a).left_inv h⟩
      · rfl
    have hmem := hA.mem_chart_chartIndex_source q
    simp only [FiniteAtlas.globalize, FiniteAtlas.localize, Function.comp_apply, (𝒜.chart (𝒜.chartIndex q)).left_inv hmem, hq0, zero_mul]

theorem exists_root_child_basePoint_eq (hT : T.IsAdmissible 𝒟 ε₀) (v : Fin T.numVertices) : ∃ c, T.parent c = none ∧ T.basePoint c = T.basePoint v := by
  obtain ⟨N, hN⟩ : ∃ N, v.val = N := ⟨_, rfl⟩
  induction N using Nat.strong_induction_on generalizing v with
  | _ N ih =>
    cases hp : T.parent v with
    | none => exact ⟨v, hp, rfl⟩
    | some u =>
      have hu := hT.parent_lt_and_basePoint_eq v u hp
      obtain ⟨c, hc1, hc2⟩ := ih u.val (by rw [← hN]; exact hu.1) u rfl
      exact ⟨c, hc1, hc2.trans hu.2.1.symm⟩

theorem subtreeEnergy_changeCharts (ch' : Fin T.numVertices → Fin 𝒜.numCharts) (v : Fin T.numVertices) : (T.changeCharts ch').subtreeEnergy v = T.descendantEnergy v := rfl

theorem sum_atom_energy_eq_sum_root_children (hT : T.IsAdmissible 𝒟 ε₀) (hS : ∀ x, x ∈ S ↔ ∃ v, T.basePoint v = x)
    (tot : ∀ v, T.parent v = none → T.descendantEnergy v = ∑ f, 8 * Real.pi ^ 2 * (m (T.basePoint v) f : ℝ)) (Φx : X → ℝ) :
    ∑ f, ∑ x ∈ S, 8 * Real.pi ^ 2 * (m x f : ℝ) * Φx x =
      ∑ c, if T.parent c = none then T.descendantEnergy c * Φx (T.basePoint c) else 0 := by
  classical
  rw [Finset.sum_comm]
  have hS' : S = (Finset.univ.filter fun c => T.parent c = none).image T.basePoint := by
    ext x
    simp only [hS, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨v, rfl⟩
      obtain ⟨c, hc1, hc2⟩ := exists_root_child_basePoint_eq hT v
      exact ⟨c, hc1, hc2⟩
    · rintro ⟨c, _, rfl⟩; exact ⟨c, rfl⟩
  rw [hS', Finset.sum_image]
  · rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun c _ => ?_
    split_ifs with hc
    · rw [tot c hc, Finset.sum_mul]
    · rfl
  · intro c hc c' hc' he
    by_contra hne
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hc hc'
    exact (hT.siblings_separated c c' hne (by rw [hc, hc'])).1 hc he

open Classical in
theorem tendsto_integral_antiSelfDualEnergyDensity_chart [Fact HasSmoothOperations] [Fact IntegralPropertiesHold] [Fact AtlasPropertiesHold] (hv : P.IsQuaternionicUnitary)
    (H : TendstoBubbleTreeInAllCharts (P := P) l hB 𝒟 p ε₀ z χ T S g m lam ch zv gv) (a : Fin 𝒜.numCharts) {Ψ : RealFourSpace → ℝ}
    (hΨ : Continuous Ψ) (hc : HasCompactSupport Ψ) (hs : tsupport Ψ ⊆ 𝒜.chartTarget a) :
    Tendsto (fun n => ∫ u, Ψ u * (antiSelfDualEnergyDensity ((𝒟.metric (z n).time).frame a) ((z n).configuration.potential a) u * ((𝒟.metric (z n).time).frame a).volumeDensity u)) l
      (𝓝 ((∫ u, Ψ u * (antiSelfDualEnergyDensity ((𝒟.metric T.configuration.time).frame a) (T.configuration.configuration.potential a) u * ((𝒟.metric T.configuration.time).frame a).volumeDensity u)) +
        ∑ c, if T.parent c = none ∧ T.basePoint c ∈ (𝒜.chart a).source then T.descendantEnergy c * Ψ (𝒜.chart a (T.basePoint c)) else 0)) := by
  classical
  have hA : 𝒜.IsAdmissible := (‹Fact AtlasPropertiesHold›).out 𝒜
  have hΦ := continuous_extendByZero a hΨ hc hs
  have At := (H.tendsto_changeCharts a).energy_atoms
  have h1 := tendsto_finsetSum Finset.univ fun f _ => (At.tendsto_integral_factorNormSq _ hΦ f).2
  have hpot : ∀ᶠ n in l, (LiftedPrincipalBundle.EquivalentOffFinite.metric (⟨B, hB⟩ : B.EquivalentOffFinite) 𝒟.metric (z n).time).IsConnection (z n).configuration.potential :=
    H.eventually_trivialTree_isAdmissible.mono fun n hn => hn.isSolution.isSmoothConfiguration.isConnection
  have hpot' : (T.bundle.metric 𝒟.metric T.configuration.time).IsConnection T.configuration.configuration.potential := H.tree_isAdmissible.isSolution.isSmoothConfiguration.isConnection
  have hlim := sum_integral_extendByZero_mul_factorNormSq hA ((𝒟.metric T.configuration.time).frameGeometry) ((‹Fact IntegralPropertiesHold›).out _) a hΨ hc hs
    (fun b => antiSelfDualFieldStrength ((𝒟.metric T.configuration.time).frame b) (T.configuration.configuration.potential b))
    (fun f => ((‹Fact HasSmoothOperations›).out (T.bundle.metric 𝒟.metric T.configuration.time) (fun _ => 1) hv).isContinuous_factorNormSq_of_antiSelfDual
      (((‹Fact HasSmoothOperations›).out (T.bundle.metric 𝒟.metric T.configuration.time) (fun _ => 1) hv).isSmoothSection_antiSelfDualFieldStrength hpot') f)
  have hat := sum_atom_energy_eq_sum_root_children H.tree_isAdmissible (H.tendsto_changeCharts a).mem_iff_exists_vertex (fun v hv => by
    rw [← subtreeEnergy_changeCharts (ch a)]; exact (H.tendsto_changeCharts a).root_energy_eq_sum_multiplicities v hv) (extendByZero 𝒜 a Ψ)
  rw [Finset.sum_add_distrib] at h1
  simp only [BubbleTree.changeCharts] at h1 hat
  rw [hlim, hat] at h1
  convert h1.congr' ?_ using 2
  · congr 1
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases h1 : T.parent c = none <;> by_cases h2 : T.basePoint c ∈ (𝒜.chart a).source <;> simp [h1, h2, extendByZero]
  · filter_upwards [hpot] with n hn
    exact (sum_integral_extendByZero_mul_factorNormSq hA ((𝒟.metric (z n).time).frameGeometry) ((‹Fact IntegralPropertiesHold›).out _) a hΨ hc hs
      (fun b => antiSelfDualFieldStrength ((𝒟.metric (z n).time).frame b) ((z n).configuration.potential b))
      (fun f => ((‹Fact HasSmoothOperations›).out (LiftedPrincipalBundle.EquivalentOffFinite.metric (⟨B, hB⟩ : B.EquivalentOffFinite) 𝒟.metric (z n).time) (fun _ => 1) hv).isContinuous_factorNormSq_of_antiSelfDual
        (((‹Fact HasSmoothOperations›).out (LiftedPrincipalBundle.EquivalentOffFinite.metric (⟨B, hB⟩ : B.EquivalentOffFinite) 𝒟.metric (z n).time) (fun _ => 1) hv).isSmoothSection_antiSelfDualFieldStrength hn) f))

end EnergyMeasureConvergence
end MonopoleEquations
