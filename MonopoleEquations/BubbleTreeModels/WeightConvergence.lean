import MonopoleEquations.BubbleTreeModels.RescaledTreeNeckEnergyConvergence
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace RescaledTreeConvergence
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [MeasurableSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}
  {ι : Type} {l : Filter ι} {B : LiftedPrincipalBundle P 𝒜} {hB : GaugeEquivalentOffFinite B B} {𝒟 : DeformationPath B} {p : ThickeningChoice 𝒜 r s V} {ε₀ : ℝ}
  {k : ℕ} {z : ι → StabilizedConfiguration 𝒜 r s V p.numWords} {χ : ι → Fin k → ThickenedTargetSpace 𝒜 V p.numWords} {T : BubbleTree B p.numWords k} {S : Finset X}
  {g : ι → 𝒜.LocalFamily (GaugeAmbientAlgebra r s)} {m : X → GaugeFactor r s → ℕ} {lam : Fin T.numVertices → ι → ℝ}
  {ch : Fin 𝒜.numCharts → Fin T.numVertices → Fin 𝒜.numCharts} {zv : Fin 𝒜.numCharts → Fin T.numVertices → ι → RealFourSpace}
  {gv : Fin 𝒜.numCharts → Fin T.numVertices → ι → RealFourSpace → GaugeAmbientAlgebra r s}

variable (H : TendstoBubbleTreeInAllCharts l hB 𝒟 p ε₀ z χ T S g m lam ch zv gv) {C : ChartCutoffs 𝒜} {σ : BubbleTreeShape 𝒜}
  {as : Fin σ.numNodes → Option (Fin T.numVertices)} {θ : ι → σ.ParameterSpace r s} {θ₀ : σ.ParameterSpace r s} (hσ : σ.IsAdmissible)
  (nd : ∀ i, IsConvergingNode l 𝒟 z T lam ch zv (σ.chartIndex i) (fun n => (θ n).2 i) (θ₀.2 i) (as i))
  (hρ : ∀ i, C.innerCutoff (σ.chartIndex i) (basePointCoord T (σ.chartIndex i) (θ₀.2 i).1 (as i)) ≠ 0) [Fact LeftRightMulIsDoubleCover]

include H hσ nd hρ in
theorem eventually_weightFactor_eq_zero (hE : EnergyConvergesRescaled l hB 𝒟 z χ T lam ch zv C) (hI : ∀ v, Integrable (T.bubble v).energyDensity) (i : Fin σ.numNodes)
    (h1 : as i ≠ T.parentVertex σ as i) (h2 : ¬ ∃ c, as i = some c ∧ T.parent c = T.parentVertex σ as i) :
    ∀ᶠ n in l, nodeCutoffWeight (BubbleTree.ofStabilizedConfiguration ⟨B, hB⟩ (z n) (χ n)) 𝒟.metric C σ (fun _ => none) (θ n) ε₀ i = 0 := by
  have hlt : ∀ v u, T.parent v = some u → u < v := fun v u h => (H.tree_isAdmissible.parent_lt_and_basePoint_eq v u h).1
  have hl := fun o n => scaleOrOne_pos H (σ.chartIndex i) o n
  have hN : 0 < σ.bound := one_pos.trans_le hσ.1
  rcases exists_isDescendant_cases_of_ne hlt _ _ h1 h2 with ⟨u, w, hu, hb, hw⟩ | ⟨c, u, m1, m2, hc, hu, hne, hp, b1, b2⟩ |
    ⟨c, w, hc, hb, hne, hw⟩
  · have hp := (parentScale_pos_and_tendsto nd i).2
    have hpos := eventually_pos_of_tendsto_div_scaleOrOne H (σ.chartIndex i) (parentScale_pos_and_tendsto nd i).1 hp
    rw [hu] at hp
    have h0 := tendsto_div_scaleOrOne_zero_of_tendsto_scale_div H (σ.chartIndex i) hp (tendsto_scale_div_scaleOrOne_of_isDescendant H (σ.chartIndex i) hb)
    rw [hw] at h0
    have := (nd i).tendsto_scale_div.sub h0
    rw [sub_zero] at this
    filter_upwards [this.eventually (lt_mem_nhds (nd i).scale_pos), hpos] with n hn hn'
    have h3 := (div_lt_div_iff_of_pos_right (hl (as i) n)).1 (sub_pos.1 hn)
    have h4 : 1 / 2 ≤ ((θ n).2 i).2.1 / BubbleTree.parentScale σ (θ n) i := by
      rw [le_div_iff₀ hn']; linarith
    simp only [nodeCutoffWeight, scaleRatio_ofStabilizedConfiguration]
    rw [smoothStepDown_eq_zero_of_le (by norm_num) h4, mul_zero, zero_mul, zero_mul]
  · obtain ⟨j, hj, hju⟩ : ∃ j, σ.parent i = some j ∧ as j = some u := by
      simpa [BubbleTree.parentVertex, Option.bind_eq_some_iff] using hu
    have hch := (hσ.2 i j hj).2
    have hi := nd i
    have hj' := nd j
    rw [hc, hch] at hi
    rw [hju] at hj'
    have s1 : T.basePoint m1 ∈ (𝒜.chart (σ.chartIndex j)).source := basePoint_eq_of_isDescendant H b1 ▸ hi.basePoint_converges.1
    have s2 : T.basePoint m2 ∈ (𝒜.chart (σ.chartIndex j)).source := basePoint_eq_of_isDescendant H b2 ▸ hj'.basePoint_converges.1
    have a1 := tendstoInRescaledChart_of_isDescendant H hi.basePoint_converges b1
    have a2 := tendstoInRescaledChart_of_isDescendant H hj'.basePoint_converges b2
    rw [hp] at a1
    have hU : basePointCoord T (σ.chartIndex j) (T.attachingPointInChart (σ.chartIndex j) m2) (T.parent m2) ∈ 𝒜.chartTarget (σ.chartIndex j) := by
      rw [basePointCoord_attachingPointInChart _ _ fun u h => (H.tree_isAdmissible.parent_lt_and_basePoint_eq _ _ h).2.1]; exact (𝒜.chart _).map_source s2
    have hd : T.attachingPointInChart (σ.chartIndex j) m1 ≠ T.attachingPointInChart (σ.chartIndex j) m2 := by
      have := H.tree_isAdmissible.siblings_separated m1 m2 hne hp
      unfold BubbleTree.attachingPointInChart
      rw [← hp]
      split_ifs with e
      · exact fun h => this.1 e ((𝒜.chart _).injOn s1 s2 h)
      · exact this.2 e
    have hD := (tendsto_smul_frame_inverse_sub H C a1 a2 hU).norm
    have hpos : 0 < ‖((T.localModel 𝒟.metric C (σ.chartIndex j) (T.parent m2)).frame (T.attachingPointInChart (σ.chartIndex j) m2)).inverse
        (T.attachingPointInChart (σ.chartIndex j) m1 - T.attachingPointInChart (σ.chartIndex j) m2)‖ := by
      refine norm_pos_iff.2 fun h => hd ?_
      have := (isInvertible_localModel_frame H C a2 hU).inverse_apply_eq.1 h
      rwa [map_zero, sub_eq_zero] at this
    have h0 := tendsto_div_scaleOrOne_zero_of_tendsto_scale_div H (σ.chartIndex i) hj'.tendsto_scale_div (tendsto_scale_div_scaleOrOne_of_isDescendant H (σ.chartIndex i) b2)
    have := hD.sub (h0.const_mul (2 * σ.bound))
    rw [mul_zero, sub_zero] at this
    filter_upwards [this.eventually (lt_mem_nhds hpos), eventually_pos_of_tendsto_div_scaleOrOne H (σ.chartIndex j) (nd j).scale_pos (nd j).tendsto_scale_div,
      eventually_parentInverseChart_eq H nd hρ hj hch (T.parent m2)] with n e1 e2 e3
    have e4 := div_pos e2 (hl (T.parent m2) n)
    simp only [nodeCutoffWeight, footPoint_ofStabilizedConfiguration]
    rw [e3, unitBallBump_eq_zero_of_two_le_norm, mul_zero, zero_mul]
    rw [norm_smul, norm_smul, norm_leftRightMulCLM_apply (by rw [Quaternion.norm_star, norm_gaugeGroup_component_eq_one]) norm_one,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hN), abs_of_pos (inv_pos.2 e4),
      le_inv_mul_iff₀ hN, le_inv_mul_iff₀ e4]
    linarith
  · have hi := nd i
    have hr := hρ i
    rw [hc] at hi hr
    have hF := tendstoInRescaledChart_of_isDescendant H hi.basePoint_converges hb
    have hlow := subtreeEnergy_le_localMass T 𝒟.metric C (σ.chartIndex i) w (BubbleTree.parentScale σ θ₀ i / σ.bound) (basePoint_eq_of_isDescendant H hb ▸ hi.basePoint_converges.1)
      (basePoint_eq_of_isDescendant H hb ▸ (outerCutoff_eq_one_of_mem_tsupport_innerCutoff C (subset_tsupport _ hr)).1)
    rw [hw] at hF hlow
    have hup := localMass_le_subtreeEnergy T 𝒟.metric C hlt (σ.chartIndex i) c (θ₀.2 i).1 (σ.bound * (θ₀.2 i).2.1) (hI c)
    have hgap := subtreeMass_add_le_of_isDescendant hlt (μ := fun w => (T.bubble w).energy) (fun _ => energy_nonneg _) (ε := ε₀)
      (fun v => (H.tree_isAdmissible.le_energy_or_flat_with_two_children v).imp id And.right) hb hne
    rw [← subtreeEnergy_eq_subtreeMass, ← subtreeEnergy_eq_subtreeMass] at hgap
    have hε := H.threshold_pos
    have ht := tendsto_neckEnergy H hσ nd hρ hE i hF
    rw [hc] at ht
    filter_upwards [ht.eventually (lt_mem_nhds (a := ε₀ / 2) (by linarith))] with n hn
    unfold nodeCutoffWeight
    rw [smoothStepDown_eq_zero_of_le (by linarith) hn.le, mul_zero]

omit [MeasurableSpace X] [Fact LeftRightMulIsDoubleCover] in
theorem tendsto_rootWeight (h : ∀ a, Tendsto (fun n => ((θ n).1 a).1) l (𝓝 (θ₀.1 a).1)) :
    Tendsto (fun n => rootWeight C σ (θ n)) l (𝓝 (rootWeight C σ θ₀)) := by
  refine tendsto_finsetProd _ fun a _ => ?_
  split_ifs
  · exact ((C.contDiff_innerCutoff_outerCutoff a).1.continuous.tendsto _).comp (h a)
  · exact (continuous_unitBallBump.tendsto _).comp (h a)

omit hρ in
include H hσ in
theorem tendsto_volumeFactor_mul_weight (hE : EnergyConvergesRescaled l hB 𝒟 z χ T lam ch zv C) (hI : ∀ v, Integrable (T.bubble v).energyDensity)
    (hθ : TendstoShapeParameters l 𝒟 z T g lam ch zv gv σ as θ θ₀) :
    Tendsto (fun n => rescalingVolumeFactor 𝒟 z T lam zv σ as n *
      (BubbleTree.ofStabilizedConfiguration ⟨B, hB⟩ (z n) (χ n)).weightDensity 𝒟.metric C σ (fun _ => none) (θ n) ε₀) l
      (𝓝 (T.weightDensity 𝒟.metric C σ as θ₀ ε₀)) := by
  have nd := fun i => isConvergingNode_of_tendstoBubbleParameters (hθ.2 i)
  have hR := tendsto_rootWeight (C := C) fun a => (hθ.1 a).1
  have hF := fun i => tendsto_innerCutoff_mul_volumeDensity_div H C (nd i)
  have hG := fun i n => nodeCutoffWeight_nonneg_and_le_one (BubbleTree.ofStabilizedConfiguration ⟨B, hB⟩ (z n) (χ n)) 𝒟.metric C σ (fun _ => none) (θ n) ε₀ i
  have e : ∀ n, rescalingVolumeFactor 𝒟 z T lam zv σ as n *
      (BubbleTree.ofStabilizedConfiguration ⟨B, hB⟩ (z n) (χ n)).weightDensity 𝒟.metric C σ (fun _ => none) (θ n) ε₀ = rootWeight C σ (θ n) *
      ∏ i, (((as i).map fun v => lam v n ^ 5 * |((𝒟.metric (z n).time).frame (σ.chartIndex i) (zv (σ.chartIndex i) v n)).det|).getD 1 *
        (C.innerCutoff (σ.chartIndex i) ((θ n).2 i).1 * (((𝒟.metric (z n).time).frame (σ.chartIndex i)).volumeDensity ((θ n).2 i).1 / ((θ n).2 i).2.1 ^ 5))) *
        nodeCutoffWeight (BubbleTree.ofStabilizedConfiguration ⟨B, hB⟩ (z n) (χ n)) 𝒟.metric C σ (fun _ => none) (θ n) ε₀ i := by
    intro n
    rw [weightDensity_eq, if_pos (isAdmissible_ofStabilizedConfiguration _ _ _ _), rescalingVolumeFactor, mul_left_comm, ← Finset.prod_mul_distrib]
    congr 1
    exact Finset.prod_congr rfl fun i _ => (mul_assoc _ _ _).symm
  simp only [e]
  rw [weightDensity_eq]
  by_cases hρ : ∀ i, C.innerCutoff (σ.chartIndex i) (basePointCoord T (σ.chartIndex i) (θ₀.2 i).1 (as i)) ≠ 0
  · split_ifs with hA
    · exact hR.mul (tendsto_finsetProd _ fun i _ => (hF i).mul (tendsto_weight_trivialTree H hσ nd hρ hE hA i))
    · obtain ⟨i, hi⟩ := not_forall.1 hA
      rw [not_or] at hi
      exact tendsto_mul_prod_mul_zero hR hF hG ⟨i, .inr (eventually_weightFactor_eq_zero H hσ nd hρ hE hI i hi.1 hi.2)⟩
  · obtain ⟨i, hi⟩ := not_forall.1 hρ
    have h0 : nodeVolumeWeight T 𝒟.metric C σ as θ₀ i = 0 := by
      rw [nodeVolumeWeight, localModel_innerCutoff_eq C (nd i).basePoint_converges, not_not.1 hi, zero_mul]
    have := tendsto_mul_prod_mul_zero hR hF hG ⟨i, .inl h0⟩
    split_ifs
    · rwa [Finset.prod_eq_zero (Finset.mem_univ i) (by rw [h0, zero_mul]), mul_zero]
    · exact this

end RescaledTreeConvergence
open RescaledTreeConvergence

theorem tendstoWeightDensity_of_tendstoEnergyMoments [Fact LeftRightMulIsDoubleCover] [hV : Fact TwoChartConnectionProperties] [hE : Fact TendstoEnergyMoments] : TendstoWeightDensity := by
  intro r s V _ _ _ X _ _ _ _ _ _ _ _ P 𝒜 B hB 𝒟 hS p ε₀ k C ι l z χ T S g m lam ch zv gv H σ hσ as θ θ₀ hθ
  refine tendsto_volumeFactor_mul_weight H hσ ?_ (fun v => integrable_energyDensity hV.out hS.isAdmissible (H.tree_isAdmissible.bubble_isInstanton v)) hθ
  intro a o y μ Y0 Λ0 φ hφ hρ hA h0 hμ
  refine hE.out r s V X P 𝒜 B hB 𝒟 hS p ε₀ k C ι l z χ T S g m lam ch zv gv H a o
    (fun n => (y n, μ n, 1, 1)) (Y0, Λ0, 1, 1) φ hφ hρ ?_
  cases o with
  | none => exact ⟨h0, Tendsto.prodMk_nhds hA (by simpa [scaleOrOne] using hμ)⟩
  | some v =>
    obtain ⟨hv, Y, hy, hY⟩ := hA
    exact ⟨hv, h0, Y, hy, hY.prodMk_nhds hμ⟩

instance instFactWeightConvergence [Fact LeftRightMulIsDoubleCover] [Fact TwoChartConnectionProperties] [Fact TendstoEnergyMoments] :
    Fact TendstoWeightDensity := ⟨tendstoWeightDensity_of_tendstoEnergyMoments⟩

end MonopoleEquations
