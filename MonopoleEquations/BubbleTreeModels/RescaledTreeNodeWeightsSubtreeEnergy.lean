import MonopoleEquations.BubbleTreeModels.RescaledChartConvergence
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations.RescaledTreeConvergence

theorem exists_isDescendant_cases_of_ne {n : ℕ} {par : Fin n → Option (Fin n)} (h : ∀ v u, par v = some u → u < v)
    (c u : Option (Fin n)) (h1 : c ≠ u) (h2 : ¬ ∃ c', c = some c' ∧ par c' = u) :
    (∃ u' m, u = some u' ∧ IsDescendant par u' m ∧ par m = c) ∨
    (∃ c' u' m1 m2, c = some c' ∧ u = some u' ∧ m1 ≠ m2 ∧ par m1 = par m2 ∧ IsDescendant par c' m1 ∧
      IsDescendant par u' m2) ∨ ∃ c' m, c = some c' ∧ IsDescendant par c' m ∧ c' ≠ m ∧ par m = u := by
  rcases c with _ | c <;> rcases u with _ | u
  · exact absurd rfl h1
  · obtain ⟨m, hm, hb⟩ := exists_root_isDescendant h u
    exact .inl ⟨u, m, rfl, hb, hm⟩
  · obtain ⟨m, hm, hb⟩ := exists_root_isDescendant h c
    exact .inr (.inr ⟨c, m, rfl, hb, fun e => h2 ⟨c, rfl, e ▸ hm⟩, hm⟩)
  · rcases isDescendant_or_exists_distinct_siblings h c u with hb | hb | ⟨m1, m2, hne, hp, b1, b2⟩
    · rcases eq_or_exists_child_of_isDescendant hb with e | ⟨m, hm, hb⟩
      · exact absurd (congrArg some e) h1
      · exact .inr (.inr ⟨c, m, rfl, hb, fun e => h2 ⟨c, rfl, e ▸ hm⟩, hm⟩)
    · rcases eq_or_exists_child_of_isDescendant hb with e | ⟨m, hm, hb⟩
      · exact absurd (congrArg some e.symm) h1
      · exact .inl ⟨u, m, rfl, hb, hm⟩
    · exact .inr (.inl ⟨c, u, m1, m2, rfl, rfl, hne, hp, b1, b2⟩)

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [MeasurableSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}
  {ι : Type} {l : Filter ι} {B : LiftedPrincipalBundle P 𝒜} {hB : GaugeEquivalentOffFinite B B} {𝒟 : DeformationPath B} {p : ThickeningChoice 𝒜 r s V} {ε₀ : ℝ}
  {k : ℕ} {z : ι → StabilizedConfiguration 𝒜 r s V p.numWords} {χ : ι → Fin k → ThickenedTargetSpace 𝒜 V p.numWords} {T : BubbleTree B p.numWords k} {S : Finset X}
  {g : ι → 𝒜.LocalFamily (GaugeAmbientAlgebra r s)} {m : X → GaugeFactor r s → ℕ} {lam : Fin T.numVertices → ι → ℝ}
  {ch : Fin 𝒜.numCharts → Fin T.numVertices → Fin 𝒜.numCharts} {zv : Fin 𝒜.numCharts → Fin T.numVertices → ι → RealFourSpace}
  {gv : Fin 𝒜.numCharts → Fin T.numVertices → ι → RealFourSpace → GaugeAmbientAlgebra r s}

section
variable {N : ℕ} (T : BubbleTree B N k) (M : ℝ → CompatibleMetric B) (C : ChartCutoffs 𝒜) (σ : BubbleTreeShape 𝒜)
  (as : Fin σ.numNodes → Option (Fin T.numVertices)) (θ : σ.ParameterSpace r s)
open Classical in
def rootWeight : ℝ := ∏ a, if (∃ x, x ∈ 𝒜.chartTarget a) then C.innerCutoff a (θ.1 a).1 else unitBallBump (θ.1 a).1
def nodeVolumeWeight (i : Fin σ.numNodes) : ℝ := (T.localModel M C (σ.chartIndex i) (as i)).innerCutoff (θ.2 i).1 *
  ((T.localModel M C (σ.chartIndex i) (as i)).frame.volumeDensity (θ.2 i).1 / (θ.2 i).2.1 ^ 5)
def nodeCutoffWeight (ε₀ : ℝ) (i : Fin σ.numNodes) : ℝ :=
  (1 - smoothStepDown 1 2 (σ.bound * (T.localModel M C (σ.chartIndex i) (as i)).energySpread (θ.2 i).1 (θ.2 i).2.1)) *
    smoothStepDown (1 / 4) (1 / 2) (T.scaleRatio σ as θ i) *
    unitBallBump (σ.bound⁻¹ • T.parentInverseChart M C σ as θ i (T.footPoint σ as θ i)) * smoothStepDown (ε₀ / 4) (ε₀ / 2) (T.neckEnergy M C σ as θ i)
omit [MeasurableSpace X] in
open Classical in
theorem weightDensity_eq (ε₀ : ℝ) : T.weightDensity M C σ as θ ε₀ =
    if T.IsParentCompatible σ as then rootWeight C σ θ * ∏ i, nodeVolumeWeight T M C σ as θ i * nodeCutoffWeight T M C σ as θ ε₀ i else 0 := by
  unfold BubbleTree.weightDensity
  congr 2
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [nodeVolumeWeight, nodeCutoffWeight]; ring
omit [MeasurableSpace X] in
theorem nodeCutoffWeight_nonneg_and_le_one (ε₀ : ℝ) (i) : 0 ≤ nodeCutoffWeight T M C σ as θ ε₀ i ∧ nodeCutoffWeight T M C σ as θ ε₀ i ≤ 1 := by
  have h : ∀ {a b : ℝ}, (0 ≤ a ∧ a ≤ 1) → (0 ≤ b ∧ b ≤ 1) → 0 ≤ a * b ∧ a * b ≤ 1 :=
    fun ha hb => ⟨mul_nonneg ha.1 hb.1, mul_le_one₀ ha.2 hb.1 hb.2⟩
  exact h (h (h ⟨sub_nonneg.2 (smoothStepDown_le_one _ _ _), sub_le_self _ (smoothStepDown_nonneg _ _ _)⟩
    ⟨smoothStepDown_nonneg _ _ _, smoothStepDown_le_one _ _ _⟩) ⟨unitBallBump_nonneg _, unitBallBump_le_one _⟩) ⟨smoothStepDown_nonneg _ _ _, smoothStepDown_le_one _ _ _⟩

omit [MeasurableSpace X] in
theorem subtreeEnergy_eq_subtreeMass (c) : T.descendantEnergy c = subtreeMass T.parent (fun w => (T.bubble w).energy) c := by
  unfold BubbleTree.descendantEnergy subtreeMass; congr
theorem energy_nonneg (v : TwoChartConnection r s) : 0 ≤ v.energy := integral_nonneg fun _ => sq_nonneg _
omit [MeasurableSpace X] in
theorem subtreeEnergy_nonneg (c) : 0 ≤ T.descendantEnergy c := by
  rw [subtreeEnergy_eq_subtreeMass]; exact subtreeMass_nonneg (fun _ => energy_nonneg _) c

omit [MeasurableSpace X] in
theorem localMass_le_subtreeEnergy (hlt : ∀ v u, T.parent v = some u → u < v) (a c Y Λ) (hi : Integrable (T.bubble c).energyDensity) :
    (T.localModel M C a (some c)).localMass Y Λ ≤ T.descendantEnergy c := by
  rw [subtreeEnergy_eq_subtreeMass]
  refine le_trans ?_ (add_sum_children_le_subtreeMass hlt (fun _ => energy_nonneg _) c)
  refine add_le_add ?_ (Finset.sum_le_sum fun w _ => ?_)
  · refine integral_mono_of_nonneg (.of_forall fun u => mul_nonneg (unitBallBump_nonneg _) (sq_nonneg _)) hi
      (.of_forall fun u => mul_le_of_le_one_left (sq_nonneg _) (unitBallBump_le_one _))
  · rw [← subtreeEnergy_eq_subtreeMass]
    split_ifs
    · exact mul_le_of_le_one_right (subtreeEnergy_nonneg T _) (unitBallBump_le_one _)
    · exact le_rfl

omit [MeasurableSpace X] in
theorem subtreeEnergy_le_localMass (a c Λ) (hs : T.basePoint c ∈ (𝒜.chart a).source) (h1 : C.outerCutoff a (𝒜.chart a (T.basePoint c)) = 1) :
    T.descendantEnergy c ≤ (T.localModel M C a (T.parent c)).localMass (T.attachingPointInChart a c) Λ := by
  classical
  have h0 : ∀ Λ' : ChartPotentialData r s V k, ∀ y, unitBallBump (Λ'.rescaledCoord y Λ y) = 1 := fun Λ' y => by
    simp [ChartPotentialData.rescaledCoord, unitBallBump_zero]
  cases hc : T.parent c with
  | none =>
    refine le_add_of_nonneg_of_le (integral_nonneg fun u => mul_nonneg (unitBallBump_nonneg _)
      (mul_nonneg (mul_nonneg (C.cutoffs_nonneg_le_one _ _).2.2.1 (sq_nonneg _)) (inv_nonneg.2 (abs_nonneg _)))) ?_
    refine le_trans ?_ (Finset.single_le_sum (fun w _ => ?_) (Finset.mem_univ c))
    · have : T.attachingPointInChart a c = 𝒜.chart a (T.basePoint c) := by simp [BubbleTree.attachingPointInChart, hc]
      rw [if_pos ⟨hc, hs⟩, h1, this]; simp [h0]
    · split_ifs
      · exact mul_nonneg (subtreeEnergy_nonneg T _) (mul_nonneg (C.cutoffs_nonneg_le_one _ _).2.2.1 (unitBallBump_nonneg _))
      · exact le_rfl
  | some u =>
    refine le_add_of_nonneg_of_le (integral_nonneg fun u => mul_nonneg (unitBallBump_nonneg _) (sq_nonneg _)) ?_
    refine le_trans ?_ (Finset.single_le_sum (fun w _ => ?_) (Finset.mem_univ c))
    · have : T.attachingPointInChart a c = T.attachingPoint c := by simp [BubbleTree.attachingPointInChart, hc]
      rw [if_pos hc, this]; simp [h0]
    · split_ifs
      · exact mul_nonneg (subtreeEnergy_nonneg T _) (unitBallBump_nonneg _)
      · exact le_rfl

omit [MeasurableSpace X] in
theorem outerCutoff_eq_one_of_mem_tsupport_innerCutoff {a x} (h : x ∈ tsupport (C.innerCutoff a)) : C.outerCutoff a x = 1 ∧ x ∈ 𝒜.chartTarget a := by
  have := (C.outerCutoff_eventually_eq_one a).self_of_nhdsSet x h
  exact ⟨this, (C.hasCompactSupport_outerCutoff a).2 (subset_tsupport _ (by simp [this]))⟩
end

variable (l 𝒟 z T lam ch zv) in
structure IsConvergingNode (a : Fin 𝒜.numCharts) (ξ : ι → BubbleParameters r s) (ξ₀ : BubbleParameters r s) (o : Option (Fin T.numVertices)) : Prop where
  scale_pos : 0 < ξ₀.2.1
  basePoint_converges : TendstoInRescaledChart l 𝒟 z T lam ch zv a (fun n => (ξ n).1) ξ₀.1 o
  tendsto_scale_div : Tendsto (fun n => (ξ n).2.1 / scaleOrOne lam o n) l (𝓝 ξ₀.2.1)
  tendsto_rotation : Tendsto (fun n => (ξ n).2.2.1) l (𝓝 ξ₀.2.2.1)

theorem isConvergingNode_of_tendstoBubbleParameters {a ξ ξ₀ o} (h : TendstoBubbleParameters l 𝒟 z T g lam ch zv gv a ξ ξ₀ o) :
    IsConvergingNode l 𝒟 z T lam ch zv a ξ ξ₀ o := by
  cases o with
  | none =>
    obtain ⟨h0, h1, -⟩ := h
    exact ⟨h0, h1.fst_nhds, by simpa [scaleOrOne] using h1.snd_nhds.fst_nhds, h1.snd_nhds.snd_nhds⟩
  | some v =>
    obtain ⟨hv, h0, Y, hy, h1, -⟩ := h
    exact ⟨h0, ⟨hv, Y, hy, h1.fst_nhds⟩, h1.snd_nhds.fst_nhds, h1.snd_nhds.snd_nhds⟩

theorem localModel_innerCutoff_eq (C : ChartCutoffs 𝒜) {a y Y0 o} (h : TendstoInRescaledChart l 𝒟 z T lam ch zv a y Y0 o) :
    (T.localModel 𝒟.metric C a o).innerCutoff Y0 = C.innerCutoff a (basePointCoord T a Y0 o) := by
  cases o with
  | none => rfl
  | some v => exact if_pos h.1

variable (H : TendstoBubbleTreeInAllCharts l hB 𝒟 p ε₀ z χ T S g m lam ch zv gv)
include H

theorem tendsto_innerCutoff_mul_volumeDensity_div [Fact LeftRightMulIsDoubleCover] (C : ChartCutoffs 𝒜) {a ξ ξ₀ o} (h : IsConvergingNode l 𝒟 z T lam ch zv a ξ ξ₀ o) :
    Tendsto (fun n => (o.map fun v => lam v n ^ 5 * |((𝒟.metric (z n).time).frame a (zv a v n)).det|).getD 1 *
      (C.innerCutoff a (ξ n).1 * (((𝒟.metric (z n).time).frame a).volumeDensity (ξ n).1 / (ξ n).2.1 ^ 5))) l
      (𝓝 ((T.localModel 𝒟.metric C a o).innerCutoff ξ₀.1 * ((T.localModel 𝒟.metric C a o).frame.volumeDensity ξ₀.1 / ξ₀.2.1 ^ 5))) := by
  have hb := tendsto_basePointCoord_of_tendstoInRescaledChart H h.basePoint_converges
  rw [localModel_innerCutoff_eq C h.basePoint_converges]
  by_cases hs : basePointCoord T a ξ₀.1 o ∈ tsupport (C.innerCutoff a)
  swap
  · rw [image_eq_zero_of_notMem_tsupport hs, zero_mul]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hb.eventually ((isClosed_tsupport _).isOpen_compl.mem_nhds hs)] with n hn
    rw [image_eq_zero_of_notMem_tsupport hn, zero_mul, mul_zero]
  have hU := (outerCutoff_eq_one_of_mem_tsupport_innerCutoff C hs).2
  have hρ := ((C.contDiff_innerCutoff_outerCutoff a).1.continuous.tendsto _).comp hb
  have hd : ∀ {y : ι → RealFourSpace}, Tendsto y l (𝓝 (basePointCoord T a ξ₀.1 o)) → Tendsto
      (fun n => |((𝒟.metric (z n).time).frame a (y n)).det|) l (𝓝 |((𝒟.metric T.configuration.time).frame a (basePointCoord T a ξ₀.1 o)).det|) :=
    fun hy => ((ContinuousLinearMap.continuous_det.tendsto _).comp (tendsto_frame_apply H hU hy)).abs
  have hne : |((𝒟.metric T.configuration.time).frame a (basePointCoord T a ξ₀.1 o)).det| ≠ 0 := by
    obtain ⟨E, hE⟩ := ((𝒟.metric T.configuration.time).frame_isSmoothOn a).isInvertible _ hU
    rw [← hE, abs_ne_zero]
    exact E.toLinearEquiv.isUnit_det'.ne_zero
  have h5 := (h.tendsto_scale_div.pow 5).inv₀ (pow_ne_zero 5 h.scale_pos.ne')
  cases o with
  | none =>
    have := hρ.mul (((hd hb).inv₀ hne).mul h5)
    simpa [scaleOrOne, Frame.volumeDensity, div_eq_mul_inv, BubbleTree.localModel, basePointCoord] using this
  | some v =>
    have hv := h.basePoint_converges.1
    have hn := norm_spinFrame_changeCharts H hv
    rw [spinFrame_changeCharts H hv] at hn
    have e1 : (T.localModel 𝒟.metric C a (some v)).frame.volumeDensity ξ₀.1 = 1 := by
      have := det_leftRightMulCLM hn.1 hn.2
      simp only at this
      simp [BubbleTree.localModel, Frame.volumeDensity, this]
    have := hρ.mul (((hd (tendsto_vertexCoord_chart_basePoint H hv)).mul ((hd hb).inv₀ hne)).mul h5)
    rw [mul_inv_cancel₀ hne] at this
    rw [e1, div_eq_mul_inv]
    refine this.congr fun n => ?_
    simp only [scaleOrOne, Frame.volumeDensity, Option.map_some, Option.getD_some, Function.comp, div_pow, inv_div]
    ring

end MonopoleEquations.RescaledTreeConvergence
