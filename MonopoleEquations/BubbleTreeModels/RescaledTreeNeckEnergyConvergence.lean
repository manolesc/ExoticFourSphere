import MonopoleEquations.BubbleTreeModels.RescaledTreeNodeWeightsSubtreeEnergy
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations.RescaledTreeConvergence
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [MeasurableSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}
  {ι : Type} {l : Filter ι} {B : LiftedPrincipalBundle P 𝒜} {hB : GaugeEquivalentOffFinite B B} {𝒟 : DeformationPath B} {p : ThickeningChoice 𝒜 r s V} {ε₀ : ℝ}
  {k : ℕ} {z : ι → StabilizedConfiguration 𝒜 r s V p.numWords} {χ : ι → Fin k → ThickenedTargetSpace 𝒜 V p.numWords} {T : BubbleTree B p.numWords k} {S : Finset X}
  {g : ι → 𝒜.LocalFamily (GaugeAmbientAlgebra r s)} {m : X → GaugeFactor r s → ℕ} {lam : Fin T.numVertices → ι → ℝ}
  {ch : Fin 𝒜.numCharts → Fin T.numVertices → Fin 𝒜.numCharts} {zv : Fin 𝒜.numCharts → Fin T.numVertices → ι → RealFourSpace}
  {gv : Fin 𝒜.numCharts → Fin T.numVertices → ι → RealFourSpace → GaugeAmbientAlgebra r s}

variable (l hB 𝒟 z χ T lam ch zv) in
def EnergyConvergesRescaled (C : ChartCutoffs 𝒜) : Prop := ∀ (a : Fin 𝒜.numCharts) (o : Option (Fin T.numVertices)) (y : ι → RealFourSpace) (μ : ι → ℝ) (Y0 : RealFourSpace)
  (Λ0 : ℝ) (φ : RealFourSpace → ℝ), IsContinuousTestFunction φ → (∀ᶠ n in l, C.innerCutoff a (y n) ≠ 0) → TendstoInRescaledChart l 𝒟 z T lam ch zv a y Y0 o →
  0 < Λ0 → Tendsto (fun n => μ n / scaleOrOne lam o n) l (𝓝 Λ0) →
  Tendsto (fun n => ((BubbleTree.ofStabilizedConfiguration ⟨B, hB⟩ (z n) (χ n)).localModel 𝒟.metric C a none).energyFunctional fun u =>
      φ (((BubbleTree.ofStabilizedConfiguration ⟨B, hB⟩ (z n) (χ n)).localModel 𝒟.metric C a none).rescaledCoord (y n) (μ n) u)) l
    (𝓝 ((T.localModel 𝒟.metric C a o).energyFunctional fun u => φ ((T.localModel 𝒟.metric C a o).rescaledCoord Y0 Λ0 u)))

theorem tendsto_leftRightMulCLM_star {q : ι → ℍ} {q0 : ℍ} {v : ι → RealFourSpace} {v₀ : RealFourSpace} (hq : Tendsto q l (𝓝 q0))
    (hv : Tendsto v l (𝓝 v₀)) :
    Tendsto (fun n => leftRightMulCLM (star (q n)) 1 (v n)) l (𝓝 (leftRightMulCLM (star q0) 1 v₀)) :=
  Tendsto.comp (g := fun w : ℍ × RealFourSpace => leftRightMulCLM (star w.1) 1 w.2) (f := fun n => (q n, v n))
    (continuous_leftRightMulCLM_star_one_apply.tendsto (q0, v₀)) (hq.prodMk_nhds hv)

section
variable {N : ℕ} (B' : B.EquivalentOffFinite) (z : StabilizedConfiguration 𝒜 r s V N) (χ : Fin k → ThickenedTargetSpace 𝒜 V N) (M : ℝ → CompatibleMetric B) (C : ChartCutoffs 𝒜)
  (σ : BubbleTreeShape 𝒜) (θ : σ.ParameterSpace r s) (i : Fin σ.numNodes)
omit [MeasurableSpace X]
theorem parentVertex_ofStabilizedConfiguration : (BubbleTree.ofStabilizedConfiguration B' z χ).parentVertex σ (fun _ => none) i = none := by
  unfold BubbleTree.parentVertex; cases σ.parent i <;> rfl
theorem scaleRatio_ofStabilizedConfiguration : (BubbleTree.ofStabilizedConfiguration B' z χ).scaleRatio σ (fun _ => none) θ i = (θ.2 i).2.1 / BubbleTree.parentScale σ θ i := by
  simp [BubbleTree.scaleRatio, parentVertex_ofStabilizedConfiguration]
theorem footPoint_ofStabilizedConfiguration : (BubbleTree.ofStabilizedConfiguration B' z χ).footPoint σ (fun _ => none) θ i = (θ.2 i).1 := by
  simp [BubbleTree.footPoint, BubbleTree.neckCrossingVertex, parentVertex_ofStabilizedConfiguration]
theorem neckEnergy_ofStabilizedConfiguration : (BubbleTree.ofStabilizedConfiguration B' z χ).neckEnergy M C σ (fun _ => none) θ i =
    ((BubbleTree.ofStabilizedConfiguration B' z χ).localModel M C (σ.chartIndex i) none).localMass (θ.2 i).1 (BubbleTree.parentScale σ θ i / σ.bound) -
    ((BubbleTree.ofStabilizedConfiguration B' z χ).localModel M C (σ.chartIndex i) none).localMass (θ.2 i).1 (σ.bound * (θ.2 i).2.1) := by
  simp only [BubbleTree.neckEnergy, parentVertex_ofStabilizedConfiguration, footPoint_ofStabilizedConfiguration]
theorem isAdmissible_ofStabilizedConfiguration : (BubbleTree.ofStabilizedConfiguration B' z χ).IsParentCompatible σ (fun _ => none) := fun i => .inl (parentVertex_ofStabilizedConfiguration B' z χ σ i).symm
end

theorem basePointCoord_attachingPointInChart (a : Fin 𝒜.numCharts) (c : Fin T.numVertices) (h : ∀ u, T.parent c = some u → T.basePoint c = T.basePoint u) :
    basePointCoord T a (T.attachingPointInChart a c) (T.parent c) = 𝒜.chart a (T.basePoint c) := by
  cases hc : T.parent c with
  | none => simp [basePointCoord, BubbleTree.attachingPointInChart, hc]
  | some u => simp [basePointCoord, h u hc]

variable (H : TendstoBubbleTreeInAllCharts l hB 𝒟 p ε₀ z χ T S g m lam ch zv gv) {C : ChartCutoffs 𝒜} {σ : BubbleTreeShape 𝒜}
  {as : Fin σ.numNodes → Option (Fin T.numVertices)} {θ : ι → σ.ParameterSpace r s} {θ₀ : σ.ParameterSpace r s} (hσ : σ.IsAdmissible)
  (nd : ∀ i, IsConvergingNode l 𝒟 z T lam ch zv (σ.chartIndex i) (fun n => (θ n).2 i) (θ₀.2 i) (as i))
  (hρ : ∀ i, C.innerCutoff (σ.chartIndex i) (basePointCoord T (σ.chartIndex i) (θ₀.2 i).1 (as i)) ≠ 0)

include nd in
theorem parentScale_pos_and_tendsto (i : Fin σ.numNodes) : 0 < BubbleTree.parentScale σ θ₀ i ∧
    Tendsto (fun n => BubbleTree.parentScale σ (θ n) i / scaleOrOne lam (T.parentVertex σ as i) n) l (𝓝 (BubbleTree.parentScale σ θ₀ i)) := by
  unfold BubbleTree.parentScale BubbleTree.parentVertex
  cases σ.parent i with
  | none => simpa [scaleOrOne] using tendsto_const_nhds
  | some j => exact ⟨(nd j).scale_pos, (nd j).tendsto_scale_div⟩

include H in
theorem eventually_pos_of_tendsto_div_scaleOrOne (a : Fin 𝒜.numCharts) {μ : ι → ℝ} {Λ : ℝ} {o} (h0 : 0 < Λ)
    (h : Tendsto (fun n => μ n / scaleOrOne lam o n) l (𝓝 Λ)) : ∀ᶠ n in l, 0 < μ n :=
  (h.eventually (lt_mem_nhds h0)).mono fun n hn => (div_pos_iff_of_pos_right (scaleOrOne_pos H a o n)).1 hn

include H in
theorem tendsto_div_scaleOrOne_zero_of_tendsto_scale_div (a : Fin 𝒜.numCharts) {μ : ι → ℝ} {Λ : ℝ} {u o} (h : Tendsto (fun n => μ n / scaleOrOne lam (some u) n) l (𝓝 Λ))
    (h' : Tendsto (fun n => lam u n / scaleOrOne lam o n) l (𝓝 0)) :
    Tendsto (fun n => μ n / scaleOrOne lam o n) l (𝓝 0) := by
  have := h.mul h'
  rw [mul_zero] at this
  refine this.congr fun n => ?_
  have : 0 < lam u n := scaleOrOne_pos H a (some u) n
  simp only [scaleOrOne]; field_simp

include H nd hρ in
theorem eventually_innerCutoff_ne_zero (i : Fin σ.numNodes) : ∀ᶠ n in l, C.innerCutoff (σ.chartIndex i) ((θ n).2 i).1 ≠ 0 :=
  (((C.contDiff_innerCutoff_outerCutoff _).1.continuous.tendsto _).comp (tendsto_basePointCoord_of_tendstoInRescaledChart H (nd i).basePoint_converges)).eventually_ne (hρ i)

include H nd hρ in
theorem tendsto_energySpread (hE : EnergyConvergesRescaled l hB 𝒟 z χ T lam ch zv C) (i : Fin σ.numNodes) :
    Tendsto (fun n => ((BubbleTree.ofStabilizedConfiguration ⟨B, hB⟩ (z n) (χ n)).localModel 𝒟.metric C (σ.chartIndex i) none).energySpread ((θ n).2 i).1
      ((θ n).2 i).2.1) l (𝓝 ((T.localModel 𝒟.metric C (σ.chartIndex i) (as i)).energySpread (θ₀.2 i).1 (θ₀.2 i).2.1)) := by
  have key := fun φ hφ => hE (σ.chartIndex i) (as i) _ _ _ _ φ hφ (eventually_innerCutoff_ne_zero H nd hρ i) (nd i).basePoint_converges (nd i).scale_pos (nd i).tendsto_scale_div
  exact ((key _ isContinuousTestFunction_unitBallBump).mul (key _ (isContinuousTestFunction_unitBallBump_mul (f := fun w => ‖w‖ ^ 2) (by fun_prop)))).sub
    (tendsto_finsetSum _ fun j _ => (key _ (isContinuousTestFunction_unitBallBump_mul (f := fun w => w j) (by fun_prop))).pow 2)

include H hσ nd hρ in
theorem tendsto_neckEnergy (hE : EnergyConvergesRescaled l hB 𝒟 z χ T lam ch zv C) (i : Fin σ.numNodes) {F0 : RealFourSpace}
    (hF : TendstoInRescaledChart l 𝒟 z T lam ch zv (σ.chartIndex i) (fun n => ((θ n).2 i).1) F0 (T.parentVertex σ as i)) :
    Tendsto (fun n => (BubbleTree.ofStabilizedConfiguration ⟨B, hB⟩ (z n) (χ n)).neckEnergy 𝒟.metric C σ (fun _ => none) (θ n) i) l
      (𝓝 ((T.localModel 𝒟.metric C (σ.chartIndex i) (T.parentVertex σ as i)).localMass F0 (BubbleTree.parentScale σ θ₀ i / σ.bound) -
        (T.localModel 𝒟.metric C (σ.chartIndex i) (as i)).localMass (θ₀.2 i).1 (σ.bound * (θ₀.2 i).2.1))) := by
  simp only [neckEnergy_ofStabilizedConfiguration]
  have hN : 0 < σ.bound := one_pos.trans_le hσ.1
  refine (hE _ _ _ _ _ _ _ isContinuousTestFunction_unitBallBump (eventually_innerCutoff_ne_zero H nd hρ i) hF (div_pos (parentScale_pos_and_tendsto nd i).1 hN) ?_).sub
    (hE _ _ _ _ _ _ _ isContinuousTestFunction_unitBallBump (eventually_innerCutoff_ne_zero H nd hρ i) (nd i).basePoint_converges (mul_pos hN (nd i).scale_pos) ?_)
  · exact ((parentScale_pos_and_tendsto nd i).2.div_const σ.bound).congr fun n => div_right_comm _ _ _
  · exact ((nd i).tendsto_scale_div.const_mul σ.bound).congr fun n => (mul_div_assoc _ _ _).symm

variable [Fact LeftRightMulIsDoubleCover]

include H nd hρ in
theorem eventually_parentInverseChart_eq {i j : Fin σ.numNodes} (hj : σ.parent i = some j) (hch : σ.chartIndex i = σ.chartIndex j) (o : Option (Fin T.numVertices)) :
    ∀ᶠ n in l, (BubbleTree.ofStabilizedConfiguration ⟨B, hB⟩ (z n) (χ n)).parentInverseChart 𝒟.metric C σ (fun _ => none) (θ n) i ((θ n).2 i).1 =
      (((θ n).2 j).2.1 / scaleOrOne lam o n)⁻¹ • leftRightMulCLM (star (((θ n).2 j).2.2.1.1.1 0)) 1 ((scaleOrOne lam o n)⁻¹ •
        ((𝒟.metric (z n).time).frame (σ.chartIndex j) ((θ n).2 j).1).inverse (((θ n).2 i).1 - ((θ n).2 j).1)) := by
  filter_upwards [eventually_pos_of_tendsto_div_scaleOrOne H (σ.chartIndex j) (nd j).scale_pos (nd j).tendsto_scale_div, eventually_isInvertible_frame_apply (𝒟 := 𝒟) (z := z)
    (outerCutoff_eq_one_of_mem_tsupport_innerCutoff C (subset_tsupport _ (hρ j))).2 (tendsto_basePointCoord_of_tendstoInRescaledChart H (nd j).basePoint_converges)] with n h1 h2
  have h3 := (scaleOrOne_pos H (σ.chartIndex j) o n).ne'
  simp only [BubbleTree.parentInverseChart, hj, hch, Option.map_some, Option.getD_some]
  rw [inverse_linearPart_apply _ _ h1.ne' h2, map_smul, smul_smul]
  congr 1
  field_simp

include H hσ nd hρ in
theorem tendsto_parentInverseChart (i : Fin σ.numNodes) {F0 : RealFourSpace}
    (hF : TendstoInRescaledChart l 𝒟 z T lam ch zv (σ.chartIndex i) (fun n => ((θ n).2 i).1) F0 (T.parentVertex σ as i)) :
    Tendsto (fun n => (BubbleTree.ofStabilizedConfiguration ⟨B, hB⟩ (z n) (χ n)).parentInverseChart 𝒟.metric C σ (fun _ => none) (θ n) i ((θ n).2 i).1) l
      (𝓝 (T.parentInverseChart 𝒟.metric C σ as θ₀ i F0)) := by
  cases hj : σ.parent i with
  | none =>
    simp only [BubbleTree.parentVertex, hj, Option.bind_none] at hF
    simpa [BubbleTree.parentInverseChart, hj, TendstoInRescaledChart] using hF
  | some j =>
    have hch := (hσ.2 i j hj).2
    simp only [BubbleTree.parentVertex, hj, Option.bind_some, hch] at hF
    have hU := (outerCutoff_eq_one_of_mem_tsupport_innerCutoff C (subset_tsupport _ (hρ j))).2
    refine Tendsto.congr' (EventuallyEq.symm (eventually_parentInverseChart_eq H nd hρ hj hch (as j))) ?_
    simp only [BubbleTree.parentInverseChart, hj, hch, Option.map_some, Option.getD_some]
    rw [inverse_linearPart_apply _ _ (nd j).scale_pos.ne' (isInvertible_localModel_frame H C (nd j).basePoint_converges hU)]
    have hc : Continuous fun h : GaugeGroup 1 0 => h.1.1 0 :=
      (continuous_apply 0).comp (continuous_fst.comp continuous_subtype_val)
    have h1 : Tendsto (fun n => ((θ n).2 j).2.2.1.1.1 0) l (𝓝 ((θ₀.2 j).2.2.1.1.1 0)) :=
      (hc.tendsto _).comp (nd j).tendsto_rotation
    exact ((nd j).tendsto_scale_div.inv₀ (nd j).scale_pos.ne').smul (tendsto_leftRightMulCLM_star h1 (tendsto_smul_frame_inverse_sub H C hF (nd j).basePoint_converges hU))

include H hσ nd hρ in
theorem tendsto_weight_trivialTree (hE : EnergyConvergesRescaled l hB 𝒟 z χ T lam ch zv C) (hA : T.IsParentCompatible σ as) (i : Fin σ.numNodes) :
    Tendsto (fun n => nodeCutoffWeight (BubbleTree.ofStabilizedConfiguration ⟨B, hB⟩ (z n) (χ n)) 𝒟.metric C σ (fun _ => none) (θ n) ε₀ i) l
      (𝓝 (nodeCutoffWeight T 𝒟.metric C σ as θ₀ ε₀ i)) := by
  have hl := fun o n => (scaleOrOne_pos H (σ.chartIndex i) o n).ne'
  have key : TendstoInRescaledChart l 𝒟 z T lam ch zv (σ.chartIndex i) (fun n => ((θ n).2 i).1) (T.footPoint σ as θ₀ i) (T.parentVertex σ as i) ∧
      Tendsto (fun n => ((θ n).2 i).2.1 / scaleOrOne lam (T.parentVertex σ as i) n) l
        (𝓝 (T.scaleRatio σ as θ₀ i * BubbleTree.parentScale σ θ₀ i)) := by
    by_cases e : as i = T.parentVertex σ as i
    · simp only [BubbleTree.footPoint, BubbleTree.neckCrossingVertex, BubbleTree.scaleRatio, if_pos e, Option.map_none, Option.getD_none]
      rw [div_mul_cancel₀ _ (parentScale_pos_and_tendsto nd i).1.ne', ← e]
      exact ⟨(nd i).basePoint_converges, (nd i).tendsto_scale_div⟩
    · obtain ⟨c, hc, hp⟩ := (hA i).resolve_left e
      simp only [BubbleTree.footPoint, BubbleTree.neckCrossingVertex, BubbleTree.scaleRatio, if_neg e]
      have h := nd i
      rw [hc] at h ⊢
      rw [zero_mul, ← hp]
      exact ⟨tendstoInRescaledChart_parent H h.basePoint_converges, tendsto_div_scaleOrOne_zero_of_tendsto_scale_div H (σ.chartIndex i) h.tendsto_scale_div (tendsto_scale_div_scaleOrOne_parent_zero H (σ.chartIndex i) c)⟩
  have hr : Tendsto (fun n => ((θ n).2 i).2.1 / BubbleTree.parentScale σ (θ n) i) l (𝓝 (T.scaleRatio σ as θ₀ i)) := by
    have := key.2.div (parentScale_pos_and_tendsto nd i).2 (parentScale_pos_and_tendsto nd i).1.ne'
    rw [mul_div_cancel_right₀ _ (parentScale_pos_and_tendsto nd i).1.ne'] at this
    exact this.congr fun n => div_div_div_cancel_right₀ (hl _ n) _ _
  simp only [nodeCutoffWeight, scaleRatio_ofStabilizedConfiguration, footPoint_ofStabilizedConfiguration]
  exact (((tendsto_const_nhds.sub (((continuous_smoothStepDown _ _).tendsto _).comp
    ((tendsto_energySpread H nd hρ hE i).const_mul _))).mul (((continuous_smoothStepDown _ _).tendsto _).comp hr)).mul
    ((continuous_unitBallBump.tendsto _).comp ((tendsto_parentInverseChart H hσ nd hρ i key.1).const_smul _))).mul
    (((continuous_smoothStepDown _ _).tendsto _).comp (tendsto_neckEnergy H hσ nd hρ hE i key.1))

end MonopoleEquations.RescaledTreeConvergence
