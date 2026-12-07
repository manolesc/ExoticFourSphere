import MonopoleEquations.BubbleTreeModels.ChartCoverMonotonicity
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace CountableChartCover
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem countableCover_of_forall_hasChart {P : QuaternionicRepresentation r s V} (hST : SmoothConvergenceSecondCountable) (j : ℕ) (Q : TwoChartConnection r s → Prop)
    (hch : ∀ v : TwoChartConnection r s, v.IsSmoothAntiSelfDual → Q v → ∃ d, d ≤ j ∧ v.HasBoundedDistortionLocalChart P Q d) : BubbleCountableDistControlledCover P Q j := by
  obtain ⟨τg, hτg, hg⟩ := hST (GaugeAmbientAlgebra r s) ({0}ᶜ : Set RealFourSpace) isOpen_compl_singleton
  obtain ⟨τA, hτA, hA⟩ := hST (CotangentTensor (InfinitesimalGaugeAlgebra r s)) (univ : Set RealFourSpace) isOpen_univ
  letI : TopologicalSpace {f : RealFourSpace → GaugeAmbientAlgebra r s // ContDiffOn ℝ ∞ f {0}ᶜ} := τg
  letI : TopologicalSpace {f : RealFourSpace → CotangentTensor (InfinitesimalGaugeAlgebra r s) // ContDiffOn ℝ ∞ f univ} := τA
  have : SecondCountableTopology {f : RealFourSpace → GaugeAmbientAlgebra r s // ContDiffOn ℝ ∞ f {0}ᶜ} := hτg
  have : SecondCountableTopology {f : RealFourSpace → CotangentTensor (InfinitesimalGaugeAlgebra r s) // ContDiffOn ℝ ∞ f univ} := hτA
  let φ : {v : TwoChartConnection r s // v.IsSmoothAntiSelfDual ∧ Q v} → {f : RealFourSpace → GaugeAmbientAlgebra r s // ContDiffOn ℝ ∞ f {0}ᶜ} ×
      {f : RealFourSpace → CotangentTensor (InfinitesimalGaugeAlgebra r s) // ContDiffOn ℝ ∞ f univ} × {f : RealFourSpace → CotangentTensor (InfinitesimalGaugeAlgebra r s) // ContDiffOn ℝ ∞ f univ} :=
    fun v => (⟨v.1.clutchingMap, v.2.1.isClutchingMap.1⟩, ⟨v.1.potential, v.2.1.contDiff_potential.contDiffOn⟩, ⟨v.1.potentialAtInfinity, v.2.1.contDiff_potentialAtInfinity.contDiffOn⟩)
  choose d hd hchart using fun v : {v : TwoChartConnection r s // v.IsSmoothAntiSelfDual ∧ Q v} => hch v.1 v.2.1 v.2.2
  unfold TwoChartConnection.HasBoundedDistortionLocalChart at hchart
  choose m D c o hbd hok hA0 hA1 ho hmass hloc using hchart
  have hN : ∀ v : {v : TwoChartConnection r s // v.IsSmoothAntiSelfDual ∧ Q v}, ∃ N, IsOpen N ∧ φ v ∈ N ∧
      ∀ w : {v : TwoChartConnection r s // v.IsSmoothAntiSelfDual ∧ Q v}, φ w ∈ N → ∃ x ∈ D v, ∃ h0 h1, w.1.BasedIsomorphism (c v x) h0 h1 := by
    intro v
    by_contra hne
    push_neg at hne
    let F : Filter {v : TwoChartConnection r s // v.IsSmoothAntiSelfDual ∧ Q v} :=
      comap φ (𝓝 (φ v)) ⊓ 𝓟 {w | ∀ x ∈ D v, ∀ h0 h1, ¬ w.1.BasedIsomorphism (c v x) h0 h1}
    have hF : F.NeBot := by
      rw [inf_principal_neBot_iff]
      intro U hU
      obtain ⟨t, ht, htU⟩ := mem_comap.1 hU
      obtain ⟨N, hNt, hNo, hvN⟩ := mem_nhds_iff.1 ht
      obtain ⟨w, hw, hbad⟩ := hne N hNo hvN
      exact ⟨w, htU (hNt hw), hbad⟩
    let l : Ultrafilter {v : TwoChartConnection r s // v.IsSmoothAntiSelfDual ∧ Q v} := Ultrafilter.of F
    have hl : (l : Filter {v : TwoChartConnection r s // v.IsSmoothAntiSelfDual ∧ Q v}) ≤ F := Ultrafilter.of_le F
    have ht : Tendsto φ l (𝓝 (φ v)) := tendsto_iff_comap.2 (hl.trans inf_le_left)
    have hev := hloc v _ l (fun w => w.1) (Eventually.of_forall fun w => w.2)
      (hg _ l (fun w => (φ w).1) (φ v).1 ((continuous_fst.tendsto _).comp ht))
      (hA _ l (fun w => (φ w).2.1) (φ v).2.1
        (((continuous_fst.comp continuous_snd).tendsto _).comp ht))
      (hA _ l (fun w => (φ w).2.2) (φ v).2.2
        (((continuous_snd.comp continuous_snd).tendsto _).comp ht))
    have hbad : ∀ᶠ w in (l : Filter {v : TwoChartConnection r s // v.IsSmoothAntiSelfDual ∧ Q v}), ∀ x ∈ D v, ∀ h0 h1, ¬ w.1.BasedIsomorphism (c v x) h0 h1 :=
      hl (mem_inf_of_right (mem_principal_self _))
    obtain ⟨w, ⟨x, hx, h0, h1, hi⟩, hb⟩ := (hev.and hbad).exists
    exact hb x hx h0 h1 hi
  choose N hNo hvN hNw using hN
  obtain ⟨T, hTc, hTU⟩ := TopologicalSpace.isOpen_iUnion_countable N hNo
  have : Countable T := hTc.to_subtype
  refine ⟨T, inferInstance, fun i => m i.1, fun i => i.1.1.clutchingMap, fun i => zeroExtend (d i.1) j '' D i.1,
    fun i ζ => c i.1 (projFirstCoordsCLM _ _ (hd i.1) ζ), fun i ζ => o i.1 (projFirstCoordsCLM _ _ (hd i.1) ζ), ?_, ?_⟩
  · intro i
    refine ⟨?_, uniformlyContinuousFamily_image_comp_of_leftInverse (hA0 i.1) _ _ _ (projFirstCoordsCLM _ _ (hd i.1)).lipschitz fun x _ => proj_embed_eq _ x,
      uniformlyContinuousFamily_image_comp_of_leftInverse (hA1 i.1) _ _ _ (projFirstCoordsCLM _ _ (hd i.1)).lipschitz fun x _ => proj_embed_eq _ x,
      fun k => uniformlyContinuousFamily_image_comp_of_leftInverse (ho i.1 k) _ _ _ (projFirstCoordsCLM _ _ (hd i.1)).lipschitz fun x _ => proj_embed_eq _ x, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩
      simp only [proj_embed_eq]
      exact hok i.1 x hx
    · obtain ⟨C, hC⟩ := hmass i.1
      refine ⟨C * ‖projFirstCoordsCLM _ _ (hd i.1)‖₊, hC.comp (projFirstCoordsCLM _ _ (hd i.1)).lipschitz.lipschitzOnWith ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      simpa [proj_embed_eq] using hx
  · intro v hv hQ
    let w : {v : TwoChartConnection r s // v.IsSmoothAntiSelfDual ∧ Q v} := ⟨v, hv, hQ⟩
    have hw : φ w ∈ ⋃ i ∈ T, N i := hTU ▸ mem_iUnion.2 ⟨w, hvN w⟩
    simp only [mem_iUnion] at hw
    obtain ⟨i, hiT, hwi⟩ := hw
    obtain ⟨x, hx, h0, h1, hiso⟩ := hNw i w hwi
    refine ⟨⟨i, hiT⟩, zeroExtend (d i) j x, ⟨x, hx, rfl⟩, h0, h1, ?_⟩
    simpa only [proj_embed_eq] using hiso

end CountableChartCover

theorem bubbleCountableDistControlledCover_holds [Fact SmoothConvergenceSecondCountable] [Fact CentredConnectionChartsExist] : ExistsBubbleCountableCovers := by
  intro r s V _ _ _ P τ hP j
  have hC := (Fact.out : CentredConnectionChartsExist) r s V P τ hP
  constructor
  · apply CountableChartCover.countableCover_of_forall_hasChart Fact.out j
    rintro v hv ⟨hm, hc, hd⟩
    obtain ⟨d, hd5, hch⟩ := (hC v hv hm hc).1
    exact ⟨d, by omega, CountableChartCover.hasBoundedDistortionLocalChart_mono hch fun w _ hw => hw.2.1⟩
  · refine CountableChartCover.bubbleCountableDistControlledCover_mono (CountableChartCover.bubbleCountableDistControlledCover_iUnion (κ := ℚ × ℚ × Fin 3 × GaugeAlgebraBasisIndex r s) (P := P) (j := j)
      (fun k v => 0 < v.energy ∧ v.IsCentred ∧ v.codiffSelfDualKernelDim = j + 6 ∧ 0 < k.1 ∧ v.HasAxisFieldComponent k.1 k.2.1 k.2.2.1 k.2.2.2 ∧
        v.IsRotationRegularAt k.1 k.2.2.1 k.2.2.2)
      (fun k => CountableChartCover.countableCover_of_forall_hasChart Fact.out j _ fun v hv hq => ?_)) ?_
    · obtain ⟨hm, hc, hd, hρ, hr, hrr⟩ := hq
      obtain ⟨d, hd6, hch⟩ := (hC v hv hm hc).2 k.1 k.2.1 k.2.2.1 k.2.2.2 hρ hr hrr
      exact ⟨d, by omega, CountableChartCover.hasBoundedDistortionLocalChart_mono hch fun w _ hw => ⟨hw.2.1, hw.2.2.2.2.1⟩⟩
    · rintro v _ ⟨hm, hc, hd, ρ, q, a, α, hρ, hr, hrr⟩
      exact ⟨(ρ, q, a, α), hm, hc, hd, hρ, hr, hrr⟩

instance instFactVertexChartsCover [Fact SmoothConvergenceSecondCountable] [Fact CentredConnectionChartsExist] : Fact ExistsBubbleCountableCovers :=
  ⟨bubbleCountableDistControlledCover_holds⟩

end MonopoleEquations
