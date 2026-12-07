import MonopoleEquations.ControlledCharts.TubeChartImageVolume
open scoped Topology Real ENNReal ContDiff
open Set Metric Filter MeasureTheory FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.FaceVolumeFiniteness
open MonopoleEquations.BubbleGluing

theorem contDiffAt_of_isSmoothLocalDiffeomorphAt {φ : ComplexTwoSpace → ComplexTwoSpace} {p : ComplexTwoSpace} (h : IsSmoothLocalDiffeomorphAt φ p) : ContDiffAt ℝ ∞ φ p :=
  contMDiffAt_iff_contDiffAt.1 h.contMDiffAt

theorem continuousOn_potential_zero_genericLocus (c : ConstantChoice)
    (hPot : ∀ t : ℝ, 0 ≤ t → IsOpen (c.potentialDomain t) ∧ IsOpen (c.enlargedRegion t) ∧ c.potentialDomain t ⊆ c.enlargedRegion t ∧
      ∀ u ∈ c.enlargedRegion t, IsSmoothNear (fun z : ℝ × ComplexTwoSpace => c.potential z.1 z.2) (t, u)) :
    ContinuousOn (c.potential 0) genericLocus := by
  intro u hu
  have hu' : u ∈ c.enlargedRegion 0 := ⟨hu, fun D => ⟨by norm_num, fun j _ => by norm_num⟩⟩
  have h := ((hPot 0 le_rfl).2.2.2 u hu').self_of_nhds.continuousAt
  have h2 : ContinuousAt (fun v : ComplexTwoSpace => ((0 : ℝ), v)) u := by fun_prop
  exact (h.comp h2).continuousWithinAt

end MonopoleEquations.FaceVolumeFiniteness

namespace MonopoleEquations.BubbleGluing
open MonopoleEquations.FaceVolumeFiniteness

theorem finiteInitialVolume [Fact LIntegralProductFormulas] [Fact DepthFunctionProperties] [Fact TubeDepthProperties] [Fact PullbackPotentialEqTubeModel] [Fact PotentialsSmooth]
    [Fact FiniteBaseVolume] : FiniteInitialVolume := by
  filter_upwards [(Fact.out : DepthFunctionProperties), (Fact.out : TubeDepthProperties), (Fact.out : PullbackPotentialEqTubeModel), (Fact.out : PotentialsSmooth),
    (Fact.out : FiniteBaseVolume)] with c hDB hLam hMod hPot hBase
  obtain ⟨hPc, -, hA1, -, -, -, -, -, -, hD⟩ := hDB
  set S : ℝ := |c.terminalDepth| + 2 * |c.initialDepth| + 5 with hS
  have hS0 : 0 ≤ S := by positivity
  have hS3 : c.terminalDepth + 1 ≤ S := by linarith [le_abs_self c.terminalDepth, abs_nonneg c.initialDepth]
  have hS1 : 2 * c.initialDepth + 3 ≤ S := by linarith [abs_nonneg c.terminalDepth, le_abs_self c.initialDepth]
  let K : Set ComplexTwoSpace := {u ∈ genericLocus | ∀ D, c.depth D u ≤ S}
  let s : TubeFace → Set ComplexTwoSpace := fun D => c.deepLocus D ∩ (fun p => c.depth D (tubeChart c.parameters D p)) ⁻¹' Ioi S
  have hsub : genericLocus ⊆ K ∪ ⋃ D, tubeChart c.parameters D '' s D := by
    intro u hu
    by_cases h : ∀ D, c.depth D u ≤ S
    · exact Or.inl ⟨hu, h⟩
    simp only [not_forall, not_le] at h
    obtain ⟨D, hDu⟩ := h
    obtain ⟨p, hp, rfl⟩ := ((hLam D).1 u hu).2.2.1 (by linarith)
    exact Or.inr (mem_iUnion.2 ⟨D, p, ⟨hp, hDu⟩, rfl⟩)
  have hK : ∫⁻ u in K, ENNReal.ofReal (Real.exp (c.potential 0 u)) < ⊤ := by
    have hKc : IsCompact K := (hLam .vertical).2.2 S
    have hc : ContinuousOn (fun u => Real.exp (c.potential 0 u)) K :=
      Real.continuous_exp.comp_continuousOn ((continuousOn_potential_zero_genericLocus c (hPot.2.1)).mono fun u hu => hu.1)
    exact (hc.integrableOn_compact hKc).lintegral_lt_top
  have hF : ∀ D, ∫⁻ u in tubeChart c.parameters D '' s D, ENNReal.ofReal (Real.exp (c.potential 0 u)) < ⊤ := by
    intro D
    obtain ⟨-, hdom, -, hDeepO, -, -⟩ := hD D
    obtain ⟨-, hmaps, hinj, hloc⟩ := hPc.tubesAreOpenCharts D
    have hdomD : ∀ p ∈ c.deepLocus D, p ∈ tubeDomain c.parameters D := fun p hp =>
      (hdom p hp.1 hp.2.1 hp.2.2.1 (by linarith [hp.2.2.2])).1
    have hcont : ContinuousOn (fun p => c.depth D (tubeChart c.parameters D p)) (c.deepLocus D) := by
      intro p hp
      have ht := (contDiffAt_of_isSmoothLocalDiffeomorphAt (hloc p (hdomD p hp))).continuousAt
      have hl := ((hLam D).1 (tubeChart c.parameters D p) (hmaps (hdomD p hp))).1.self_of_nhds.continuousAt
      exact (hl.comp ht).continuousWithinAt
    refine lintegral_exp_potential_image_tubeChart_lt_top c D S hA1 hS0 hS3 (hMod 0 D) (hBase D) (s D)
      (hcont.isOpen_inter_preimage hDeepO isOpen_Ioi) ?_ ?_ ?_
    · intro p hp
      refine ⟨hp.1, ?_⟩
      have := ((hLam D).2.1 p hp.1).1
      have h2 : S < c.depth D (tubeChart c.parameters D p) := hp.2
      linarith
    · intro p hp
      exact (contDiffAt_of_isSmoothLocalDiffeomorphAt (hloc p (hdomD p hp.1))).differentiableAt (by simp)
    · exact hinj.mono fun p hp => hdomD p hp.1
  calc ∫⁻ u in genericLocus, ENNReal.ofReal (Real.exp (c.potential 0 u))
      ≤ ∫⁻ u in K ∪ ⋃ D, tubeChart c.parameters D '' s D, ENNReal.ofReal (Real.exp (c.potential 0 u)) := lintegral_mono_set hsub
    _ ≤ (∫⁻ u in K, ENNReal.ofReal (Real.exp (c.potential 0 u))) +
          ∫⁻ u in ⋃ D, tubeChart c.parameters D '' s D, ENNReal.ofReal (Real.exp (c.potential 0 u)) := lintegral_union_le _ _ _
    _ ≤ (∫⁻ u in K, ENNReal.ofReal (Real.exp (c.potential 0 u))) +
          ∑' D, ∫⁻ u in tubeChart c.parameters D '' s D, ENNReal.ofReal (Real.exp (c.potential 0 u)) := by
        gcongr; exact lintegral_iUnion_le _ _
    _ < ⊤ := by
        rw [tsum_fintype]
        exact ENNReal.add_lt_top.2 ⟨hK, ENNReal.sum_lt_top.2 fun D _ => hF D⟩

instance instFactGluedVolumeFormula
    [Fact LIntegralProductFormulas] [Fact DepthFunctionProperties] [Fact TubeDepthProperties] [Fact PullbackPotentialEqTubeModel] [Fact PotentialsSmooth] [Fact FiniteBaseVolume] :
    Fact FiniteInitialVolume := ⟨finiteInitialVolume⟩

end MonopoleEquations.BubbleGluing
