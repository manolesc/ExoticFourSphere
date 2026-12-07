import MonopoleEquations.ThickenedFiniteIndexSystems.SliceTransport
open scoped Topology ContDiff
open Filter Set
noncomputable section
namespace MonopoleEquations
open ParametrizedGaugeSystem EquivariantCutoffSection SliceTransport

theorem existsKernelSectionThrough_holds [Fact HasLocalSlices] [Fact LocallyProperModGauge] [Fact OperationsPreserveAdmissibility] [Fact OrthonormalFrameProperties] : ExistsKernelSectionThrough := by
  intro X Y L L' G _ _ _ _ _ _ _ _ _ _ _ _ _ 𝒢 hv Λ H _ _ _ _ _ _ Θ r hΘ ha z₀ hz₀ ξ₀ hξ₀
  obtain ⟨hfr1, hfr2, -⟩ := (Fact.out : OrthonormalFrameProperties) X Y L L' G 𝒢 hv Λ H Θ r hΘ
  obtain ⟨Nφ, φ, hNo, hz₀mem, hNO, hφs, hφf⟩ := hfr1 z₀ hz₀.2
  obtain ⟨N, ξ, s, hNN, hs⟩ := (Fact.out : HasLocalSlices) X Y L L' G 𝒢 hv z₀ hz₀.1.1 Nφ (hNo.mem_nhds hz₀mem)
  obtain ⟨-, C, -, -, -, -, hC, hCN, -, ⟨ρ, hρ, hρC⟩, hp⟩ := (Fact.out : LocallyProperModGauge) X Y L L' G 𝒢
    ((Fact.out : OperationsPreserveAdmissibility) X Y L L' G 𝒢 hv).1 z₀ hz₀.1.1 N (hs.isOpen.mem_nhds hs.basepoint_mem)
  obtain ⟨b, hb, hb1, hb0⟩ := exists_contDiff_bump_eq_one_support_closedBall ha.hasSmoothBumpFunction z₀ hρ
  set c := Θ.frameCoordinates z₀.1 (φ z₀) ξ₀ with hc
  set f : ℝ × X → Λ := fun w => b w • φ w c with hf
  have htr : ∀ g, 𝒢.ActsTrivially g → Θ.extensionAction g = 1 := fun g h => (hΘ.actions_eq_one_of_actsTrivially g h).1
  have hfs : ∀ w ∈ N, ContDiffAt ℝ ∞ f w := fun w hw =>
    hb.contDiffAt.smul ((hφs.contDiffAt (hNo.mem_nhds (hNN hw))).clm_apply contDiffAt_const)
  have hfk : ∀ t x, (t, x) ∈ N → Θ.kernelOperator t x (f (t, x)) = 0 := fun t x hw => by
    have h1 := (hφf (t, x) (hNN hw)).1
    have h2 : φ (t, x) c ∈ (Θ.kernelOperator t x).ker := by rw [← h1]; exact ⟨c, rfl⟩
    have h3 : Θ.kernelOperator t x (φ (t, x) c) = 0 := h2
    simp only [f, map_smul, h3, smul_zero]
  set D : Set (ℝ × X) := {w | f w ≠ 0 ∧ 𝒢.gaugeFixing z₀.1 z₀.2 (w.2 - z₀.2) = 0} with hD
  have hDb : ∀ w ∈ D, b w ≠ 0 := fun w hw h0 => hw.1 (by simp only [f, h0, zero_smul])
  have hDC : D ⊆ C := fun w hw => hρC w (hb0 w (hDb w hw)) hw.2
  have hzero : ∀ z, z ∉ closure (saturation 𝒢 D) →
      (fun z : ℝ × X => transportFromSlice 𝒢 Θ z₀ N f z.1 z.2) =ᶠ[𝓝 z] fun _ => 0 := fun z hz => by
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hz] with w hw
    by_contra h
    exact hw (subset_closure (mem_saturation_of_transportFromSlice_ne_zero hv htr hs f h))
  refine ⟨transportFromSlice 𝒢 Θ z₀ N f, Θ.domain ∩ (saturation 𝒢 N ∪ (closure (saturation 𝒢 D))ᶜ),
    ⟨⟨hΘ.isOpen_domain.inter ((isOpen_saturation hv hs.isOpen).union isClosed_closure.isOpen_compl), ?_⟩,
      inter_subset_left, ?_, fun t x g _ => transportFromSlice_action hv htr hs f t x g,
      fun t x _ => kernelOperator_transportFromSlice_eq_zero hv htr hs hΘ.kernelOperator_equivariant (hNN.trans hNO) hfk t x⟩, ?_, ?_⟩
  · rintro t x g ⟨h1, h2 | h2⟩
    · exact ⟨hΘ.action_mem_domain _ _ _ h1, Or.inl (action_mem_saturation hv g h2)⟩
    · refine ⟨hΘ.action_mem_domain _ _ _ h1, Or.inr fun h => h2 ?_⟩
      have := action_mem_closure_saturation hv g⁻¹ h
      rwa [action_inv_action hv] at this
  · rintro z ⟨-, h | h⟩
    · exact (contDiffAt_transportFromSlice hv hΘ.contDiff_extensionAction_expMap htr hs hfs h).contDiffWithinAt
    · exact (contDiffAt_const.congr_of_eventuallyEq (hzero z h)).contDiffWithinAt
  · rintro z ⟨hz, hzO⟩
    refine ⟨hzO, ?_⟩
    by_cases h : z ∈ closure (saturation 𝒢 D)
    · obtain ⟨g, hg⟩ := mem_saturation_of_mem_closure_saturation hv ha hDC (fun w hw => hb0 w (hDb w hw)) hC (fun w hw => (hCN hw).2)
        hp hz h
      exact Or.inl ⟨g, (hCN hg).1⟩
    · exact Or.inr h
  · have := transportFromSlice_action_of_mem (Θ := Θ) hv htr hs f (t := z₀.1) (x := z₀.2) 1 hs.basepoint_mem (by simp)
    rw [hv.act_one, map_one] at this
    rw [this]
    show b z₀ • φ z₀ c = ξ₀
    rw [hb1, one_smul]
    exact ((hfr2 z₀.1 z₀.2 (φ z₀) hz₀.2 (hφf z₀ hz₀mem)).2.1 ξ₀ hξ₀).1

instance instFactKernelBundleLocalSections
    [Fact HasLocalSlices] [Fact LocallyProperModGauge] [Fact OperationsPreserveAdmissibility] [Fact OrthonormalFrameProperties] : Fact ExistsKernelSectionThrough := ⟨existsKernelSectionThrough_holds⟩

end MonopoleEquations
