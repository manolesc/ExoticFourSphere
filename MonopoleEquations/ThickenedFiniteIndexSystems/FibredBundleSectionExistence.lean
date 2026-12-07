import MonopoleEquations.ThickenedFiniteIndexSystems.FrameTransitionCharts
open scoped Topology ContDiff
open Filter Set
noncomputable section
namespace MonopoleEquations
open ParametrizedGaugeSystem EquivariantKernelBundle FrameTransitionCharts

theorem existsFibredBundleSectionOfThickening [Fact ThickeningIsAdmissible] [Fact ExistsFramedChart] [Fact PositiveFramedChartsCompatible] [Fact OrthonormalFrameProperties] [Fact OrbitMapOpenSeparated]
    [Fact LiftedChartTransitionsSmooth] : ExistsFibredBundleSectionOfThickening := by
  intro X Y L L' G _ _ _ _ _ _ _ _ _ _ _ _ _ 𝒢 h𝒢 Λ H _ _ _ _ _ _ Θ r hΘ R hR hr D W hD hW hcov
  have hv : (Θ.toGaugeSystem 𝒢).IsAdmissible := ((Fact.out : ThickeningIsAdmissible) X Y L L' G 𝒢 h𝒢 Λ H Θ r hΘ).1
  obtain ⟨-, hπ, hq, -, -, τ, -, hτ⟩ := (Fact.out : OrbitMapOpenSeparated) _ _ _ _ _ _ hv
  have ex : ∀ c : D, ∃ (φ : OpenPartialHomeomorph (Θ.toGaugeSystem 𝒢).orbitZeroSet (ℝ × RealCoordinateSpace r)) (ψ : ℝ × RealCoordinateSpace r → X × Λ)
      (fr : ℝ × RealCoordinateSpace r → RealCoordinateSpace r →L[ℝ] Λ), Θ.IsFramedChart 𝒢 c.1 (W c.1) φ.target ψ fr ∧
      IsFramedOrientedChart Θ 𝒢 R (fun y => τ y.1) φ ψ fr := by
    intro c
    obtain ⟨V, ψ, fr, h1, h2⟩ := ((Fact.out : ExistsFramedChart) X Y L L' G 𝒢 h𝒢 Λ H Θ r hΘ c.1 (hD c.2)
      (W c.1) (hW _ c.2)).2 R hR hr
    obtain ⟨φ, rfl, h3⟩ := exists_openPartialHomeomorph_of_isLiftedChart hπ h1.isLiftedChart h1.center_mem.1
    refine ⟨φ, ψ, fr, h1, h1.isLiftedChart, h1.contDiffOn_frame, h1.isOrthonormalKernelFrame, h2, h3, fun y hy => ?_⟩
    have := h3 _ (φ.map_source hy)
    rw [φ.left_inv hy] at this
    show _ = τ y.1
    rw [this, hτ]
  choose φ ψ fr hF hG using ex
  refine ⟨{
    chartIndexType := D
    chart := φ
    exists_mem_chart_source := ?_
    time := fun y => τ y.1
    chart_fst_eq_time := fun i => (hG i).chart_fst_eq_time
    contDiffOn_chart_trans := fun i j => (contDiffOn_liftedChart_transition_and_det hv (hG j).isLiftedChart (hG i).isLiftedChart (hG j).symm_fst_eq_toOrbitSpace (hG i).symm_fst_eq_toOrbitSpace).1
    transition := fun i j y => frameTransition Θ 𝒢 (τ y.1) (ψ i (φ i y)) (ψ j (φ j y)) (fr i (φ i y)) (fr j (φ j y))
    transition_mem_unitary := ?_
    contDiffOn_transition := fun i j => (hG j).contDiffOn_frameTransition_comp_symm h𝒢 hΘ hv (hG i)
    transition_mul_transition := ?_
    orientation_compatible := fun i j y hy => (hG j).det_fderiv_mul_det_frameTransition_pos h𝒢 hΘ hv hR (hG i) hy.2 hy.1
    localSection := fun i y => Θ.frameCoordinates (τ y.1) (fr i (φ i y)) (ψ i (φ i y)).2
    contDiffOn_localSection := fun i => (hG i).contDiffOn_frameCoordinates_comp_symm h𝒢 hΘ
    localSection_eq_transition_apply := ?_ }, fun i => i.1, ψ, fr, ?_⟩
  · rintro ⟨_, w, hw, rfl⟩
    obtain ⟨g, hg⟩ := hcov w hw
    refine ⟨⟨_, hg⟩, ?_⟩
    have h1 := (hF ⟨_, hg⟩).center_mem
    have h2 := (hG ⟨_, hg⟩).symm_fst_eq_toOrbitSpace _ h1.1
    have h3 : (φ ⟨_, hg⟩).symm (w.1, 0) = ⟨(Θ.toGaugeSystem 𝒢).toOrbitSpace w, w, hw, rfl⟩ := by
      apply Subtype.ext
      rw [h2, h1.2]
      exact ((hq w (w.1, (Θ.toGaugeSystem 𝒢).action w.1 g w.2)).2 ⟨rfl, g, rfl⟩).symm
    rw [← h3]
    exact (φ _).map_target h1.1
  · intro i j y hy
    obtain ⟨g, hg⟩ := (hG i).exists_action_eq hv (hG j) hy.1 hy.2
    exact (frameTransition_mem_unitary_and_comp h𝒢 hΘ hv ((hG j).mem_zeroSet_isFrame_of_mem_source hy.2).1.1 hg ((hG i).mem_zeroSet_isFrame_of_mem_source hy.1).2.1 ((hG j).mem_zeroSet_isFrame_of_mem_source hy.2).2.1).1
  · intro i j l y hy
    obtain ⟨g, hg⟩ := (hG i).exists_action_eq hv (hG j) hy.1.1 hy.1.2
    obtain ⟨g', hg'⟩ := (hG j).exists_action_eq hv (hG l) hy.1.2 hy.2
    exact frameTransition_mul_frameTransition h𝒢 hΘ hv ((hG j).mem_zeroSet_isFrame_of_mem_source hy.1.2).1.1 ((hG l).mem_zeroSet_isFrame_of_mem_source hy.2).1.1 hg hg' ((hG j).mem_zeroSet_isFrame_of_mem_source hy.1.2).2.1
      ((hG l).mem_zeroSet_isFrame_of_mem_source hy.2).2.1
  · intro i j y hy
    obtain ⟨g, hg⟩ := (hG i).exists_action_eq hv (hG j) hy.1 hy.2
    exact frameCoordinates_eq_frameTransition_apply h𝒢 hΘ hv ((hG j).mem_zeroSet_isFrame_of_mem_source hy.2).1 hg ((hG j).mem_zeroSet_isFrame_of_mem_source hy.2).2.1
  · refine ⟨fun i => i.2, hF, fun i => (hG i).isPositivelyOriented, fun i => (hG i).symm_fst_eq_toOrbitSpace, ?_, ?_, ?_⟩
    · intro y z h
      show τ y.1 = _
      rw [h, hτ]
    · intro i v hv'
      show fr i v (Θ.frameCoordinates (τ ((φ i).symm v).1) (fr i (φ i ((φ i).symm v))) (ψ i (φ i ((φ i).symm v))).2) = _
      have := (hG i).param_symm_eq_fst hv'
      rw [this, (φ i).right_inv hv']
      exact apply_frameCoordinates_eq h𝒢 hΘ ((hG i).isLiftedChart.mem_zeroSet v hv') ((hG i).isOrthonormalKernelFrame v hv')
    · intro i j v hv' w hw g e h
      have h1 : (φ i).symm v = (φ j).symm w := by
        apply Subtype.ext
        rw [(hG i).symm_fst_eq_toOrbitSpace v hv', (hG j).symm_fst_eq_toOrbitSpace w hw]
        exact ((hq _ _).2 ⟨e.symm, g, by rw [h]; exact congrArg (fun t => (Θ.toGaugeSystem 𝒢).action t g (ψ j w)) e.symm⟩).symm
      have h2 : φ j ((φ i).symm v) = w := by rw [h1, (φ j).right_inv hw]
      show _ = fr i v ∘L frameTransition Θ 𝒢 (τ ((φ i).symm v).1) (ψ i (φ i ((φ i).symm v))) (ψ j (φ j ((φ i).symm v)))
        (fr i (φ i ((φ i).symm v))) (fr j (φ j ((φ i).symm v)))
      have := (hG i).param_symm_eq_fst hv'
      rw [this, (φ i).right_inv hv', h2]
      exact (frameTransition_mem_unitary_and_comp h𝒢 hΘ hv (e ▸ ((hG j).isLiftedChart.mem_zeroSet w hw).1) h ((hG i).isOrthonormalKernelFrame v hv')
        (e ▸ (hG j).isOrthonormalKernelFrame w hw)).2

instance instFactExistsFibredBundleSection
    [Fact ThickeningIsAdmissible] [Fact ExistsFramedChart] [Fact PositiveFramedChartsCompatible] [Fact OrthonormalFrameProperties] [Fact OrbitMapOpenSeparated]
    [Fact LiftedChartTransitionsSmooth] : Fact ExistsFibredBundleSectionOfThickening := ⟨existsFibredBundleSectionOfThickening⟩

end MonopoleEquations
