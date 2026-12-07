import MonopoleEquations.ThickenedFiniteIndexSystems.FiniteRankSubmodule
open scoped Topology ContDiff
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace RegularPerturbationExistence
open ParametrizedGaugeSystem

section
variable {X Y L L' G : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [NormedAddCommGroup L] [NormedSpace ℝ L]
  [CompleteSpace L] [NormedAddCommGroup L'] [NormedSpace ℝ L'] [CompleteSpace L'] [Group G]
  (𝒢 : ParametrizedGaugeSystem X Y L L' G)

theorem exists_gaugeFixing_comp_add_infinitesimalAction_eq_zero (hV : 𝒢.IsAdmissible) {r : ℕ} {t : ℝ} {x : X} (hx : (t, x) ∈ 𝒢.domain) (v : RealCoordinateSpace r →L[ℝ] X) :
    ∃ η : RealCoordinateSpace r →L[ℝ] L, 𝒢.gaugeFixing t x ∘L (v + 𝒢.infinitesimalAction t x ∘L η) = 0 := by
  obtain ⟨e, he⟩ := hV.isInvertible_gaugeFixing_comp_infinitesimalAction t x hx
  refine ⟨-((e.symm : L' →L[ℝ] L) ∘L 𝒢.gaugeFixing t x ∘L v), ?_⟩
  ext c
  have h1 : 𝒢.gaugeFixing t x (𝒢.infinitesimalAction t x (e.symm (𝒢.gaugeFixing t x (v c)))) = 𝒢.gaugeFixing t x (v c) := by
    have := congrArg (fun T : L →L[ℝ] L' => T (e.symm (𝒢.gaugeFixing t x (v c)))) he
    simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply,
      ContinuousLinearMap.coe_comp, Function.comp_apply] at this
    exact this.symm
  simp [h1]

theorem surjective_linearizedEquation_of_surjective_at_action [Fact OrbitDirectionsEquivariant] (hV : 𝒢.IsAdmissible) {t : ℝ} {x : X} (hx : (t, x) ∈ 𝒢.domain) (g : G)
    (h : Function.Surjective (𝒢.linearizedEquation t (𝒢.action t g x))) : Function.Surjective (𝒢.linearizedEquation t x) := by
  have hT := ((((Fact.out : OrbitDirectionsEquivariant) X Y L L' G 𝒢 hV).2.2.2.2 t x hx).2 g).2
  intro y
  obtain ⟨w', hw'⟩ := h (𝒢.equationAction g y)
  refine ⟨(𝒢.configurationAction g).symm w', ?_⟩
  have h2 := congrArg (fun T : X →L[ℝ] Y × L' => (T w').1) hT
  simp only [ParametrizedGaugeSystem.deformationOperator, conjugate, ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.prodCongr_apply] at h2
  rw [hw'] at h2
  exact ((𝒢.equationAction g).injective h2).symm

theorem exists_liftedChart_of_surjective [Fact BasisSignWellDefined] [Fact HasLiftedCharts] (hV : 𝒢.IsAdmissible) {r : ℕ} {R : ℝ → X →L[ℝ] (Y × L') × RealCoordinateSpace r}
    (hR : 𝒢.InvariantOrientation r R) {z : ℝ × X} (hz : z ∈ 𝒢.zeroSet) (hs : Function.Surjective (𝒢.linearizedEquation z.1 z.2)) :
    ∃ (V : Set (ℝ × RealCoordinateSpace r)) (ψ : ℝ × RealCoordinateSpace r → X), 𝒢.IsLiftedChart V ψ ∧ ∃ v ∈ V, 𝒢.toOrbitSpace z = 𝒢.toOrbitSpace (v.1, ψ v) := by
  have hS := (Fact.out : BasisSignWellDefined) X Y L L' G 𝒢 hV r R hR z.1 z.2 hz hs
  obtain ⟨v, hv⟩ := hS.1
  obtain ⟨η, hη⟩ := exists_gaugeFixing_comp_add_infinitesimalAction_eq_zero 𝒢 hV hz.1 v
  have hb := ((hS.2 v hv).2.2.1 1 η (by simp [ContinuousLinearMap.det])).1
  have h1 : v ∘L (1 : RealCoordinateSpace r →L[ℝ] RealCoordinateSpace r) = v := by ext; rfl
  rw [h1] at hb
  obtain ⟨V, ψ, hc, h0, hψ0, -, -⟩ :=
    (Fact.out : HasLiftedCharts) X Y L L' G 𝒢 hV r z hz hs _ hb hη univ univ_mem
  exact ⟨V, ψ, hc, (z.1, 0), h0, by rw [hψ0]⟩

theorem exists_finite_liftedChart_cover [Fact BasisSignWellDefined] [Fact HasLiftedCharts] (hV : 𝒢.IsAdmissible) {r : ℕ} {R : ℝ → X →L[ℝ] (Y × L') × RealCoordinateSpace r}
    (hR : 𝒢.InvariantOrientation r R) (K : Set (ℝ × X)) (hK : IsCompact K) (hKZ : K ⊆ 𝒢.zeroSet)
    (hs : ∀ z ∈ K, Function.Surjective (𝒢.linearizedEquation z.1 z.2)) :
    ∃ (ι : Type) (_ : Fintype ι) (V : ι → Set (ℝ × RealCoordinateSpace r)) (ψ : ι → ℝ × RealCoordinateSpace r → X),
      (∀ j, 𝒢.IsLiftedChart (V j) (ψ j)) ∧ ∀ z ∈ K, ∃ j, ∃ v ∈ V j, 𝒢.toOrbitSpace z = 𝒢.toOrbitSpace (v.1, ψ j v) := by
  choose V ψ hc v hv hπ using fun (z : ℝ × X) (hz : z ∈ K) => exists_liftedChart_of_surjective 𝒢 hV hR (hKZ hz) (hs z hz)
  choose O' hO' himg using fun (z : ℝ × X) (hz : z ∈ K) => (hc z hz).exists_isOpen_image_eq_inter (V z hz) subset_rfl (hc z hz).isOpen
  have hU : ∀ z (hz : z ∈ K), 𝒢.toOrbitSpace ⁻¹' O' z hz ∈ 𝓝 z := by
    intro z hz
    refine (hO' z hz).preimage continuous_quot_mk |>.mem_nhds ?_
    have : 𝒢.toOrbitSpace z ∈ (fun w => 𝒢.toOrbitSpace (w.1, ψ z hz w)) '' V z hz := ⟨v z hz, hv z hz, (hπ z hz).symm⟩
    rw [himg z hz] at this
    exact this.1
  obtain ⟨T, hT⟩ := hK.elim_nhds_subcover' (fun z hz => 𝒢.toOrbitSpace ⁻¹' O' z hz) hU
  refine ⟨T, inferInstance, fun j => V j.1.1 j.1.2, fun j => ψ j.1.1 j.1.2, fun j => hc _ _, ?_⟩
  intro z hz
  obtain ⟨_, ⟨j, rfl⟩, hzj⟩ := hT hz
  simp only [mem_iUnion] at hzj
  obtain ⟨hjT, hzj⟩ := hzj
  have : 𝒢.toOrbitSpace z ∈ O' j.1 j.2 ∩ 𝒢.orbitZeroSet := ⟨hzj, z, hKZ hz, rfl⟩
  rw [← himg] at this
  obtain ⟨w, hw, hw'⟩ := this
  exact ⟨⟨j, hjT⟩, w, hw, hw'.symm⟩
end

end RegularPerturbationExistence
end MonopoleEquations
