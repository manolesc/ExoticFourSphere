import MonopoleEquations.ThickenedFiniteIndexSystems.OrbitZeroSetQuotientFunction
open scoped Topology ContDiff
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace TrivialBundleCharts
open ParametrizedGaugeSystem

variable {X Y L L' G : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [NormedAddCommGroup L] [NormedSpace ℝ L]
  [CompleteSpace L] [NormedAddCommGroup L'] [NormedSpace ℝ L'] [CompleteSpace L'] [Group G]
  (𝒢 : ParametrizedGaugeSystem X Y L L' G)

theorem contDiffOn_chartTransition_and_det_pos [Fact OrbitMapOpenSeparated] [Fact BasisSignWellDefined] [Fact LiftedChartTransitionsSmooth] (hV : 𝒢.IsAdmissible) {r : ℕ}
    {R : ℝ → X →L[ℝ] (Y × L') × RealCoordinateSpace r} (hR : 𝒢.InvariantOrientation r R)
    (hsurj : ∀ z ∈ 𝒢.zeroSet, Function.Surjective (𝒢.linearizedEquation z.1 z.2))
    {V V' : Set (ℝ × RealCoordinateSpace r)} {ψ ψ' : ℝ × RealCoordinateSpace r → X} (hc : 𝒢.IsLiftedChart V ψ) (hc' : 𝒢.IsLiftedChart V' ψ')
    (hg : ∀ v ∈ V, 𝒢.orientationSign R v.1 (ψ v) (fibreFderiv ψ v) = 1) (hg' : ∀ v ∈ V', 𝒢.orientationSign R v.1 (ψ' v) (fibreFderiv ψ' v) = 1)
    (y₀ y₀' : 𝒢.orbitZeroSet) :
    ContDiffOn ℝ ∞ (chartPartialHomeomorph 𝒢 hV hc' y₀' ∘ (chartPartialHomeomorph 𝒢 hV hc y₀).symm)
      ((chartPartialHomeomorph 𝒢 hV hc y₀).target ∩ (chartPartialHomeomorph 𝒢 hV hc y₀).symm ⁻¹' (chartPartialHomeomorph 𝒢 hV hc' y₀').source) ∧
    ∀ v ∈ (chartPartialHomeomorph 𝒢 hV hc y₀).target ∩ (chartPartialHomeomorph 𝒢 hV hc y₀).symm ⁻¹' (chartPartialHomeomorph 𝒢 hV hc' y₀').source,
      0 < (fderiv ℝ (chartPartialHomeomorph 𝒢 hV hc' y₀' ∘ (chartPartialHomeomorph 𝒢 hV hc y₀).symm) v).det := by
  obtain ⟨τ, hWo, hτs, hτ⟩ := (Fact.out : LiftedChartTransitionsSmooth) X Y L L' G 𝒢 hV r V V' ψ ψ' hc hc'
  have hS : (chartPartialHomeomorph 𝒢 hV hc y₀).target ∩ (chartPartialHomeomorph 𝒢 hV hc y₀).symm ⁻¹' (chartPartialHomeomorph 𝒢 hV hc' y₀').source =
      {v ∈ V | ∃ v' ∈ V', 𝒢.toOrbitSpace (v'.1, ψ' v') = 𝒢.toOrbitSpace (v.1, ψ v)} := by
    ext v
    rw [chartPartialHomeomorph_target, coe_chartPartialHomeomorph_symm]
    simp only [mem_inter_iff, mem_preimage, mem_setOf_eq]
    constructor
    · rintro ⟨hv, h⟩; exact ⟨hv, (orbitZeroSetChartMap_mem_source_iff 𝒢 hV hc y₀ hc' y₀' hv).1 h⟩
    · rintro ⟨hv, h⟩; exact ⟨hv, (orbitZeroSetChartMap_mem_source_iff 𝒢 hV hc y₀ hc' y₀' hv).2 h⟩
  have heq : ∀ v ∈ {v ∈ V | ∃ v' ∈ V', 𝒢.toOrbitSpace (v'.1, ψ' v') = 𝒢.toOrbitSpace (v.1, ψ v)},
      (chartPartialHomeomorph 𝒢 hV hc' y₀' ∘ (chartPartialHomeomorph 𝒢 hV hc y₀).symm) v = τ v := by
    rintro v ⟨hv, h⟩
    obtain ⟨hτv, -, hπ, -⟩ := hτ v hv h
    have : orbitZeroSetChartMap 𝒢 ψ y₀ v = orbitZeroSetChartMap 𝒢 ψ' y₀' (τ v) :=
      Subtype.ext (by rw [coe_orbitZeroSetChartMap 𝒢 hc y₀ hv, coe_orbitZeroSetChartMap 𝒢 hc' y₀' hτv, hπ])
    simp only [Function.comp_apply, coe_chartPartialHomeomorph_symm]
    rw [this, chartPartialHomeomorph_orbitZeroSetChartMap 𝒢 hV hc' y₀' hτv]
  rw [hS]
  refine ⟨hτs.congr heq, fun v hv => ?_⟩
  have hev : (chartPartialHomeomorph 𝒢 hV hc' y₀' ∘ (chartPartialHomeomorph 𝒢 hV hc y₀).symm) =ᶠ[𝓝 v] τ :=
    Filter.eventually_of_mem (hWo.mem_nhds hv) heq
  rw [hev.fderiv_eq, det_fderiv_eq_det_fibreFderiv hWo hτs (fun w hw => (hτ w hw.1 hw.2).2.1) hv]
  exact det_fibreFderiv_transition_pos 𝒢 hV hR hsurj hc hc' hg hg' τ v hv.1 (hτ v hv.1 hv.2)

theorem det_one (r : ℕ) : (1 : StandardInnerSpaceEnd r).det = 1 := by
  rw [ContinuousLinearMap.det, ContinuousLinearMap.coe_one, map_one]

def trivialBundleSection [Fact OrbitMapOpenSeparated] [Fact BasisSignWellDefined] [Fact LiftedChartTransitionsSmooth] (hV : 𝒢.IsAdmissible) {r : ℕ}
    {R : ℝ → X →L[ℝ] (Y × L') × RealCoordinateSpace r} (hR : 𝒢.InvariantOrientation r R)
    (hsurj : ∀ z ∈ 𝒢.zeroSet, Function.Surjective (𝒢.linearizedEquation z.1 z.2)) (s : ℝ × X → StandardInnerSpace r)
    (hs : ContDiffOn ℝ ∞ s 𝒢.domain) (hinv : ∀ t x g, (t, x) ∈ 𝒢.domain → s (t, 𝒢.action t g x) = s (t, x))
    {I : Type} (V : I → Set (ℝ × RealCoordinateSpace r)) (ψ : I → ℝ × RealCoordinateSpace r → X) (hch : ∀ i, 𝒢.IsLiftedChart (V i) (ψ i))
    (hg : ∀ i, ∀ v ∈ V i, 𝒢.orientationSign R v.1 (ψ i v) (fibreFderiv (ψ i) v) = 1) (y₀ : I → 𝒢.orbitZeroSet)
    (hcov : ∀ y : 𝒢.orbitZeroSet, ∃ i, ∃ v ∈ V i, orbitZeroSetChartMap 𝒢 (ψ i) (y₀ i) v = y) : FibredBundleSection r 𝒢.orbitZeroSet where
  chartIndexType := I
  chart i := chartPartialHomeomorph 𝒢 hV (hch i) (y₀ i)
  exists_mem_chart_source y := by
    obtain ⟨i, v, hv, hvy⟩ := hcov y
    exact ⟨i, by rw [chartPartialHomeomorph_source]; exact ⟨v, hv, hvy⟩⟩
  time := timeOnQuotient 𝒢 hV
  chart_fst_eq_time i y hy := by
    obtain ⟨h1, h2⟩ := chartPartialHomeomorph_mem_and_left_inv 𝒢 hV (hch i) (y₀ i) hy
    have := timeOnQuotient_orbitZeroSetChartMap 𝒢 hV (hch i) (y₀ i) h1
    rw [h2] at this
    exact this.symm
  contDiffOn_chart_trans i j := (contDiffOn_chartTransition_and_det_pos 𝒢 hV hR hsurj (hch j) (hch i) (hg j) (hg i) (y₀ j) (y₀ i)).1
  transition _ _ _ := 1
  transition_mem_unitary _ _ _ _ := one_mem _
  contDiffOn_transition _ _ := contDiffOn_const
  transition_mul_transition _ _ _ _ _ := one_mul 1
  orientation_compatible i j y hy := by
    show 0 < _ * (1 : StandardInnerSpaceEnd r).det
    rw [det_one, mul_one]
    exact (contDiffOn_chartTransition_and_det_pos 𝒢 hV hR hsurj (hch j) (hch i) (hg j) (hg i) (y₀ j) (y₀ i)).2 _
      ⟨(chartPartialHomeomorph 𝒢 hV (hch j) (y₀ j)).map_source hy.2, by
        rw [mem_preimage, (chartPartialHomeomorph 𝒢 hV (hch j) (y₀ j)).left_inv hy.2]; exact hy.1⟩
  localSection _ := descendedFunction 𝒢 s
  contDiffOn_localSection i := by
    have : ContDiffOn ℝ ∞ (fun v => s (v.1, ψ i v)) (V i) :=
      hs.comp (contDiffOn_fst.prodMk (hch i).contDiffOn) (fun v hv => ((hch i).mem_zeroSet v hv).1)
    exact this.congr fun v hv => descendedFunction_orbitZeroSetChartMap 𝒢 hV (hch i) (y₀ i) s hinv hv
  localSection_eq_transition_apply _ _ _ _ := (ContinuousLinearMap.one_apply _).symm

end TrivialBundleCharts
end MonopoleEquations
