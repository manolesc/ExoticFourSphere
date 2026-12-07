import MonopoleEquations.CuspNeckDensities.CompactRegionChartSmoothness
open scoped ContDiff Topology Real ComplexConjugate Interval
open Metric Set Filter Complex FourManifoldQuotient MeasureTheory
noncomputable section
namespace MonopoleEquations
namespace CompactRegionDiscCharts
open MonopoleEquations.SurfaceDegenerationHypotheses MonopoleEquations.BubbleGluing
attribute [local irreducible] LengthIndependentData.complexCoordinate LengthIndependentData.density LengthIndependentData.phaseForm LengthIndependentData.cuspDepthOfData

variable (P : LengthIndependentData)

theorem fderiv_pullbackForm_symm (hS : P.StandardHypotheses) (h : IsSmoothCoordinateInverse P) (r : ℝ) : ∀ p ∈ chartInDomainSet P r, ∀ v w : ℂ,
    fderiv ℝ (fun ξ => pullbackForm P r (p.1, ξ)) p.2 v w = fderiv ℝ (fun ξ => pullbackForm P r (p.1, ξ)) p.2 w v := by
  intro p hp v w
  set ψ : ℂ → ℂ := discChart P r p.1.1 with hψd
  have hψ : ContDiff ℝ ∞ ψ := (contDiff_discChart_fixed_radius P h r).comp (by fun_prop : ContDiff ℝ ∞ fun ξ : ℂ => (p.1.1, ξ))
  obtain ⟨φ, hφ, hφα⟩ := hS.phaseFormProperties.phaseForm_locally_exact p.1.2 (ψ p.2) hp
  have hev : ∀ᶠ ξ in 𝓝 p.2, ContDiffAt ℝ ∞ φ (ψ ξ) ∧ P.phaseForm p.1.2 (ψ ξ) = fderiv ℝ φ (ψ ξ) :=
    hψ.continuous.continuousAt.tendsto.eventually (hφ.and hφα)
  have heq : (fun ξ => pullbackForm P r (p.1, ξ)) =ᶠ[𝓝 p.2] fderiv ℝ (φ ∘ ψ) := by
    filter_upwards [hev] with ξ hξ
    have e : pullbackForm P r (p.1, ξ) = (P.phaseForm p.1.2 (ψ ξ)).comp (fderiv ℝ ψ ξ) := rfl
    rw [e, hξ.2, fderiv_comp ξ (hξ.1.differentiableAt (by simp)) (hψ.differentiable (by simp) ξ)]
  have hc : ContDiffAt ℝ ∞ (φ ∘ ψ) p.2 := (hev.self_of_nhds.1).comp p.2 hψ.contDiffAt
  rw [heq.fderiv_eq]
  exact hc.isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.mpr (le_top : (2:ℕ∞) ≤ ⊤)) v w

theorem exists_isOpen_hasFDerivAt_radialPrimitive (hS : P.StandardHypotheses) (h : IsSmoothCoordinateInverse P) (hSf : IsOpen (offPunctures P.baseModulus)) {r b : ℝ}
    (hr : ∀ q ∈ admissibleParameters P b, ∀ ξ ∈ closedBall (0:ℂ) 1, IsGoodDiscRadius P r q ξ) :
    ∃ V : Set ParameterPoint, IsOpen V ∧ compactParameterSet P b ⊆ V ∧ ContDiffOn ℝ ∞ (radialPrimitive P r) V ∧
      ∀ p ∈ V, HasFDerivAt (fun ξ => radialPrimitive P r (p.1, ξ)) (pullbackForm P r p) p.2 := by
  have hO : IsOpen {z : ℝ × ParameterPoint | (z.2.1, z.1 • z.2.2) ∈ chartInDomainSet P r} :=
    (isOpen_chartInDomainSet P h hSf r).preimage (by fun_prop)
  have hsub : Icc (0:ℝ) 1 ×ˢ compactParameterSet P b ⊆ {z : ℝ × ParameterPoint | (z.2.1, z.1 • z.2.2) ∈ chartInDomainSet P r} := by
    rintro ⟨s, x⟩ ⟨hs, hx⟩
    show discChart P r x.1.1 (s • x.2) ∈ offPunctures P.baseModulus
    refine (hr x.1.1 hx.1.1.1 (s • x.2) ?_).1
    have h1 := mem_closedBall_zero_iff.1 hx.1.2
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
    nlinarith [norm_nonneg x.2, hs.2, hs.1]
  obtain ⟨u, V, -, hV, hu, hKV, huV⟩ := generalized_tube_lemma isCompact_Icc (isCompact_compactParameterSet P hS b) hO hsub
  have hUΩ : ∀ p ∈ V, ∀ s ∈ Icc (0:ℝ) 1, (p.1, s • p.2) ∈ chartInDomainSet P r := fun p hp s hs =>
    huV (show (s, p) ∈ u ×ˢ V from ⟨hu hs, hp⟩)
  obtain ⟨h1, h2⟩ := contDiffOn_and_hasFDerivAt_parametric_radialIntegral (isOpen_chartInDomainSet P h hSf r) hV (contDiffOn_pullbackForm P hS h r) hUΩ (fderiv_pullbackForm_symm P hS h r)
  exact ⟨V, hV, hKV, h1, h2⟩

theorem discChart_mem_densityDomain_of_mem_compactParameterSet (hS : P.StandardHypotheses) {r b : ℝ} (hr : ∀ q ∈ admissibleParameters P b, ∀ ξ ∈ closedBall (0:ℂ) 1, IsGoodDiscRadius P r q ξ)
    (x : ParameterPoint) (hx : x ∈ compactParameterSet P b) : discChart P r x.1.1 x.2 ∈ P.densityDomain x.1.1.1 ∧ P.InScaleRange x.1.1.1 := by
  have hq := hx.1.1.1
  have hg := hr x.1.1 hq x.2 hx.1.2
  have ht := hq.1
  have hx0 := hq.2.2
  have hA := hS.isAdmissible.one_le_lengthOffset
  have hbe := hS.cuspDepthProperties.cuspDepth_nonneg (discChart P r x.1.1 x.2)
  refine ⟨⟨hg.1, ?_⟩, ht.1.1, ht.1.2⟩
  have e1 : |x.1.1.1| = x.1.1.1 := abs_of_nonneg ht.1.1
  rw [e1]
  have h3 : P.cuspDepthOfData (discChart P r x.1.1 x.2) ≤ b + 1 := by linarith [hg.2.1, hx0.2.2.2]
  have h4 : x.1.1.1 * (P.constants.lengthOffset + P.cuspDepthOfData (discChart P r x.1.1 x.2)) ≤ x.1.1.1 * (P.constants.lengthOffset + b + 1) :=
    mul_le_mul_of_nonneg_left (by linarith) ht.1.1
  have h5 : x.1.1.1 * (P.constants.lengthOffset + b + 1) ≤ 1 / 2 := ht.2
  linarith

def densityOfParameters (p : (ℝ × ℝ) × ℂ) : ℝ := P.density p.1.1 p.1.2 P.baseBound (complexCoordinateInv P p.1.2 p.2)
def densitySecondDerivSum (r : ℝ) (x : ParameterPoint) : ℝ :=
  traceSecondDeriv (fun y => densityOfParameters P ((x.1.1.1, x.1.2), y)) (P.complexCoordinate x.1.2 P.baseBound (discChart P r x.1.1 x.2))

theorem contDiffOn_densityOfParameters (hS : P.StandardHypotheses) (h : IsSmoothCoordinateInverse P) : ContDiffOn ℝ ∞ (densityOfParameters P)
    {p | ((p.1.1, p.1.2, P.baseBound), complexCoordinateInv P p.1.2 p.2) ∈ potentialDomain P} :=
  hS.densityProperties.contDiffOn_density.comp ((by fun_prop : ContDiff ℝ ∞ fun p : (ℝ × ℝ) × ℂ => (p.1.1, p.1.2, P.baseBound)).prodMk
    (contDiff_complexCoordinateInv_comp P h (by fun_prop) (by fun_prop))).contDiffOn (fun x hx => hx)

theorem exists_pos_le_densitySecondDerivSum (hS : P.StandardHypotheses) (h : IsSmoothCoordinateInverse P) (hL : TraceSecondDerivRules) {r b : ℝ}
    (hr : ∀ q ∈ admissibleParameters P b, ∀ ξ ∈ closedBall (0:ℂ) 1, IsGoodDiscRadius P r q ξ) :
    ∃ m, 0 < m ∧ ∀ x ∈ compactParameterSet P b, m ≤ densitySecondDerivSum P r x := by
  have hdom : IsOpen {p : (ℝ × ℝ) × ℂ | ((p.1.1, p.1.2, P.baseBound), complexCoordinateInv P p.1.2 p.2) ∈ potentialDomain P} :=
    (isOpen_potentialDomain P hS).preimage ((by fun_prop : Continuous fun p : (ℝ × ℝ) × ℂ => (p.1.1, p.1.2, P.baseBound)).prodMk
      (contDiff_complexCoordinateInv_comp P h (by fun_prop) (by fun_prop)).continuous)
  have hin : ∀ x ∈ compactParameterSet P b, ((x.1.1.1, x.1.2), P.complexCoordinate x.1.2 P.baseBound (discChart P r x.1.1 x.2)) ∈
      {p : (ℝ × ℝ) × ℂ | ((p.1.1, p.1.2, P.baseBound), complexCoordinateInv P p.1.2 p.2) ∈ potentialDomain P} := by
    intro x hx
    obtain ⟨hG, hT⟩ := discChart_mem_densityDomain_of_mem_compactParameterSet P hS hr x hx
    show P.baseBound - 1 < P.baseBound ∧ |x.1.1.1| < 2 * scaleOfModulus P.constants P.baseModulus ∧ complexCoordinateInv P x.1.2 (P.complexCoordinate x.1.2 P.baseBound (discChart P r x.1.1 x.2)) ∈ P.densityDomain x.1.1.1
    rw [h.complexCoordinateInv_complexCoordinate]
    refine ⟨by linarith, ?_, hG⟩
    have htl : 0 < scaleOfModulus P.constants P.baseModulus := by
      have := hS.isAdmissible.one_le_lengthOffset; have := ten_lt_baseModulus P hS; unfold scaleOfModulus; positivity
    rw [abs_of_nonneg hT.1]; linarith [hT.2]
  have hcont : ContinuousOn (densitySecondDerivSum P r) (compactParameterSet P b) := by
    intro x hx
    have hsm : IsSmoothNear (densityOfParameters P) ((x.1.1.1, x.1.2), P.complexCoordinate x.1.2 P.baseBound (discChart P r x.1.1 x.2)) := by
      filter_upwards [hdom.mem_nhds (hin x hx)] with p hp
      exact (contDiffOn_densityOfParameters P hS h).contDiffAt (hdom.mem_nhds hp)
    have c1 := (hL.isSmoothNear_traceSecondDeriv hsm).self_of_nhds.continuousAt
    have c2 : Continuous fun x : ParameterPoint => ((x.1.1.1, x.1.2), P.complexCoordinate x.1.2 P.baseBound (discChart P r x.1.1 x.2)) :=
      (by fun_prop : Continuous fun x : ParameterPoint => (x.1.1.1, x.1.2)).prodMk
        (contDiff_complexCoordinate_comp P h (by fun_prop) (contDiff_discChart_uncurry P h r)).continuous
    exact (ContinuousAt.comp (f := fun x : ParameterPoint => ((x.1.1.1, x.1.2), P.complexCoordinate x.1.2 P.baseBound (discChart P r x.1.1 x.2)))
      (g := fun q : (ℝ × ℝ) × ℂ => traceSecondDeriv (fun y => densityOfParameters P (q.1, y)) q.2) c1 c2.continuousAt).continuousWithinAt
  have hpos : ∀ x ∈ compactParameterSet P b, 0 < densitySecondDerivSum P r x := by
    intro x hx
    obtain ⟨hG, hT⟩ := discChart_mem_densityDomain_of_mem_compactParameterSet P hS hr x hx
    exact hS.traceSecondDerivDensity_pos x.1.1.1 x.1.2 P.baseBound hT ⟨le_rfl, fun _ => rfl⟩ _ hG
  rcases (compactParameterSet P b).eq_empty_or_nonempty with he | hne
  · exact ⟨1, one_pos, by simp [he]⟩
  · obtain ⟨x₀, hx₀, hmin⟩ := (isCompact_compactParameterSet P hS b).exists_isMinOn hne hcont
    exact ⟨densitySecondDerivSum P r x₀, hpos x₀ hx₀, fun x hx => hmin hx⟩

end CompactRegionDiscCharts
end MonopoleEquations
