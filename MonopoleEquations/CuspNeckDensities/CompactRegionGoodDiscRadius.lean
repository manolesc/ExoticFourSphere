import MonopoleEquations.CuspNeckDensities.CompactRegionDiscChart
open scoped ContDiff Topology Real ComplexConjugate Interval
open Metric Set Filter Complex FourManifoldQuotient MeasureTheory
noncomputable section
namespace MonopoleEquations
namespace CompactRegionDiscCharts
open MonopoleEquations.SurfaceDegenerationHypotheses MonopoleEquations.BubbleGluing
attribute [local irreducible] LengthIndependentData.complexCoordinate LengthIndependentData.density LengthIndependentData.phaseForm LengthIndependentData.cuspDepthOfData

variable (P : LengthIndependentData)

def admissibleTimes (b : ℝ) : Set ℝ := (Ici 0 ∩ Iic (scaleOfModulus P.constants P.baseModulus)) ∩ {t | t * (P.constants.lengthOffset + b + 1) ≤ 1 / 2}
def boundedDepthCentres (b : ℝ) : Set ℂ := {x ∈ offPunctures P.baseModulus | |x.re| ≤ P.baseModulus / 2 ∧ |x.im| ≤ π ∧ P.cuspDepthOfData x ≤ b}
def admissibleParameters (b : ℝ) : Set (ℝ × ℝ × ℂ) := admissibleTimes P b ×ˢ (Icc (-3 : ℝ) 8 ×ˢ boundedDepthCentres P b)

theorem isCompact_admissibleParameters (hS : P.StandardHypotheses) (b : ℝ) : IsCompact (admissibleParameters P b) := by
  have hT : IsCompact (admissibleTimes P b) := by
    refine (isCompact_Icc (a := (0:ℝ)) (b := scaleOfModulus P.constants P.baseModulus)).of_isClosed_subset ?_
      (fun t ht => ⟨ht.1.1, ht.1.2⟩)
    exact (isClosed_Ici.inter isClosed_Iic).inter (isClosed_le (by fun_prop) continuous_const)
  exact hT.prod (isCompact_Icc.prod (hS.cuspDepthProperties.isCompact_cuspDepth_sublevel b))

def IsGoodDiscRadius (r : ℝ) (q : ℝ × ℝ × ℂ) (ξ : ℂ) : Prop :=
  discChart P r q ξ ∈ offPunctures P.baseModulus ∧ P.cuspDepthOfData (discChart P r q ξ) < P.cuspDepthOfData q.2.2 + 1 ∧ ‖discChart P r q ξ - q.2.2‖ < 1 / 2 ∧
  ‖fderiv ℝ (fun ξ' => Real.log (P.constants.lengthOffset + P.cuspDepthOfData (discChart P r q ξ'))) ξ‖ < 1 / 100

theorem exists_pos_isGoodDiscRadius (hS : P.StandardHypotheses) (hD : SmoothDiffeoFamilyClosure) (hPun : PunctureEstimatesHold) (b : ℝ) :
    ∃ r, 0 < r ∧ ∀ q ∈ admissibleParameters P b, ∀ ξ ∈ closedBall (0:ℂ) 1, IsGoodDiscRadius P r q ξ := by
  have h := isSmoothCoordinateInverse P hS hD
  have hSf := isOpen_offPunctures P hS hPun
  have hK : IsCompact (admissibleParameters P b ×ˢ closedBall (0:ℂ) 1) := (isCompact_admissibleParameters P hS b).prod (isCompact_closedBall _ _)
  have hev : ∀ᶠ ρ in 𝓝 (0:ℝ), ∀ y ∈ admissibleParameters P b ×ˢ closedBall (0:ℂ) 1, IsGoodDiscRadius P ρ y.1 y.2 := by
    refine hK.eventually_forall_of_forall_eventually ?_
    rintro ⟨q, ξ⟩ ⟨hq, -⟩
    set Ψ : ℝ × (ℝ × ℝ × ℂ) × ℂ → ℂ := fun z => discChart P z.1 z.2.1 z.2.2 with hΨd
    have hΨ : Continuous Ψ := (contDiff_discChart P h).continuous
    have hΨ0 : Ψ ((0:ℝ), (q, ξ)) = q.2.2 := discChart_radius_zero P h q ξ
    have hx0 : q.2.2 ∈ offPunctures P.baseModulus := hq.2.2.1
    have hbeC : ContDiffAt ℝ ∞ P.cuspDepthOfData q.2.2 := hS.cuspDepthProperties.contDiffOn_cuspDepth.contDiffAt (hSf.mem_nhds hx0)
    have hbe : ContinuousAt P.cuspDepthOfData q.2.2 := hbeC.continuousAt
    have ha : ∀ᶠ z in 𝓝 ((0:ℝ), (q, ξ)), Ψ z ∈ offPunctures P.baseModulus :=
      hΨ.continuousAt.preimage_mem_nhds (by rw [hΨ0]; exact hSf.mem_nhds hx0)
    have hb : ∀ᶠ z in 𝓝 ((0:ℝ), (q, ξ)), P.cuspDepthOfData (Ψ z) < P.cuspDepthOfData z.2.1.2.2 + 1 := by
      have c1 : ContinuousAt (fun z : ℝ × (ℝ × ℝ × ℂ) × ℂ => P.cuspDepthOfData (Ψ z) - P.cuspDepthOfData z.2.1.2.2)
          ((0:ℝ), (q, ξ)) := by
        refine ContinuousAt.sub ?_ ?_
        · exact ContinuousAt.comp (by rw [hΨ0]; exact hbe) hΨ.continuousAt
        · exact ContinuousAt.comp (g := P.cuspDepthOfData) (f := fun z : ℝ × (ℝ × ℝ × ℂ) × ℂ => z.2.1.2.2) hbe
            (by fun_prop)
      have := c1.eventually (gt_mem_nhds (show P.cuspDepthOfData (Ψ ((0:ℝ), (q, ξ))) - P.cuspDepthOfData q.2.2 < 1 by
        rw [hΨ0]; simp))
      filter_upwards [this] with z hz; linarith
    have hc : ∀ᶠ z in 𝓝 ((0:ℝ), (q, ξ)), ‖Ψ z - z.2.1.2.2‖ < 1 / 2 := by
      have c1 : ContinuousAt (fun z : ℝ × (ℝ × ℝ × ℂ) × ℂ => ‖Ψ z - z.2.1.2.2‖) ((0:ℝ), (q, ξ)) :=
        (hΨ.sub (by fun_prop)).norm.continuousAt
      exact c1.eventually (gt_mem_nhds (show ‖Ψ ((0:ℝ), (q, ξ)) - q.2.2‖ < 1 / 2 by rw [hΨ0]; simp))
    have hd : ∀ᶠ z in 𝓝 ((0:ℝ), (q, ξ)),
        ‖fderiv ℝ (fun ξ' => Real.log (P.constants.lengthOffset + P.cuspDepthOfData (discChart P z.1 z.2.1 ξ'))) z.2.2‖ < 1 / 100 := by
      set f : ℝ × (ℝ × ℝ × ℂ) × ℂ → ℂ → ℝ := fun z ξ' => Real.log (P.constants.lengthOffset + P.cuspDepthOfData (discChart P z.1 z.2.1 ξ'))
        with hfd
      have hpos : 0 < P.constants.lengthOffset + P.cuspDepthOfData q.2.2 := by
        have := hS.isAdmissible.one_le_lengthOffset; have := hS.cuspDepthProperties.cuspDepth_nonneg q.2.2; linarith
      have hlog : ContDiffAt ℝ ∞ (fun y => Real.log (P.constants.lengthOffset + P.cuspDepthOfData y)) q.2.2 :=
        (contDiffAt_const.add hbeC).log hpos.ne'
      have hPs' : ContDiffAt ℝ ∞ (fun w : (ℝ × (ℝ × ℝ × ℂ) × ℂ) × ℂ => discChart P w.1.1 w.1.2.1 w.2)
          (((0:ℝ), (q, ξ)), ξ) :=
        ((contDiff_discChart P h).comp (by fun_prop : ContDiff ℝ ∞
          fun w : (ℝ × (ℝ × ℝ × ℂ) × ℂ) × ℂ => (w.1.1, (w.1.2.1, w.2)))).contDiffAt
      have hf : ContDiffAt ℝ ∞ (Function.uncurry f) (((0:ℝ), (q, ξ)), ξ) :=
        by
        have hl := hlog; rw [← discChart_radius_zero P h q ξ] at hl; exact hl.comp (f := fun w : (ℝ × (ℝ × ℝ × ℂ) × ℂ) × ℂ => discChart P w.1.1 w.1.2.1 w.2)
          (((0:ℝ), (q, ξ)), ξ) hPs'
      have c1 := (ContDiffAt.fderiv (f := f) (g := fun z => z.2.2) (m := 0) hf
        (by fun_prop) (by simp)).continuousAt
      have h0 : f ((0:ℝ), (q, ξ)) = fun _ => Real.log (P.constants.lengthOffset + P.cuspDepthOfData q.2.2) := by
        funext ξ'; simp only [hfd, discChart_radius_zero P h]
      have := c1.norm.eventually (gt_mem_nhds (show ‖fderiv ℝ (f ((0:ℝ), (q, ξ))) ξ‖ < 1 / 100 by
        rw [h0]; simp))
      exact this
    filter_upwards [ha, hb, hc, hd] with z h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨ε / 2, by positivity, fun q hq ξ hξ => hball (y := ε / 2) ?_ (q, ξ) ⟨hq, hξ⟩⟩
  rw [Real.dist_eq]; rw [abs_of_pos (by linarith)]; linarith

end CompactRegionDiscCharts
end MonopoleEquations
