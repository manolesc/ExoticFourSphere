import MonopoleEquations.CuspNeckDensities.CompactRegionGoodDiscRadius
open scoped ContDiff Topology Real ComplexConjugate Interval
open Metric Set Filter Complex FourManifoldQuotient MeasureTheory
noncomputable section
namespace MonopoleEquations
namespace CompactRegionDiscCharts
open MonopoleEquations.SurfaceDegenerationHypotheses MonopoleEquations.BubbleGluing
attribute [local irreducible] LengthIndependentData.complexCoordinate LengthIndependentData.density LengthIndependentData.phaseForm LengthIndependentData.cuspDepthOfData

variable (P : LengthIndependentData)

abbrev ParameterPoint := ((ℝ × ℝ × ℂ) × ℝ) × ℂ

def rescaledCoordinateDifference (r : ℝ) (x : ParameterPoint) : ℂ :=
  (r : ℂ)⁻¹ * (P.complexCoordinate x.1.2 P.baseBound (discChart P r x.1.1 x.2) - P.complexCoordinate x.1.2 P.baseBound x.1.1.2.2)
def rescaledPotential (r : ℝ) (x : ParameterPoint) : ℝ := P.density x.1.1.1 x.1.2 P.baseBound (discChart P r x.1.1 x.2) + 2 * Real.log r
def chartCuspDepth (r : ℝ) (x : ParameterPoint) : ℝ := P.cuspDepthOfData (discChart P r x.1.1 x.2)
def pullbackForm (r : ℝ) (x : ParameterPoint) : ℂ →L[ℝ] ℂ := (P.phaseForm x.1.2 (discChart P r x.1.1 x.2)).comp (fderiv ℝ (discChart P r x.1.1) x.2)
def radialPrimitive (r : ℝ) (x : ParameterPoint) : ℂ := ∫ s in (0:ℝ)..1, pullbackForm P r (x.1, s • x.2) x.2
def logCuspDepthRatio (r : ℝ) (x : ParameterPoint) : ℝ :=
  Real.log (P.constants.lengthOffset + P.cuspDepthOfData (discChart P r x.1.1 x.2)) - Real.log (P.constants.lengthOffset + P.cuspDepthOfData x.1.1.2.2)
def rescaledTransition (r : ℝ) (x : ParameterPoint) : ℂ := (r : ℂ)⁻¹ *
  (P.complexCoordinate x.1.1.2.1 P.baseBound (complexCoordinateInv P x.1.2 (P.complexCoordinate x.1.2 P.baseBound x.1.1.2.2 + r * x.2)) - P.complexCoordinate x.1.1.2.1 P.baseBound x.1.1.2.2)
def compactParameterSet (b : ℝ) : Set ParameterPoint := ((admissibleParameters P b ×ˢ Icc (-4:ℝ) 9) ×ˢ closedBall 0 1) ∩
  {x | x.1.1.2.1 - 1 ≤ x.1.2 ∧ x.1.2 ≤ x.1.1.2.1 + 1}
def chartInDomainSet (r : ℝ) : Set ParameterPoint := {x | discChart P r x.1.1 x.2 ∈ offPunctures P.baseModulus}
def potentialDomain : Set ((ℝ × ℝ × ℝ) × ℂ) := {q | P.baseBound - 1 < q.1.2.2 ∧ |q.1.1| < 2 * scaleOfModulus P.constants P.baseModulus ∧ q.2 ∈ P.densityDomain q.1.1}
def discChartMemDomain (r : ℝ) : Set ParameterPoint := {x | ((x.1.1.1, x.1.2, P.baseBound), discChart P r x.1.1 x.2) ∈ potentialDomain P}
def discChartOffPunctures (r : ℝ) : Set ParameterPoint := {x | discChart P r x.1.1 x.2 ∈ offPunctures P.baseModulus ∧ x.1.1.2.2 ∈ offPunctures P.baseModulus}

theorem contDiff_complexCoordinate_comp {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (h : IsSmoothCoordinateInverse P) {f : Y → ℝ} {g : Y → ℂ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (fun y => P.complexCoordinate (f y) P.baseBound (g y)) :=
  h.contDiff_complexCoordinate.comp (hf.prodMk hg)

theorem contDiff_complexCoordinateInv_comp {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (h : IsSmoothCoordinateInverse P) {f : Y → ℝ} {g : Y → ℂ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (fun y => complexCoordinateInv P (f y) (g y)) :=
  h.contDiff_complexCoordinateInv.comp (hf.prodMk hg)

theorem isCompact_compactParameterSet (hS : P.StandardHypotheses) (b : ℝ) : IsCompact (compactParameterSet P b) := by
  refine (((isCompact_admissibleParameters P hS b).prod isCompact_Icc).prod (isCompact_closedBall _ _)).inter_right ?_
  have h1 := isClosed_le (f := fun x : ParameterPoint => x.1.1.2.1 - 1) (g := fun x : ParameterPoint => x.1.2) (by fun_prop) (by fun_prop)
  have h2 := isClosed_le (f := fun x : ParameterPoint => x.1.2) (g := fun x : ParameterPoint => x.1.1.2.1 + 1) (by fun_prop) (by fun_prop)
  simpa only [setOf_and] using h1.inter h2

theorem contDiff_discChart_uncurry (h : IsSmoothCoordinateInverse P) (r : ℝ) : ContDiff ℝ ∞ (fun x : ParameterPoint => discChart P r x.1.1 x.2) :=
  (contDiff_discChart_fixed_radius P h r).comp (by fun_prop : ContDiff ℝ ∞ fun x : ParameterPoint => (x.1.1, x.2))

theorem contDiff_rescaledCoordinateDifference (h : IsSmoothCoordinateInverse P) (r : ℝ) : ContDiff ℝ ∞ (rescaledCoordinateDifference P r) := by
  have h1 : ContDiff ℝ ∞ (fun x : ParameterPoint => P.complexCoordinate x.1.2 P.baseBound (discChart P r x.1.1 x.2)) :=
    contDiff_complexCoordinate_comp P h (by fun_prop) (contDiff_discChart_uncurry P h r)
  have h2 : ContDiff ℝ ∞ (fun x : ParameterPoint => P.complexCoordinate x.1.2 P.baseBound x.1.1.2.2) := contDiff_complexCoordinate_comp P h (by fun_prop) (by fun_prop)
  exact contDiff_const.mul (h1.sub h2)

theorem contDiff_rescaledTransition (h : IsSmoothCoordinateInverse P) (r : ℝ) : ContDiff ℝ ∞ (rescaledTransition P r) := by
  have h0 : ContDiff ℝ ∞ (fun x : ParameterPoint => complexCoordinateInv P x.1.2 (P.complexCoordinate x.1.2 P.baseBound x.1.1.2.2 + r * x.2)) :=
    contDiff_complexCoordinateInv_comp P h (by fun_prop) ((contDiff_complexCoordinate_comp P h (by fun_prop) (by fun_prop)).add
      (contDiff_const.mul (by fun_prop)))
  have h1 : ContDiff ℝ ∞ (fun x : ParameterPoint => P.complexCoordinate x.1.1.2.1 P.baseBound (complexCoordinateInv P x.1.2 (P.complexCoordinate x.1.2 P.baseBound x.1.1.2.2 + r * x.2))) :=
    contDiff_complexCoordinate_comp P h (by fun_prop) h0
  have h2 : ContDiff ℝ ∞ (fun x : ParameterPoint => P.complexCoordinate x.1.1.2.1 P.baseBound x.1.1.2.2) := contDiff_complexCoordinate_comp P h (by fun_prop) (by fun_prop)
  exact contDiff_const.mul (h1.sub h2)

theorem isOpen_chartInDomainSet (h : IsSmoothCoordinateInverse P) (hSf : IsOpen (offPunctures P.baseModulus)) (r : ℝ) : IsOpen (chartInDomainSet P r) :=
  hSf.preimage (contDiff_discChart_uncurry P h r).continuous

theorem contDiffOn_chartCuspDepth (hS : P.StandardHypotheses) (h : IsSmoothCoordinateInverse P) (r : ℝ) : ContDiffOn ℝ ∞ (chartCuspDepth P r) (chartInDomainSet P r) :=
  hS.cuspDepthProperties.contDiffOn_cuspDepth.comp (contDiff_discChart_uncurry P h r).contDiffOn (fun x hx => hx)

theorem contDiff_fderiv_discChart (h : IsSmoothCoordinateInverse P) (r : ℝ) : ContDiff ℝ ∞ (fun x : ParameterPoint => fderiv ℝ (discChart P r x.1.1) x.2) := by
  refine ContDiff.fderiv (f := fun x : ParameterPoint => discChart P r x.1.1) (g := fun x : ParameterPoint => x.2) (m := ∞) (n := ∞) ?_
    (by fun_prop) (by simp)
  have := (contDiff_discChart_fixed_radius P h r).comp (by fun_prop : ContDiff ℝ ∞ fun w : ParameterPoint × ℂ => (w.1.1.1, w.2))
  exact this

theorem contDiffOn_pullbackForm (hS : P.StandardHypotheses) (h : IsSmoothCoordinateInverse P) (r : ℝ) : ContDiffOn ℝ ∞ (pullbackForm P r) (chartInDomainSet P r) := by
  have h1 : ContDiffOn ℝ ∞ (fun x : ParameterPoint => P.phaseForm x.1.2 (discChart P r x.1.1 x.2)) (chartInDomainSet P r) :=
    hS.phaseFormProperties.contDiffOn_phaseForm.comp ((by fun_prop : ContDiff ℝ ∞ fun x : ParameterPoint => x.1.2).prodMk (contDiff_discChart_uncurry P h r)).contDiffOn
      (fun x hx => ⟨trivial, hx⟩)
  exact h1.clm_comp (contDiff_fderiv_discChart P h r).contDiffOn

theorem isOpen_potentialDomain (hS : P.StandardHypotheses) : IsOpen (potentialDomain P) := hS.densityProperties.isOpen_density_domain

theorem contDiffOn_rescaledPotential (hS : P.StandardHypotheses) (h : IsSmoothCoordinateInverse P) (r : ℝ) : ContDiffOn ℝ ∞ (rescaledPotential P r) (discChartMemDomain P r) := by
  have h1 : ContDiffOn ℝ ∞ (fun x : ParameterPoint => P.density x.1.1.1 x.1.2 P.baseBound (discChart P r x.1.1 x.2)) (discChartMemDomain P r) :=
    hS.densityProperties.contDiffOn_density.comp ((by fun_prop : ContDiff ℝ ∞ fun x : ParameterPoint => (x.1.1.1, x.1.2, P.baseBound)).prodMk
      (contDiff_discChart_uncurry P h r)).contDiffOn (fun x hx => hx)
  exact h1.add contDiffOn_const

theorem isOpen_discChartMemDomain (hS : P.StandardHypotheses) (h : IsSmoothCoordinateInverse P) (r : ℝ) : IsOpen (discChartMemDomain P r) :=
  (isOpen_potentialDomain P hS).preimage ((by fun_prop : Continuous fun x : ParameterPoint => (x.1.1.1, x.1.2, P.baseBound)).prodMk
    (contDiff_discChart_uncurry P h r).continuous)

theorem contDiffOn_logCuspDepthRatio (hS : P.StandardHypotheses) (h : IsSmoothCoordinateInverse P) (r : ℝ) : ContDiffOn ℝ ∞ (logCuspDepthRatio P r) (discChartOffPunctures P r) := by
  have hA := hS.isAdmissible.one_le_lengthOffset
  have h1 : ContDiffOn ℝ ∞ (fun x : ParameterPoint => Real.log (P.constants.lengthOffset + P.cuspDepthOfData (discChart P r x.1.1 x.2))) (discChartOffPunctures P r) := by
    refine ContDiffOn.log (contDiffOn_const.add ((contDiffOn_chartCuspDepth P hS h r).mono fun x hx => hx.1)) ?_
    intro x _; have := hS.cuspDepthProperties.cuspDepth_nonneg (discChart P r x.1.1 x.2); apply ne_of_gt; linarith
  have h2 : ContDiffOn ℝ ∞ (fun x : ParameterPoint => Real.log (P.constants.lengthOffset + P.cuspDepthOfData x.1.1.2.2)) (discChartOffPunctures P r) := by
    refine ContDiffOn.log (contDiffOn_const.add ?_) ?_
    · exact hS.cuspDepthProperties.contDiffOn_cuspDepth.comp (by fun_prop : ContDiff ℝ ∞ fun x : ParameterPoint => x.1.1.2.2).contDiffOn fun x hx => hx.2
    · intro x _; have := hS.cuspDepthProperties.cuspDepth_nonneg x.1.1.2.2; apply ne_of_gt; linarith
  exact h1.sub h2

theorem isOpen_discChartOffPunctures (h : IsSmoothCoordinateInverse P) (hSf : IsOpen (offPunctures P.baseModulus)) (r : ℝ) : IsOpen (discChartOffPunctures P r) :=
  (isOpen_chartInDomainSet P h hSf r).inter (hSf.preimage (by fun_prop))

end CompactRegionDiscCharts
end MonopoleEquations
