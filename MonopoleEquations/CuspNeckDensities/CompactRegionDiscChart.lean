import MonopoleEquations.CuspNeckDensities.RadialIntegralSmoothness
open scoped ContDiff Topology Real ComplexConjugate Interval
open Metric Set Filter Complex FourManifoldQuotient MeasureTheory
noncomputable section
namespace MonopoleEquations
namespace CompactRegionDiscCharts
open MonopoleEquations.SurfaceDegenerationHypotheses MonopoleEquations.BubbleGluing
attribute [local irreducible] LengthIndependentData.complexCoordinate LengthIndependentData.density LengthIndependentData.phaseForm LengthIndependentData.cuspDepthOfData

variable (P : LengthIndependentData)

def complexCoordinateInv (τ : ℝ) : ℂ → ℂ := Function.invFun (P.complexCoordinate τ P.baseBound)

def discChart (r : ℝ) (q : ℝ × ℝ × ℂ) (ξ : ℂ) : ℂ := complexCoordinateInv P q.2.1 (P.complexCoordinate q.2.1 P.baseBound q.2.2 + r * ξ)

structure IsSmoothCoordinateInverse : Prop where
  contDiff_complexCoordinateInv : ContDiff ℝ ∞ (fun p : ℝ × ℂ => complexCoordinateInv P p.1 p.2)
  contDiff_complexCoordinate : ContDiff ℝ ∞ (fun p : ℝ × ℂ => P.complexCoordinate p.1 P.baseBound p.2)
  complexCoordinateInv_complexCoordinate : ∀ τ x, complexCoordinateInv P τ (P.complexCoordinate τ P.baseBound x) = x
  complexCoordinate_complexCoordinateInv : ∀ τ w, P.complexCoordinate τ P.baseBound (complexCoordinateInv P τ w) = w

theorem isSmoothCoordinateInverse (hS : P.StandardHypotheses) (hD : SmoothDiffeoFamilyClosure) : IsSmoothCoordinateInverse P := by
  obtain ⟨g, hg⟩ := hS.coordinateFamilySpec.isSmoothDiffeoFamily_deformedCoordinate.2.2
  have hWo : IsOpen P.admissibleParams := isOpen_lt continuous_const continuous_snd
  have hmem : ∀ τ : ℝ, (τ, P.baseBound) ∈ P.admissibleParams := fun τ => by simp [LengthIndependentData.admissibleParams]
  have hinv : ∀ τ, g (τ, P.baseBound) = complexCoordinateInv P τ := fun τ =>
    ((hD (E' := ℝ) P.admissibleParams (fun p : ℝ × ℝ => P.complexCoordinate p.1 p.2) g (fun p => P.complexCoordinate p.1 p.2) g).2.2.2 hWo hg
      (τ, P.baseBound) (hmem τ)).2.2.2
  have hmaps : ∀ p : ℝ × ℂ, ((p.1, P.baseBound), p.2) ∈ P.admissibleParams ×ˢ (univ : Set ℂ) :=
    fun p => ⟨hmem p.1, trivial⟩
  refine ⟨?_, ?_, fun τ x => ?_, fun τ w => ?_⟩
  · have h1 := hg.contDiffOn_inv.comp_contDiff
      (by fun_prop : ContDiff ℝ ∞ fun p : ℝ × ℂ => ((p.1, P.baseBound), p.2)) hmaps
    have e : (fun p : ℝ × ℂ => complexCoordinateInv P p.1 p.2) =
        (fun q : (ℝ × ℝ) × ℂ => g q.1 q.2) ∘ (fun p : ℝ × ℂ => ((p.1, P.baseBound), p.2)) := by
      funext p; exact (congrFun (hinv p.1) p.2).symm
    rw [e]; exact h1
  · have h2 := hg.contDiffOn_map.comp_contDiff
      (by fun_prop : ContDiff ℝ ∞ fun p : ℝ × ℂ => ((p.1, P.baseBound), p.2)) hmaps
    exact h2
  · rw [← hinv]; exact hg.left_inv (τ, P.baseBound) (hmem τ) x
  · rw [← hinv]; exact hg.right_inv (τ, P.baseBound) (hmem τ) w

theorem ten_lt_baseModulus (hS : P.StandardHypotheses) : 10 < P.baseModulus := by
  have := hS.isAdmissible.hundred_mul_terminalDepth_add_lengthOffset_le; have := hS.isAdmissible.twenty_le_initialDepth; have := hS.isAdmissible.one_le_lengthOffset; have := hS.isAdmissible.initialDepth_add_two_le_terminalDepth; nlinarith

theorem isOpen_offPunctures (hS : P.StandardHypotheses) (hPun : PunctureEstimatesHold) : IsOpen (offPunctures P.baseModulus) :=
  (hPun P.baseModulus (ten_lt_baseModulus P hS)).isOpen_offPunctures_and_invariant.1

theorem contDiff_discChart (h : IsSmoothCoordinateInverse P) :
    ContDiff ℝ ∞ (fun z : ℝ × (ℝ × ℝ × ℂ) × ℂ => discChart P z.1 z.2.1 z.2.2) := by
  have h1 : ContDiff ℝ ∞ (fun z : ℝ × (ℝ × ℝ × ℂ) × ℂ => P.complexCoordinate z.2.1.2.1 P.baseBound z.2.1.2.2) :=
    h.contDiff_complexCoordinate.comp (by fun_prop)
  have h2 : ContDiff ℝ ∞ (fun z : ℝ × (ℝ × ℝ × ℂ) × ℂ => (z.1 : ℂ) * z.2.2) :=
    (ofRealCLM.contDiff.comp contDiff_fst).mul (contDiff_snd.comp contDiff_snd)
  have e : (fun z : ℝ × (ℝ × ℝ × ℂ) × ℂ => discChart P z.1 z.2.1 z.2.2) =
      (fun p : ℝ × ℂ => complexCoordinateInv P p.1 p.2) ∘
      (fun z : ℝ × (ℝ × ℝ × ℂ) × ℂ =>
        (z.2.1.2.1, P.complexCoordinate z.2.1.2.1 P.baseBound z.2.1.2.2 + (z.1 : ℂ) * z.2.2)) := by
    funext z; simp only [discChart, Function.comp]
  rw [e]
  exact h.contDiff_complexCoordinateInv.comp
    ((by fun_prop : ContDiff ℝ ∞ fun z : ℝ × (ℝ × ℝ × ℂ) × ℂ => z.2.1.2.1).prodMk (h1.add h2))

theorem contDiff_discChart_fixed_radius (h : IsSmoothCoordinateInverse P) (r : ℝ) :
    ContDiff ℝ ∞ (fun z : (ℝ × ℝ × ℂ) × ℂ => discChart P r z.1 z.2) := by
  have h1 := (contDiff_discChart P h).comp
    (by fun_prop : ContDiff ℝ ∞ fun z : (ℝ × ℝ × ℂ) × ℂ => (r, z))
  exact h1

theorem discChart_radius_zero (h : IsSmoothCoordinateInverse P) (q : ℝ × ℝ × ℂ) (ξ : ℂ) : discChart P 0 q ξ = q.2.2 := by
  simp [discChart, h.complexCoordinateInv_complexCoordinate]

end CompactRegionDiscCharts
end MonopoleEquations
