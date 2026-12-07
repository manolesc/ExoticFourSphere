import MonopoleEquations.ExponentialDecay.ExteriorUnitaryGaugeDecay
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter Metric
noncomputable section
namespace MonopoleEquations
namespace ExteriorCoordComponents
open PlanarFieldEquations

def fieldOfCoordComponents : (GaugeAlgebra × GaugeAlgebra × GaugeAlgebra × GaugeAlgebra × MatterSpace) →L[ℝ] FieldSpace :=
  orthogonalSumProd (piLpCLM ![ContinuousLinearMap.fst ℝ GaugeAlgebra _,
      ContinuousLinearMap.fst ℝ GaugeAlgebra _ ∘L ContinuousLinearMap.snd ℝ GaugeAlgebra _ ∘L ContinuousLinearMap.snd ℝ GaugeAlgebra _,
      ContinuousLinearMap.fst ℝ GaugeAlgebra _ ∘L ContinuousLinearMap.snd ℝ GaugeAlgebra _,
      ContinuousLinearMap.fst ℝ GaugeAlgebra _ ∘L ContinuousLinearMap.snd ℝ GaugeAlgebra _ ∘L ContinuousLinearMap.snd ℝ GaugeAlgebra _ ∘L
        ContinuousLinearMap.snd ℝ GaugeAlgebra _])
    (ContinuousLinearMap.snd ℝ GaugeAlgebra _ ∘L ContinuousLinearMap.snd ℝ GaugeAlgebra _ ∘L ContinuousLinearMap.snd ℝ GaugeAlgebra _ ∘L
        ContinuousLinearMap.snd ℝ GaugeAlgebra _)

def fieldCoordComponents : FieldSpace →L[ℝ] (GaugeAlgebra × GaugeAlgebra × GaugeAlgebra × GaugeAlgebra × MatterSpace) :=
  (piLpProj GaugeAlgebra 0 ∘L orthogonalSumFst _ _).prod ((piLpProj GaugeAlgebra 2 ∘L orthogonalSumFst _ _).prod ((piLpProj GaugeAlgebra 1 ∘L orthogonalSumFst _ _).prod
    ((piLpProj GaugeAlgebra 3 ∘L orthogonalSumFst _ _).prod (orthogonalSumSnd _ _))))

theorem coordComponents_hyperbolicMetric_apply (c : ℂ → FieldSpace) (z : ℂ) : PlanarFieldEquations.coordComponents hyperbolicPlaneProductMetric c z = fieldCoordComponents (c z) := by
  simp [PlanarFieldEquations.coordComponents, fieldCoordComponents, potentialRe, potentialIm, firstFiberPotential, secondFiberPotential, spinorField, hyperbolicPlaneProductMetric, orthogonalSumFst, orthogonalSumSnd]

theorem fieldOfCoordComponents_coordComponents (v : FieldSpace) : fieldOfCoordComponents (fieldCoordComponents v) = v := by
  have h1 : (fieldOfCoordComponents (fieldCoordComponents v)).fst = v.fst := by
    ext1 i
    fin_cases i <;> rfl
  have h2 : (fieldOfCoordComponents (fieldCoordComponents v)).snd = v.snd := rfl
  exact WithLp.ofLp_injective 2 (Prod.ext h1 h2)

theorem iteratedFDerivBoundedOn_mono {X A : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup A]
    [NormedSpace ℝ A] {j : ℕ} {C C' : ℝ} {f : X → A} {S S' : Set X} (h : IteratedFDerivBoundedOn j C f S) (hC : C ≤ C')
    (hS : S' ⊆ S) : IteratedFDerivBoundedOn j C' f S' := fun i hi x hx => (h i hi x (hS hx)).trans hC

theorem isOpen_openExterior (R : ℝ) : IsOpen (openExterior R) := isOpen_lt continuous_const continuous_norm

theorem ball_subset_openExterior_of_mem_closedExterior {R : ℝ} {z : ℂ} (hz : z ∈ closedExterior (R + 1 / 4)) : ball z (1 / 4) ⊆ openExterior R := by
  intro x hx
  have h1 : ‖z - x‖ < 1 / 4 := by
    have := mem_ball'.1 hx
    rwa [dist_eq_norm] at this
  have h2 := norm_sub_norm_le z x
  have h3 : R + 1 / 4 ≤ ‖z‖ := hz
  show R < ‖x‖
  linarith

end ExteriorCoordComponents
open PlanarFieldEquations ExteriorCoordComponents

theorem exteriorDerivBoundsOfSlice_of_localBounds [Fact LocalHigherOrderBoundsInGauge] [Fact UnitaryGaugeDerivBoundsTransfer] [Fact MetricCoefficientsBounded] [Fact SeedReferenceProperties] [Fact InterpolatedMetricFamilyProperties] : ExteriorDerivBoundsOfSlice := by
  intro t₀ t' h1 h2
  obtain ⟨δ, hδ, -, hU⟩ := (Fact.out : UnitaryGaugeDerivBoundsTransfer)
  refine ⟨δ, hδ, fun j M K => ?_⟩
  have hmH : hyperbolicPlaneProductMetric.IsSmoothPositiveOn Set.univ := (Fact.out : InterpolatedMetricFamilyProperties).2.2.1
  have hsm : ContDiff ℝ ∞ hyperbolicProductSeed := (Fact.out : SeedReferenceProperties).1
  obtain ⟨Kc, hKc⟩ := (Fact.out : MetricCoefficientsBounded).2 (j + 1)
  obtain ⟨C1, hC1⟩ := (Fact.out : LocalHigherOrderBoundsInGauge) t₀ t' h1 h2 (j + 1) (1 / 8) (1 / 4) (max K Kc)
    (max M (δ + ‖basePointSpinor‖)) (by norm_num) (by norm_num)
  obtain ⟨C2, hC2⟩ := hU j C1
  obtain ⟨Cs, hCs⟩ : ∃ Cs, ∀ i ≤ j, ∀ z, iteratedFDerivNorm i hyperbolicProductSeed z ≤ Cs := by
    choose D hD using (Fact.out : SeedReferenceProperties).2.1
    refine ⟨∑ i ∈ Finset.range (j + 1), |D i|, fun i hi z => (hD i z).trans ((le_abs_self _).trans
      (Finset.single_le_sum (f := fun i => |D i|) (fun _ _ => abs_nonneg _)
        (Finset.mem_range.2 (by omega))))⟩
  refine ⟨‖fieldOfCoordComponents‖ * C2 + Cs, fun R c e hc he heK hz i hi z hzR => ?_⟩
  have hb := ball_subset_openExterior_of_mem_closedExterior hzR
  have hzE : z ∈ openExterior R := hb (mem_ball_self (by norm_num))
  have hsmb : hyperbolicPlaneProductMetric.IsSmoothPositiveOn (ball z (1 / 4)) := ⟨isOpen_ball, hmH.contDiffOn_logConformalFactor.mono (Set.subset_univ _),
    hmH.contDiffOn_firstFiberWarp.mono (Set.subset_univ _), hmH.contDiffOn_secondFiberWarp.mono (Set.subset_univ _), fun x _ => hmH.fiberWarps_pos x trivial⟩
  obtain ⟨g, hg, hgb⟩ := hC1 hyperbolicPlaneProductMetric z c e hsmb (hc.mono hb) (he.mono hb) (fun x hx => (hz x (hb hx)).1)
    (iteratedFDerivBoundedOn_mono heK (le_max_left _ _) hb) (iteratedFDerivBoundedOn_mono hKc (le_max_right _ _) (Set.subset_univ _))
    (fun x hx => by
      obtain ⟨-, h3, h4, h5, h6⟩ := hz x (hb hx)
      refine ⟨h3, ?_, h5.trans (le_max_left _ _), h6.trans (le_max_left _ _)⟩
      have h7 : ‖spinorField c x‖ ≤ ‖spinorField c x - basePointSpinor‖ + ‖basePointSpinor‖ := by
        simpa using norm_add_le (spinorField c x - basePointSpinor) basePointSpinor
      exact (h7.trans (add_le_add_left h4.1 _)).trans (le_max_right _ _))
  have hcm : IteratedFDerivBoundedOn j C2 (PlanarFieldEquations.coordComponents hyperbolicPlaneProductMetric c) {z} := hC2 hyperbolicPlaneProductMetric (ball z (1 / 4)) c g z hsmb
    (mem_ball_self (by norm_num)) (hc.mono hb) hg (fun x hx => (hz x (hb hx)).2.2.1)
    (fun k hk x hx => by
      rw [Set.mem_singleton_iff.1 hx]
      exact hgb k hk z (mem_ball_self (by norm_num)))
  have hcA : ContDiffAt ℝ ∞ c z := hc.contDiffAt ((isOpen_openExterior R).mem_nhds hzE)
  have hiN : ((i : ℕ) : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  have hcmA : ContDiffAt ℝ ∞ (PlanarFieldEquations.coordComponents hyperbolicPlaneProductMetric c) z := by
    have : PlanarFieldEquations.coordComponents hyperbolicPlaneProductMetric c = fieldCoordComponents ∘ c := funext fun x => coordComponents_hyperbolicMetric_apply c x
    rw [this]
    exact fieldCoordComponents.contDiff.contDiffAt.comp z hcA
  have hceq : c = fieldOfCoordComponents ∘ PlanarFieldEquations.coordComponents hyperbolicPlaneProductMetric c := by
    funext x
    simp [coordComponents_hyperbolicMetric_apply, fieldOfCoordComponents_coordComponents]
  have hc1 : ‖iteratedFDeriv ℝ i c z‖ ≤ ‖fieldOfCoordComponents‖ * C2 := by
    have h3 := fieldOfCoordComponents.norm_iteratedFDeriv_comp_left hcmA hiN
    rw [← hceq] at h3
    exact h3.trans (mul_le_mul_of_nonneg_left (hcm i hi z rfl) (norm_nonneg _))
  rw [iteratedFDeriv_sub_apply (hcA.of_le hiN) (hsm.contDiffAt.of_le hiN)]
  exact (norm_sub_le _ _).trans (add_le_add hc1 (hCs i hi z))

instance instFactExteriorDerivBoundsOfSlice [Fact LocalHigherOrderBoundsInGauge] [Fact UnitaryGaugeDerivBoundsTransfer]
    [Fact MetricCoefficientsBounded] [Fact SeedReferenceProperties] [Fact InterpolatedMetricFamilyProperties] : Fact ExteriorDerivBoundsOfSlice :=
  ⟨exteriorDerivBoundsOfSlice_of_localBounds⟩

end MonopoleEquations
