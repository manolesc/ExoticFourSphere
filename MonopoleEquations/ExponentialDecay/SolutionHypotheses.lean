import MonopoleEquations.ExponentialDecay.FieldComponentSmoothness
open scoped ContDiff Topology
open Filter Metric
noncomputable section
namespace MonopoleEquations
namespace UniformIteratedDerivBounds
open PlanarFieldEquations

structure SolutionHypotheses (t₀ t' M Y S' τ : ℝ) (y : Fin 4 → ℝ) (u : ℂ → FieldSpace) : Prop where
  parameter_mem_Icc : τ ∈ Set.Icc (0 : ℝ) 1
  norm_le : ‖y‖ ≤ Y
  contDiffOn : ContDiffOn ℝ ∞ u (leftHalfPlane S')
  fieldEquations_eq_zero : ∀ w ∈ leftHalfPlane S', fieldEquations (doubletCouplings t₀ t') (cylinderMetric τ) u w = 0 ∧ potentialRe (cylinderMetric τ) u w = 0 ∧
    ‖spinorField u w‖ ≤ M ∧ ‖firstFiberPotential u w‖ ≤ M ∧ ‖secondFiberPotential u w‖ ≤ M
  exists_cylinder_decay_bound : ∃ C', ExpBoundedOnLeftHalfPlane (1 / 10) 0 C' (shiftedPotentialIm τ y u)

theorem isEquivariant_zero : (0 : BoundedPolynomialMap).IsEquivariant := by
  intro g _
  funext d
  ext v
  simp [BoundedPolynomialMap.conjugate]

theorem ball_subset_leftHalfPlane (s₁ μ : ℝ) (w : ℂ) (hw : w.re ≤ s₁) : ball w μ ⊆ leftHalfPlane (s₁ + μ) := by
  intro z hz
  simp only [leftHalfPlane, Set.mem_setOf_eq]
  have h1 : |z.re - w.re| ≤ ‖z - w‖ := by simpa using Complex.abs_re_le_norm (z - w)
  rw [mem_ball, dist_eq_norm] at hz
  have := (abs_sub_lt_iff.1 (h1.trans_lt hz)).1
  linarith

theorem isSmoothPositiveOn_of_univ {m : WarpedMetric} (h : m.IsSmoothPositiveOn Set.univ) {V : Set ℂ} (hV : IsOpen V) : m.IsSmoothPositiveOn V :=
  ⟨hV, h.contDiffOn_logConformalFactor.mono (Set.subset_univ _), h.contDiffOn_firstFiberWarp.mono (Set.subset_univ _), h.contDiffOn_secondFiberWarp.mono (Set.subset_univ _),
    fun z _ => h.fiberWarps_pos z trivial⟩

theorem iteratedFDerivBoundedOn_singleton_of_mem {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℂ → E} {S : Set ℂ} {w : ℂ}
    (hw : w ∈ S) {k : ℕ} {L : ℝ} (h : IteratedFDerivBoundedOn k L f S) : IteratedFDerivBoundedOn k L f {w} := fun i hi x hx => by
  rw [Set.mem_singleton_iff.1 hx]
  exact h i hi w hw

theorem iteratedFDerivBoundedOn_succ_fiberPotentials_of_potentialIm [Fact LocalHigherOrderBoundsInGauge] [Fact TransitionFunctionBounds] [Fact MetricCoefficientsBounded] [Fact GaugeActionCoordFormulas] [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary]
    (t₀ t' : ℝ) (ht₀ : 1 ≤ t₀) (ht' : 2 < t') (M Y s₁ μ : ℝ) (hμ : 0 < μ) (j : ℕ) (K₀ : ℝ) :
    ∃ C, ∀ τ y u, SolutionHypotheses t₀ t' M Y (s₁ + μ) τ y u → ∀ w : ℂ, w.re ≤ s₁ → IteratedFDerivBoundedOn j K₀ (potentialIm (cylinderMetric τ) u) {w} →
      IteratedFDerivBoundedOn (j + 1) C (firstFiberPotential u) {w} ∧ IteratedFDerivBoundedOn (j + 1) C (secondFiberPotential u) {w} ∧ IteratedFDerivBoundedOn (j + 1) C (spinorField u) {w} := by
  obtain ⟨K, hK⟩ := (Fact.out : MetricCoefficientsBounded).1 (s₁ + μ)
  set Kc : ℝ := ∑ i ∈ Finset.range (j + 2), |K i| with hKc
  have hKc0 : 0 ≤ Kc := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hKci : ∀ i ≤ j + 1, K i ≤ Kc := fun i hi => (le_abs_self _).trans
    (Finset.single_le_sum (f := fun i => |K i|) (fun _ _ => abs_nonneg _) (Finset.mem_range.2 (by omega)))
  obtain ⟨C₁, hC₁⟩ := (Fact.out : LocalHigherOrderBoundsInGauge) t₀ t' ht₀ ht' (j + 1) (μ / 2) μ Kc M (by positivity)
    (by linarith)
  set K₂ := max (max K₀ C₁) 0 with hK₂
  obtain ⟨C₂, hC₂⟩ := (Fact.out : TransitionFunctionBounds) j K₂
  set K₃ := max C₂ C₁ with hK₃
  obtain ⟨Ca, hCa⟩ := exists_iteratedFDerivBoundedOn_comp_prod (fun p : GaugeAmbientAlgebra 2 2 × GaugeAlgebra => InfinitesimalGaugeAlgebra.adjointAction (star p.1) p.2) contDiff_adjointAction_star (j + 1) K₃
  obtain ⟨Cp, hCp⟩ := exists_iteratedFDerivBoundedOn_comp_prod (fun p : GaugeAmbientAlgebra 2 2 × MatterSpace => bifundamentalDoubletFirstRep.groupAction (star p.1) p.2) (contDiff_groupAction_star Fact.out) (j + 1) K₃
  refine ⟨max Ca Cp, fun τ y u hu w hw hAh => ?_⟩
  obtain ⟨hmU, hcoef, -⟩ := hK τ hu.parameter_mem_Icc
  have hBo : IsOpen (ball w μ) := isOpen_ball
  have hwB : w ∈ ball w μ := mem_ball_self hμ
  have hBH : ball w μ ⊆ leftHalfPlane (s₁ + μ) := ball_subset_leftHalfPlane s₁ μ w hw
  have hmB : (cylinderMetric τ).IsSmoothPositiveOn (ball w μ) := isSmoothPositiveOn_of_univ hmU hBo
  have huB : ContDiffOn ℝ ∞ u (ball w μ) := hu.contDiffOn.mono hBH
  obtain ⟨g, hg, hbd⟩ := hC₁ (cylinderMetric τ) w u 0 hmB huB contDiffOn_const (fun _ _ => isEquivariant_zero)
    (fun i _ z _ => by simp [hKc0])
    (fun i hi z hz => by
      have := hcoef i z (le_of_lt (hBH hz))
      simp only [zero_mul, Real.exp_zero, mul_one] at this
      exact this.trans (hKci i hi))
    (fun z hz => by
      obtain ⟨h1, -, h3, h4, h5⟩ := hu.fieldEquations_eq_zero z (hBH hz)
      refine ⟨?_, h3, h4, h5⟩
      simp [perturbedEquations, BoundedPolynomialMap.eval, h1])
  have GF := (Fact.out : GaugeActionCoordFormulas) (cylinderMetric τ) (ball w μ) hmB g hg u huB
  have hc' : ContDiffOn ℝ ∞ (planarGaugeAction (cylinderMetric τ) g u) (ball w μ) := GF.1
  have hsub : ball w (μ / 2) ⊆ ball w μ := ball_subset_ball (by linarith)
  have hw2 : w ∈ ball w (μ / 2) := mem_ball_self (by linarith)
  obtain ⟨bAt, bAh, ba1, ba3, bph⟩ := iteratedFDerivBoundedOn_components_of_coordComponents hBo hmB.contDiffOn_logConformalFactor hc' hsub hbd
  have hK₂0 : (0 : ℝ) ≤ K₂ := le_max_right _ _
  have hK₀₂ : K₀ ≤ K₂ := le_max_of_le_left (le_max_left _ _)
  have hC₁₂ : C₁ ≤ K₂ := le_max_of_le_left (le_max_right _ _)
  have hAt0 : IteratedFDerivBoundedOn j K₂ (potentialRe (cylinderMetric τ) u) {w} := by
    refine iteratedFDerivBoundedOn_singleton_congr hBo (g := fun _ => (0 : GaugeAlgebra)) (fun z hz => (hu.fieldEquations_eq_zero z (hBH hz)).2.1) hwB ?_
    intro i _ x _
    simp [hK₂0]
  have hgb : IteratedFDerivBoundedOn (j + 1) C₂ g {w} := hC₂ (ball w μ) g (potentialRe (cylinderMetric τ) u) (potentialIm (cylinderMetric τ) u) w hBo hwB hg
    (contDiffOn_potentialRe hmB.contDiffOn_logConformalFactor huB) (contDiffOn_potentialIm hmB.contDiffOn_logConformalFactor huB) hAt0 (iteratedFDerivBoundedOn_mono hAh le_rfl hK₀₂)
    (iteratedFDerivBoundedOn_singleton_congr hBo (fun z hz => ((GF.2.2.2 z hz).1).symm) hwB
      (iteratedFDerivBoundedOn_mono (iteratedFDerivBoundedOn_singleton_of_mem hw2 bAt) (by omega) hC₁₂))
    (iteratedFDerivBoundedOn_singleton_congr hBo (fun z hz => ((GF.2.2.2 z hz).2.1).symm) hwB
      (iteratedFDerivBoundedOn_mono (iteratedFDerivBoundedOn_singleton_of_mem hw2 bAh) (by omega) hC₁₂))
  have hga : IteratedFDerivBoundedOn (j + 1) K₃ g {w} := iteratedFDerivBoundedOn_mono hgb le_rfl (le_max_left _ _)
  have inv := fun z hz => fiberPotentials_spinorField_eq_star_gaugeAction (cylinderMetric τ) (ball w μ) hmB g hg u huB z hz
  have r1 := hCa g (firstFiberPotential (planarGaugeAction (cylinderMetric τ) g u)) (ball w μ) w hBo hwB hg.contDiffOn (contDiffOn_firstFiberPotential hc') hga
    (iteratedFDerivBoundedOn_mono (iteratedFDerivBoundedOn_singleton_of_mem hw2 ba1) le_rfl (le_max_right _ _))
  have r3 := hCa g (secondFiberPotential (planarGaugeAction (cylinderMetric τ) g u)) (ball w μ) w hBo hwB hg.contDiffOn (contDiffOn_secondFiberPotential hc') hga
    (iteratedFDerivBoundedOn_mono (iteratedFDerivBoundedOn_singleton_of_mem hw2 ba3) le_rfl (le_max_right _ _))
  have rp := hCp g (spinorField (planarGaugeAction (cylinderMetric τ) g u)) (ball w μ) w hBo hwB hg.contDiffOn (contDiffOn_spinorField hc') hga
    (iteratedFDerivBoundedOn_mono (iteratedFDerivBoundedOn_singleton_of_mem hw2 bph) le_rfl (le_max_right _ _))
  exact ⟨iteratedFDerivBoundedOn_singleton_congr hBo (fun z hz => (inv z hz).1) hwB (iteratedFDerivBoundedOn_mono r1 le_rfl (le_max_left _ _)),
    iteratedFDerivBoundedOn_singleton_congr hBo (fun z hz => (inv z hz).2.1) hwB (iteratedFDerivBoundedOn_mono r3 le_rfl (le_max_left _ _)),
    iteratedFDerivBoundedOn_singleton_congr hBo (fun z hz => (inv z hz).2.2) hwB (iteratedFDerivBoundedOn_mono rp le_rfl (le_max_right _ _))⟩

end UniformIteratedDerivBounds
end MonopoleEquations
