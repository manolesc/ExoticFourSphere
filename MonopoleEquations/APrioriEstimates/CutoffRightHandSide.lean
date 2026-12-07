import MonopoleEquations.APrioriEstimates.FibreCutoff
open scoped Quaternion RealInnerProductSpace ContDiff Topology Manifold
open Filter Set Metric
noncomputable section
namespace MonopoleEquations
namespace FibreCutoffPerturbation

section
variable {Y W : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup W] [NormedSpace ℝ W]
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

theorem exists_bound_iteratedFDeriv_of_vanishing {F : ℝ × (RealFourSpace × V) → W} {O : Set RealFourSpace} (hO : IsOpen O)
    (hF : ContDiffOn ℝ ∞ F (univ ×ˢ (O ×ˢ univ))) {R : ℝ} (hR : ∀ t y v, R < ‖v‖ → F (t, (y, v)) = 0)
    {K : Set RealFourSpace} (hK : IsCompact K) (hKO : K ⊆ O) (t₀ : ℝ) (d : ℕ) :
    ∃ C, ∀ t ∈ Icc (t₀ - 1) (t₀ + 1), ∀ j ≤ d, ∀ y ∈ K, ∀ v : V,
      ‖iteratedFDeriv ℝ j (fun z => F (t, z)) (y, v)‖ ≤ C := by
  obtain ⟨C, hC⟩ := exists_bound_iteratedFDeriv_parametric (hO.prod isOpen_univ) hF (hK.prod (isCompact_closedBall (0 : V) R))
    (prod_mono hKO (subset_univ _)) t₀ d
  refine ⟨max C 0, fun t ht j hj y hy v => ?_⟩
  by_cases hv : ‖v‖ ≤ R
  · exact (hC t ht j hj (y, v) ⟨hy, by simpa using hv⟩).trans (le_max_left _ _)
  · push Not at hv
    have hev : (fun z => F (t, z)) =ᶠ[𝓝 (y, v)] fun _ => (0 : W) := by
      have ho : IsOpen {z : RealFourSpace × V | R < ‖z.2‖} := isOpen_lt continuous_const (continuous_norm.comp continuous_snd)
      filter_upwards [ho.mem_nhds hv] with z hz
      exact hR t z.1 z.2 hz
    rw [(hev.iteratedFDeriv ℝ j).eq_of_nhds, iteratedFDeriv_fun_zero]
    simp
end

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X} {P : QuaternionicRepresentation r s V} {B : LiftedPrincipalBundle P 𝒜}

theorem isOpen_chartTarget (a : Fin 𝒜.numCharts) : IsOpen (𝒜.chartTarget a) := (𝒜.chart a).open_target

def cutoffRhsAlgebraComponent (N : ℝ → 𝒜.LocalFamily (V → EquationFibre r s V)) (K₀ t : ℝ) (a : Fin 𝒜.numCharts) (b : Fin 3) (z : RealFourSpace × V) : InfinitesimalGaugeAlgebra r s :=
  fibreCutoff K₀ z.2 • (N t a z.1 z.2).fst b
def cutoffRhsFibreComponent (N : ℝ → 𝒜.LocalFamily (V → EquationFibre r s V)) (K₀ t : ℝ) (a : Fin 𝒜.numCharts) (z : RealFourSpace × V) : V :=
  fibreCutoff K₀ z.2 • (N t a z.1 z.2).snd

theorem contDiffOn_pointwisePerturbation {N : ℝ → 𝒜.LocalFamily (V → EquationFibre r s V)} (hN : IsEquivariantPointwisePerturbation B N) (a : Fin 𝒜.numCharts) :
    ContDiffOn ℝ ∞ (fun p : ℝ × (RealFourSpace × V) => N p.1 a p.2.1 p.2.2) (univ ×ˢ (𝒜.chartTarget a ×ˢ univ)) :=
  hN.isSmoothFibreMapFamily.contDiffOn a

theorem contDiffOn_cutoffRhsAlgebraComponent_jointly {N : ℝ → 𝒜.LocalFamily (V → EquationFibre r s V)} (hN : IsEquivariantPointwisePerturbation B N) (K₀ : ℝ) (a : Fin 𝒜.numCharts) (b : Fin 3) :
    ContDiffOn ℝ ∞ (fun p : ℝ × (RealFourSpace × V) => cutoffRhsAlgebraComponent N K₀ p.1 a b p.2) (univ ×ˢ (𝒜.chartTarget a ×ˢ univ)) := by
  have h1 := ((piLpProj (InfinitesimalGaugeAlgebra r s) b).comp (equationFibreFst : EquationFibre r s V →L[ℝ] SelfDualTensor (InfinitesimalGaugeAlgebra r s))).contDiff.comp_contDiffOn
    (contDiffOn_pointwisePerturbation hN a)
  have h2 : ContDiff ℝ ∞ (fun p : ℝ × (RealFourSpace × V) => fibreCutoff K₀ p.2.2) :=
    (contDiff_fibreCutoff K₀).comp (contDiff_snd.comp contDiff_snd)
  exact h2.contDiffOn.smul h1

theorem contDiffOn_cutoffRhsFibreComponent_jointly {N : ℝ → 𝒜.LocalFamily (V → EquationFibre r s V)} (hN : IsEquivariantPointwisePerturbation B N) (K₀ : ℝ) (a : Fin 𝒜.numCharts) :
    ContDiffOn ℝ ∞ (fun p : ℝ × (RealFourSpace × V) => cutoffRhsFibreComponent N K₀ p.1 a p.2) (univ ×ˢ (𝒜.chartTarget a ×ˢ univ)) := by
  have h1 := (equationFibreSnd : EquationFibre r s V →L[ℝ] V).contDiff.comp_contDiffOn (contDiffOn_pointwisePerturbation hN a)
  have h2 : ContDiff ℝ ∞ (fun p : ℝ × (RealFourSpace × V) => fibreCutoff K₀ p.2.2) :=
    (contDiff_fibreCutoff K₀).comp (contDiff_snd.comp contDiff_snd)
  exact h2.contDiffOn.smul h1

theorem cutoffRhsAlgebraComponent_eq_zero (N : ℝ → 𝒜.LocalFamily (V → EquationFibre r s V)) (K₀ t : ℝ) a b (y : RealFourSpace) (v : V)
    (h : |K₀| + 1 < ‖v‖) : cutoffRhsAlgebraComponent N K₀ t a b (y, v) = 0 := by
  simp [cutoffRhsAlgebraComponent, fibreCutoff_eq_zero_of_lt_norm h]
theorem cutoffRhsFibreComponent_eq_zero (N : ℝ → 𝒜.LocalFamily (V → EquationFibre r s V)) (K₀ t : ℝ) a (y : RealFourSpace) (v : V)
    (h : |K₀| + 1 < ‖v‖) : cutoffRhsFibreComponent N K₀ t a (y, v) = 0 := by
  simp [cutoffRhsFibreComponent, fibreCutoff_eq_zero_of_lt_norm h]

theorem cutoffRhsAlgebraComponent_eq_of_norm_le (N : ℝ → 𝒜.LocalFamily (V → EquationFibre r s V)) {K₀ : ℝ} t a b (y : RealFourSpace) {v : V} (h : ‖v‖ ≤ K₀) :
    cutoffRhsAlgebraComponent N K₀ t a b (y, v) = (N t a y v).fst b := by
  simp [cutoffRhsAlgebraComponent, fibreCutoff_eq_one_of_norm_le h]
theorem cutoffRhsFibreComponent_eq_of_norm_le (N : ℝ → 𝒜.LocalFamily (V → EquationFibre r s V)) {K₀ : ℝ} t a (y : RealFourSpace) {v : V} (h : ‖v‖ ≤ K₀) :
    cutoffRhsFibreComponent N K₀ t a (y, v) = (N t a y v).snd := by
  simp [cutoffRhsFibreComponent, fibreCutoff_eq_one_of_norm_le h]

theorem perturbation_fst_groupAction_eq_adjointAction {N : ℝ → 𝒜.LocalFamily (V → EquationFibre r s V)} (hN : IsEquivariantPointwisePerturbation B N) t a {y : RealFourSpace} (hy : y ∈ 𝒜.chartTarget a)
    {g : GaugeAmbientAlgebra r s} (hg : g ∈ unitary (GaugeAmbientAlgebra r s)) (v : V) (b : Fin 3) :
    (N t a y (P.groupAction g v)).fst b = InfinitesimalGaugeAlgebra.adjointAction g ((N t a y v).fst b) := by
  rw [hN.apply_groupAction_eq t a y hy g hg v]
  simp [FibreAlgebra.actOnEquation, gaugeToFibreAlgebra_adjointPart, selfDualTensorMap_one_apply]
theorem perturbation_snd_groupAction_eq_groupAction {N : ℝ → 𝒜.LocalFamily (V → EquationFibre r s V)} (hN : IsEquivariantPointwisePerturbation B N) t a {y : RealFourSpace} (hy : y ∈ 𝒜.chartTarget a)
    {g : GaugeAmbientAlgebra r s} (hg : g ∈ unitary (GaugeAmbientAlgebra r s)) (v : V) :
    (N t a y (P.groupAction g v)).snd = P.groupAction g ((N t a y v).snd) := by
  rw [hN.apply_groupAction_eq t a y hy g hg v]
  simp [FibreAlgebra.actOnEquation, gaugeToFibreAlgebra_negativePart]

theorem cutoffRhsAlgebraComponent_groupAction_eq_adjointAction (hP : P.IsQuaternionicUnitary) {N : ℝ → 𝒜.LocalFamily (V → EquationFibre r s V)} (hN : IsEquivariantPointwisePerturbation B N) (K₀ t : ℝ) a b :
    ∀ y ∈ 𝒜.chartTarget a, ∀ g ∈ unitary (GaugeAmbientAlgebra r s), ∀ v,
      cutoffRhsAlgebraComponent N K₀ t a b (y, P.groupAction g v) = InfinitesimalGaugeAlgebra.adjointAction g (cutoffRhsAlgebraComponent N K₀ t a b (y, v)) := by
  intro y hy g hg v
  simp only [cutoffRhsAlgebraComponent, fibreCutoff_groupAction hP hg, perturbation_fst_groupAction_eq_adjointAction hN t a hy hg v b, map_smul]
theorem cutoffRhsFibreComponent_groupAction_eq_groupAction (hP : P.IsQuaternionicUnitary) {N : ℝ → 𝒜.LocalFamily (V → EquationFibre r s V)} (hN : IsEquivariantPointwisePerturbation B N) (K₀ t : ℝ) a :
    ∀ y ∈ 𝒜.chartTarget a, ∀ g ∈ unitary (GaugeAmbientAlgebra r s), ∀ v,
      cutoffRhsFibreComponent N K₀ t a (y, P.groupAction g v) = P.groupAction g (cutoffRhsFibreComponent N K₀ t a (y, v)) := by
  intro y hy g hg v
  simp only [cutoffRhsFibreComponent, fibreCutoff_groupAction hP hg, perturbation_snd_groupAction_eq_groupAction hN t a hy hg v, map_smul]

theorem exists_uniform_bound_frame_iteratedFDeriv {M : ℝ → CompatibleMetric B} (hM : CompatibleMetric.IsSmoothFamily M) (a : Fin 𝒜.numCharts) {K : Set RealFourSpace}
    (hK : IsCompact K) (hKU : K ⊆ 𝒜.chartTarget a) (t₀ : ℝ) (d : ℕ) :
    ∃ C, ∀ t ∈ Icc (t₀ - 1) (t₀ + 1), ∀ x ∈ K,
      ‖((M t).frame a).coframe x‖ ≤ C ∧ ∀ j ≤ d, ‖iteratedFDeriv ℝ j ((M t).frame a) x‖ ≤ C := by
  obtain ⟨C, hC⟩ := exists_bound_iteratedFDeriv_parametric (isOpen_chartTarget a) (hM a) hK hKU t₀ d
  have hco : ContinuousOn (fun p : ℝ × RealFourSpace => ((M p.1).frame a).coframe p.2) (Icc (t₀ - 1) (t₀ + 1) ×ˢ K) := by
    intro p hp
    have hinv := ((M p.1).frame_isSmoothOn a).isInvertible p.2 (hKU hp.2)
    obtain ⟨Mq, hMq⟩ := hinv
    have h1 : ContinuousAt ContinuousLinearMap.inverse ((M p.1).frame a p.2) := by
      rw [← hMq]; exact (contDiffAt_map_inverse (n := 0) Mq).continuousAt
    have h2 : ContinuousWithinAt (fun p : ℝ × RealFourSpace => (M p.1).frame a p.2) (Icc (t₀ - 1) (t₀ + 1) ×ˢ K) p :=
      ((hM a).continuousOn.mono (prod_mono (subset_univ _) hKU)) p hp
    show ContinuousWithinAt (ContinuousLinearMap.inverse ∘ fun p : ℝ × RealFourSpace => (M p.1).frame a p.2) _ p
    exact ContinuousAt.comp_continuousWithinAt h1 h2
  obtain ⟨C', hC'⟩ := (isCompact_Icc.prod hK).exists_bound_of_continuousOn hco
  refine ⟨max C C', fun t ht x hx => ⟨(hC' (t, x) ⟨ht, hx⟩).trans (le_max_right _ _),
    fun j hj => (hC t ht j hj x hx).trans (le_max_left _ _)⟩⟩

end FibreCutoffPerturbation
end MonopoleEquations
