import MonopoleEquations.RadialAndCylinderGauges.SmoothUnitaryGaugeGroupLaws
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open Filter
noncomputable section
namespace MonopoleEquations
namespace GaugeEquivalentConfigurations
open PlanarFieldEquations

theorem spinorField_tendsto_basePointSpinor [Fact WeightedVariationCharacterization] {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) {y : Fin 4 → ℝ} {c : ℂ → FieldSpace}
    (hc : WeightedConfiguration τ y c) : ∀ ε > 0, ∃ R, ∀ z : ℂ, R ≤ ‖z‖ → ‖spinorField c z - basePointSpinor‖ < ε := by
  intro ε hε
  have hT := (((Fact.out : WeightedVariationCharacterization) τ hτ).2.2 y c hc).2.2.2.2.2.2.1
  have hT2 := ((orthogonalSumSnd (CotangentTensor GaugeAlgebra) MatterSpace).continuous.tendsto 0).comp hT
  rw [map_zero] at hT2
  have hE := (Metric.tendsto_nhds.1 hT2) ε hε
  rw [← Metric.cobounded_eq_cocompact, ← comap_norm_atTop, eventually_comap, eventually_atTop] at hE
  obtain ⟨R, hR⟩ := hE
  refine ⟨R, fun z hz => ?_⟩
  have h := hR ‖z‖ hz z rfl
  have e : orthogonalSumSnd (CotangentTensor GaugeAlgebra) MatterSpace (c z - hyperbolicProductSeed z) = spinorField c z - basePointSpinor := by rw [map_sub]; rfl
  simpa only [Function.comp, dist_zero_right, e] using h

section
variable [Fact CylinderCoverProperties] [Fact WeightedVariationCharacterization] [Fact GaugeActionCoordFormulas] [Fact CylinderChartProperties]

theorem spinorField_exp_of_gaugeAction_eq {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) {y : Fin 4 → ℝ} {c c' : ℂ → FieldSpace} {G : ℂ → GaugeAmbientAlgebra 2 2}
    (hc : WeightedConfiguration τ y c) (hG : IsSmoothUnitaryGauge Set.univ G) (hGc : toCylinderFrame c' = planarGaugeAction (cylinderMetric τ) G (toCylinderFrame c)) (w : ℂ) :
    spinorField c' (Complex.exp w) = bifundamentalDoubletFirstRep.groupAction (G w) (spinorField c (Complex.exp w)) := by
  obtain ⟨-, hcover, -⟩ := (Fact.out : CylinderCoverProperties)
  have hm := ((Fact.out : CylinderChartProperties).1 τ hτ).1.isSmoothPositiveOn_source
  have hcs := (((Fact.out : WeightedVariationCharacterization) τ hτ).2.2 y c hc).1
  have hF := (hcover c).2.2.2.2.1 hcs
  rw [← (hcover c').2.1 w, ← (hcover c).2.1 w, spinorPlaneFrame, spinorPlaneFrame, hGc, spinorField_gaugeAction hm hG hF, quaternionMul_groupAction_comm]

variable [Fact BasePointOrbitFree] [Fact ActionKernelProperties]

theorem exists_near_actionKernel_of_gaugeAction_eq {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) {y y' : Fin 4 → ℝ} {c c' : ℂ → FieldSpace}
    {G : ℂ → GaugeAmbientAlgebra 2 2} (hc : WeightedConfiguration τ y c) (hc' : WeightedConfiguration τ y' c') (hG : IsSmoothUnitaryGauge Set.univ G)
    (hGc : toCylinderFrame c' = planarGaugeAction (cylinderMetric τ) G (toCylinderFrame c)) :
    ∀ η > 0, ∃ S : ℝ, ∀ x : ℂ, S < x.re → ∃ γ ∈ actionKernel, ‖G x - γ‖ ≤ η := by
  intro η hη
  obtain ⟨C, hC⟩ := (Fact.out : BasePointOrbitFree)
  have hε0 : 0 < η / (|C| + 1) := div_pos hη (by positivity)
  obtain ⟨R1, hR1⟩ := spinorField_tendsto_basePointSpinor hτ hc (η / (|C| + 1) / 2) (by linarith)
  obtain ⟨R2, hR2⟩ := spinorField_tendsto_basePointSpinor hτ hc' (η / (|C| + 1) / 2) (by linarith)
  refine ⟨Real.log (max (max R1 R2) 1), fun x hx => ?_⟩
  have hxn : max (max R1 R2) 1 < ‖Complex.exp x‖ := by
    rw [Complex.norm_exp]; exact (Real.log_lt_iff_lt_exp (by positivity)).1 hx
  have hR1x : R1 ≤ ‖Complex.exp x‖ := le_of_lt (lt_of_le_of_lt
    (le_trans (le_max_left R1 R2) (le_max_left _ 1)) hxn)
  have hR2x : R2 ≤ ‖Complex.exp x‖ := le_of_lt (lt_of_le_of_lt
    (le_trans (le_max_right R1 R2) (le_max_left _ 1)) hxn)
  have hu := hG.mem_unitary x trivial
  obtain ⟨γ, hγu, hγ1, hγ⟩ := hC (G x) hu
  refine ⟨γ, ⟨hγu, hγ1⟩, ?_⟩
  have hd : ‖bifundamentalDoubletFirstRep.groupAction (G x) basePointSpinor - basePointSpinor‖ < η / (|C| + 1) := by
    have e : bifundamentalDoubletFirstRep.groupAction (G x) basePointSpinor - basePointSpinor = bifundamentalDoubletFirstRep.groupAction (G x) (basePointSpinor - spinorField c (Complex.exp x)) +
        (spinorField c' (Complex.exp x) - basePointSpinor) := by
      rw [spinorField_exp_of_gaugeAction_eq hτ hc hG hGc x, map_sub]; abel
    rw [e]
    calc _ ≤ ‖bifundamentalDoubletFirstRep.groupAction (G x) (basePointSpinor - spinorField c (Complex.exp x))‖ + ‖spinorField c' (Complex.exp x) - basePointSpinor‖ :=
          norm_add_le _ _
      _ = ‖spinorField c (Complex.exp x) - basePointSpinor‖ + ‖spinorField c' (Complex.exp x) - basePointSpinor‖ := by rw [norm_groupAction_of_mem_unitary hu, norm_sub_rev]
      _ < η / (|C| + 1) / 2 + η / (|C| + 1) / 2 := add_lt_add (hR1 _ hR1x) (hR2 _ hR2x)
      _ = η / (|C| + 1) := by ring
  calc ‖G x - γ‖ ≤ C * ‖bifundamentalDoubletFirstRep.groupAction (G x) basePointSpinor - basePointSpinor‖ := hγ
    _ ≤ |C| * ‖bifundamentalDoubletFirstRep.groupAction (G x) basePointSpinor - basePointSpinor‖ := mul_le_mul_of_nonneg_right (le_abs_self C) (norm_nonneg _)
    _ ≤ |C| * (η / (|C| + 1)) := mul_le_mul_of_nonneg_left hd.le (abs_nonneg C)
    _ ≤ η := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith [abs_nonneg C]

theorem exists_actionKernel_mul_tendsto_one {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) {y y' : Fin 4 → ℝ} {c c' : ℂ → FieldSpace}
    {G : ℂ → GaugeAmbientAlgebra 2 2} (hc : WeightedConfiguration τ y c) (hc' : WeightedConfiguration τ y' c') (hG : IsSmoothUnitaryGauge Set.univ G)
    (hGc : toCylinderFrame c' = planarGaugeAction (cylinderMetric τ) G (toCylinderFrame c)) :
    ∃ γ0 ∈ actionKernel, ∀ η > 0, ∃ S : ℝ, ∀ x : ℂ, S < x.re → ‖γ0 * G x - 1‖ ≤ η := by
  obtain ⟨-, -, h3, -, -, -, -, -, -, -, -, -, -, -, -, h16, -, h18⟩ := (Fact.out : ActionKernelProperties)
  have hcont : Continuous G := (contDiffOn_univ.1 hG.contDiffOn).continuous
  have key : ∀ η > 0, η < 1 → ∃ S : ℝ, ∃ γ ∈ actionKernel, ∀ x : ℂ, S < x.re → ‖G x - γ‖ ≤ η := by
    intro η hη hη1
    obtain ⟨S, hS⟩ := exists_near_actionKernel_of_gaugeAction_eq hτ hc hc' hG hGc η hη
    obtain ⟨γ, hγ, hγS⟩ := (h18 ℂ {x : ℂ | S < x.re} G (convex_halfSpace_re_gt S).isPreconnected
      hcont.continuousOn).2 η hη1 (fun x hx => hS x hx) ⟨((S + 1 : ℝ) : ℂ), by simp⟩
    exact ⟨S, γ, hγ, fun x hx => hγS x hx⟩
  obtain ⟨S0, γ0, hγ0, h0⟩ := key (1 / 2) (by norm_num) (by norm_num)
  refine ⟨γ0, hγ0, fun η hη => ?_⟩
  have hm1 : min η (1 / 2) < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  obtain ⟨S1, γ1, hγ1, h1⟩ := key (min η (1 / 2)) (lt_min hη (by norm_num)) hm1
  have heq : γ0 = γ1 := by
    have hx0 : S0 < (((max S0 S1 + 1 : ℝ) : ℂ)).re := by
      simp only [Complex.ofReal_re]; linarith [le_max_left S0 S1]
    have hx1 : S1 < (((max S0 S1 + 1 : ℝ) : ℂ)).re := by
      simp only [Complex.ofReal_re]; linarith [le_max_right S0 S1]
    have a := h0 _ hx0
    have b := h1 _ hx1
    apply ((h3 γ0 hγ0).2.2.2.1 γ1 hγ1).2
    calc ‖γ0 - γ1‖ = ‖(G ((max S0 S1 + 1 : ℝ) : ℂ) - γ1) - (G ((max S0 S1 + 1 : ℝ) : ℂ) - γ0)‖ := by
          congr 1; abel
      _ ≤ ‖G ((max S0 S1 + 1 : ℝ) : ℂ) - γ1‖ + ‖G ((max S0 S1 + 1 : ℝ) : ℂ) - γ0‖ := norm_sub_le _ _
      _ ≤ min η (1 / 2) + 1 / 2 := add_le_add b a
      _ < 2 := by linarith [min_le_right η (1 / 2)]
  subst heq
  refine ⟨S1, fun x hx => ?_⟩
  have e : γ0 * G x - 1 = γ0 * (G x - γ0) := by rw [mul_sub, (h3 γ0 hγ0).2.1]
  rw [e]
  calc _ ≤ ‖γ0‖ * ‖G x - γ0‖ := norm_mul_le _ _
    _ ≤ 1 * min η (1 / 2) := mul_le_mul (h16 γ0 hγ0.1) (h1 x hx) (norm_nonneg _) zero_le_one
    _ ≤ η := by rw [one_mul]; exact min_le_left _ _
end
end GaugeEquivalentConfigurations
end MonopoleEquations
