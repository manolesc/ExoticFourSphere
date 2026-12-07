import MonopoleEquations.BubbleTreeModels.BubbleTreeIsomorphism
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
noncomputable section
namespace MonopoleEquations

namespace ChartChangeConditions
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}

lemma norm_eq_one_of_mem_unitary {q : ℍ} (h : q ∈ unitary ℍ) : ‖q‖ = 1 := by
  have h1 : star q * q = 1 := Unitary.star_mul_self_of_mem h
  have h2 : ‖star q * q‖ = 1 := by rw [h1, norm_one]
  rw [norm_mul, Quaternion.norm_star] at h2
  have h0 : 0 ≤ ‖q‖ := norm_nonneg q
  nlinarith [sq_nonneg (‖q‖ - 1)]

lemma mem_unitary_components_of_mem_unitary {x : SpinGaugeMonoid r s} (h : x ∈ unitary (SpinGaugeMonoid r s)) :
    x.1 ∈ unitary ℍ ∧ x.2.1 ∈ unitary ℍ ∧ x.2.2 ∈ unitary (GaugeAmbientAlgebra r s) := by
  have h1 : star x * x = 1 := Unitary.star_mul_self_of_mem h
  have h2 : x * star x = 1 := Unitary.mul_star_self_of_mem h
  refine ⟨Unitary.mem_iff.mpr ⟨?_, ?_⟩, Unitary.mem_iff.mpr ⟨?_, ?_⟩, Unitary.mem_iff.mpr ⟨?_, ?_⟩⟩
  · exact congrArg Prod.fst h1
  · exact congrArg Prod.fst h2
  · exact congrArg (fun y : SpinGaugeMonoid r s => y.2.1) h1
  · exact congrArg (fun y : SpinGaugeMonoid r s => y.2.1) h2
  · exact congrArg (fun y : SpinGaugeMonoid r s => y.2.2) h1
  · exact congrArg (fun y : SpinGaugeMonoid r s => y.2.2) h2

lemma chart_mem_overlap {a b : Fin 𝒜.numCharts} {x : X} (ha : x ∈ (𝒜.chart a).source) (hb : x ∈ (𝒜.chart b).source) :
    𝒜.chart a x ∈ 𝒜.overlap a b := by
  refine ⟨(𝒜.chart a).map_source ha, ?_⟩
  show (𝒜.chart a).symm (𝒜.chart a x) ∈ (𝒜.chart b).source
  rw [(𝒜.chart a).left_inv ha]; exact hb

theorem changeCharts_conditions [MeasurableSpace X] {B : LiftedPrincipalBundle P 𝒜} {p : ThickeningChoice 𝒜 r s V} {k : ℕ}
    (T : BubbleTree B p.numWords k) (𝒟 : DeformationPath B) (ε₀ : ℝ) (hT : T.IsAdmissible 𝒟 ε₀) (ch : Fin T.numVertices → Fin 𝒜.numCharts)
    (hc : T.IsChartAssignment ch) : (T.changeCharts ch).IsAdmissible 𝒟 ε₀ := by
  have hκ : ∀ v, T.bundle.1.liftedTransition (T.chartIndex v) (ch v) (𝒜.chart (T.chartIndex v) (T.basePoint v)) ∈ unitary (SpinGaugeMonoid r s) :=
    fun v => T.bundle.1.liftedTransition_mem_unitary _ _ _ (chart_mem_overlap (hT.basePoint_mem_chart_source v).1 (hc v).1)
  refine ⟨hT.isSolution, ?_, ?_, ?_, ?_, hT.bubble_isInstanton, hT.le_energy_or_flat_with_two_children, hT.component_mem, hT.componentInner_eq_ite, hT.exists_eq_sum_components⟩
  · intro v u h
    obtain ⟨h1, h2, h3, h4⟩ := hT.parent_lt_and_basePoint_eq v u h
    refine ⟨h1, h2, (hc v).2 u h, ?_⟩
    show (T.spinFrame v).2 * (T.bundle.1.liftedTransition (T.chartIndex v) (ch v) (𝒜.chart (T.chartIndex v) (T.basePoint v))).2.1 =
      (T.spinFrame u).2 * (T.bundle.1.liftedTransition (T.chartIndex u) (ch u) (𝒜.chart (T.chartIndex u) (T.basePoint u))).2.1
    rw [h2, h3, h4, (hc v).2 u h]
  · intro v
    refine ⟨(hc v).1, fun hn => ?_⟩
    show (if T.parent v = none then 𝒜.chart (ch v) (T.basePoint v) else T.attachingPoint v) = 𝒜.chart (ch v) (T.basePoint v)
    exact if_pos (show T.parent v = none from hn)
  · intro v
    obtain ⟨u1, u2, u3⟩ := hT.norm_spinFrame_eq_one_and_unitary v
    obtain ⟨k1, k2, k3⟩ := mem_unitary_components_of_mem_unitary (hκ v)
    refine ⟨?_, ?_, ?_⟩
    · show ‖(T.spinFrame v).1 * (T.bundle.1.liftedTransition (T.chartIndex v) (ch v) (𝒜.chart (T.chartIndex v) (T.basePoint v))).1‖ = 1
      rw [norm_mul, u1, norm_eq_one_of_mem_unitary k1, one_mul]
    · show ‖(T.spinFrame v).2 * (T.bundle.1.liftedTransition (T.chartIndex v) (ch v) (𝒜.chart (T.chartIndex v) (T.basePoint v))).2.1‖ = 1
      rw [norm_mul, u2, norm_eq_one_of_mem_unitary k2, one_mul]
    · show (if T.parent v = none then star (T.bundle.1.liftedTransition (T.chartIndex v) (ch v) (𝒜.chart (T.chartIndex v) (T.basePoint v))).2.2 * T.gaugeIdentification v
        else T.gaugeIdentification v) ∈ unitary (GaugeAmbientAlgebra r s)
      split_ifs
      · exact Submonoid.mul_mem _ (Unitary.star_mem k3) u3
      · exact u3
  · intro v w hvw hp
    obtain ⟨d1, d2⟩ := hT.siblings_separated v w hvw hp
    refine ⟨d1, fun hn => ?_⟩
    have hn0 : T.parent v ≠ none := hn
    have hn' : T.parent w ≠ none := fun h => hn0 ((show T.parent v = T.parent w from hp).trans h)
    show (if T.parent v = none then 𝒜.chart (ch v) (T.basePoint v) else T.attachingPoint v) ≠
      (if T.parent w = none then 𝒜.chart (ch w) (T.basePoint w) else T.attachingPoint w)
    rw [if_neg hn0, if_neg hn']
    exact d2 hn

end ChartChangeConditions

theorem bubbleTree_changeCharts_conditions : ChangeChartsAdmissible := by
  intro r s V _ _ _ X _ _ _ _ _ _ _ _ P 𝒜 B hB 𝒟 _ p ε₀ k C H _ T hT ch hc
  exact ChartChangeConditions.changeCharts_conditions T 𝒟 ε₀ hT ch hc

instance instFactChangeChartsAdmissible : Fact ChangeChartsAdmissible := ⟨bubbleTree_changeCharts_conditions⟩

end MonopoleEquations
