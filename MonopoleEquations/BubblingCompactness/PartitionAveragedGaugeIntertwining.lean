import MonopoleEquations.BubblingCompactness.PartitionAveragedGaugeBasic
open scoped ContDiff Topology
open Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace PartitionAveragedGauge

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {r s : ℕ} {V : Type}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}

def partitionAveragedGauge (χ : Fin 𝒜.numCharts → X → ℝ) (B' Bn : LiftedPrincipalBundle P 𝒜) (g : 𝒜.LocalFamily (GaugeAmbientAlgebra r s)) (a : Fin 𝒜.numCharts) (x : RealFourSpace) :
    GaugeAmbientAlgebra r s :=
  ∑ o, χ o ((𝒜.chart a).symm x) • (SpinGaugeMonoid.gaugePart (B'.liftedTransition a o) x * g o (𝒜.transition a o x) * star (SpinGaugeMonoid.gaugePart (Bn.liftedTransition a o) x))

def partitionAveragedAdjointGauge (χ : Fin 𝒜.numCharts → X → ℝ) (B' Bn : LiftedPrincipalBundle P 𝒜) (g : 𝒜.LocalFamily (GaugeAmbientAlgebra r s)) (a : Fin 𝒜.numCharts) (x : RealFourSpace) :
    GaugeAmbientAlgebra r s :=
  ∑ o, χ o ((𝒜.chart a).symm x) •
    (SpinGaugeMonoid.gaugePart (B'.liftedTransition a o) x * star (g a x * SpinGaugeMonoid.gaugePart (Bn.liftedTransition a o) x * star (g o (𝒜.transition a o x))))

theorem chart_symm_transition (𝒜 : FiniteAtlas X) {j m} {x : RealFourSpace} (hx : x ∈ 𝒜.overlap j m) :
    (𝒜.chart m).symm (𝒜.transition j m x) = (𝒜.chart j).symm x := (𝒜.chart m).left_inv hx.2

theorem exists_central_unitary_cocycle_defect {B B' Bn : LiftedPrincipalBundle P 𝒜} (hs : HasSameSpinAndCocycleDefect B Bn) (hs' : HasSameSpinAndCocycleDefect B B') {a b o : Fin 𝒜.numCharts} {x : RealFourSpace}
    (hb : x ∈ 𝒜.overlap a b) (ho : x ∈ 𝒜.overlap a o) : ∃ z : GaugeAmbientAlgebra r s, (∀ w, z * w = w * z) ∧
      z ∈ unitary (GaugeAmbientAlgebra r s) ∧
      SpinGaugeMonoid.gaugePart (Bn.liftedTransition a b) x * SpinGaugeMonoid.gaugePart (Bn.liftedTransition b o) (𝒜.transition a b x) = z * SpinGaugeMonoid.gaugePart (Bn.liftedTransition a o) x ∧
      SpinGaugeMonoid.gaugePart (B'.liftedTransition a b) x * SpinGaugeMonoid.gaugePart (B'.liftedTransition b o) (𝒜.transition a b x) = z * SpinGaugeMonoid.gaugePart (B'.liftedTransition a o) x := by
  obtain ⟨z, hzK, hev⟩ := Bn.exists_isIneffectiveCentral_mul_eq a b o x ⟨hb, ho⟩
  have h1 := hev.self_of_nhds
  have d1 := hs.cocycleDefect_eq a b o x ⟨hb, ho⟩
  have d2 := hs'.cocycleDefect_eq a b o x ⟨hb, ho⟩
  have hu := Bn.liftedTransition_mem_unitary a o x ho
  have hu' := B'.liftedTransition_mem_unitary a o x ho
  have e1 : Bn.liftedTransition a b x * Bn.liftedTransition b o (𝒜.transition a b x) * star (Bn.liftedTransition a o x) = z := by
    rw [h1, mul_assoc, Unitary.mul_star_self_of_mem hu, mul_one]
  have e3 : B'.liftedTransition a b x * B'.liftedTransition b o (𝒜.transition a b x) * star (B'.liftedTransition a o x) = z := by rw [d2, ← d1, e1]
  have e2 : B'.liftedTransition a b x * B'.liftedTransition b o (𝒜.transition a b x) = z * B'.liftedTransition a o x := by
    rw [← e3, mul_assoc _ (star _), Unitary.star_mul_self_of_mem hu', mul_one]
  exact ⟨z.2.2, gaugePart_mul_comm_of_central hzK.2.1, gaugePart_mem_unitary hzK.1, congrArg (fun t : SpinGaugeMonoid r s => t.2.2) h1,
    congrArg (fun t : SpinGaugeMonoid r s => t.2.2) e2⟩

variable {χ : Fin 𝒜.numCharts → X → ℝ} {B B' Bn : LiftedPrincipalBundle P 𝒜} {g : 𝒜.LocalFamily (GaugeAmbientAlgebra r s)}

theorem partitionAveragedGauge_intertwines (hA : 𝒜.IsAdmissible) (hχ : 𝒜.IsPartitionOfUnity χ) (hs : HasSameSpinAndCocycleDefect B Bn) (hs' : HasSameSpinAndCocycleDefect B B') {a b : Fin 𝒜.numCharts}
    {x : RealFourSpace} (hb : x ∈ 𝒜.overlap a b) :
    partitionAveragedGauge χ B' Bn g a x * SpinGaugeMonoid.gaugePart (Bn.liftedTransition a b) x = SpinGaugeMonoid.gaugePart (B'.liftedTransition a b) x * partitionAveragedGauge χ B' Bn g b (𝒜.transition a b x) := by
  simp only [partitionAveragedGauge, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun o _ => ?_
  rw [chart_symm_transition 𝒜 hb, smul_mul_assoc, mul_smul_comm]
  by_cases h0 : χ o ((𝒜.chart a).symm x) = 0
  · rw [h0, zero_smul, zero_smul]
  · have ho : x ∈ 𝒜.overlap a o := ⟨hb.1, hχ.tsupport_subset o (subset_tsupport _ h0)⟩
    obtain ⟨z, hc, -, h1, h2⟩ := exists_central_unitary_cocycle_defect hs hs' hb ho
    rw [hA.transition_transition a b o x hb]
    congr 1
    exact mul_star_intertwine_of_central_defect hc (gaugePart_mem_unitary (Bn.liftedTransition_mem_unitary b o _ (hA.transition_mem_overlap_of_mem_inter a b o x ⟨hb, ho⟩)))
      (gaugePart_mem_unitary (Bn.liftedTransition_mem_unitary a o x ho)) h1 h2

theorem factorwiseNormalize_partitionAveragedGauge_intertwines [Fact FactorwiseNormalizeIsSmoothRetraction] (hA : 𝒜.IsAdmissible) (hχ : 𝒜.IsPartitionOfUnity χ) (hs : HasSameSpinAndCocycleDefect B Bn) (hs' : HasSameSpinAndCocycleDefect B B')
    {a b : Fin 𝒜.numCharts} {x : RealFourSpace} (hb : x ∈ 𝒜.overlap a b) :
    GaugeAmbientAlgebra.factorwiseNormalize (partitionAveragedGauge χ B' Bn g a x) * SpinGaugeMonoid.gaugePart (Bn.liftedTransition a b) x =
      SpinGaugeMonoid.gaugePart (B'.liftedTransition a b) x * GaugeAmbientAlgebra.factorwiseNormalize (partitionAveragedGauge χ B' Bn g b (𝒜.transition a b x)) := by
  obtain ⟨-, -, -, -, -, hNmul, -⟩ := (Fact.out : FactorwiseNormalizeIsSmoothRetraction) r s
  have e := partitionAveragedGauge_intertwines (g := g) hA hχ hs hs' hb
  have a1 := hNmul 1 (one_mem _) _ (gaugePart_mem_unitary (Bn.liftedTransition_mem_unitary a b x hb)) (partitionAveragedGauge χ B' Bn g a x)
  have a2 := hNmul _ (gaugePart_mem_unitary (B'.liftedTransition_mem_unitary a b x hb)) 1 (one_mem _) (partitionAveragedGauge χ B' Bn g b (𝒜.transition a b x))
  rw [one_mul, one_mul] at a1
  rw [mul_one, mul_one] at a2
  exact a1.symm.trans (e ▸ a2)

theorem partitionAveragedGauge_eq_of_mem_overlap (hA : 𝒜.IsAdmissible) (hχ : 𝒜.IsPartitionOfUnity χ) (hs : HasSameSpinAndCocycleDefect B Bn) (hs' : HasSameSpinAndCocycleDefect B B') {a o₀ : Fin 𝒜.numCharts}
    {x : RealFourSpace} (h0 : x ∈ 𝒜.overlap a o₀) (hgu : g o₀ (𝒜.transition a o₀ x) ∈ unitary (GaugeAmbientAlgebra r s)) :
    partitionAveragedGauge χ B' Bn g a x = SpinGaugeMonoid.gaugePart (B'.liftedTransition a o₀) x * partitionAveragedAdjointGauge χ B' Bn g o₀ (𝒜.transition a o₀ x) *
      g o₀ (𝒜.transition a o₀ x) * star (SpinGaugeMonoid.gaugePart (Bn.liftedTransition a o₀) x) := by
  simp only [partitionAveragedGauge, partitionAveragedAdjointGauge, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun o _ => ?_
  rw [chart_symm_transition 𝒜 h0]
  simp only [mul_smul_comm, smul_mul_assoc]
  by_cases hc : χ o ((𝒜.chart a).symm x) = 0
  · rw [hc, zero_smul, zero_smul]
  · have ho : x ∈ 𝒜.overlap a o := ⟨h0.1, hχ.tsupport_subset o (subset_tsupport _ hc)⟩
    obtain ⟨z, hz, hzu, h1, h2⟩ := exists_central_unitary_cocycle_defect hs hs' h0 ho
    rw [hA.transition_transition a o₀ o x h0, mul_star_change_reference_of_central_defect hz hzu hgu h1 h2]

theorem partitionAveragedGauge_mul_star (a : Fin 𝒜.numCharts) (x : RealFourSpace) :
    partitionAveragedGauge χ B' Bn g a x * star (g a x) = partitionAveragedAdjointGauge χ B' Bn g a x := by
  simp only [partitionAveragedGauge, partitionAveragedAdjointGauge, Finset.sum_mul, smul_mul_assoc, star_mul, star_star, mul_assoc]

end

end PartitionAveragedGauge
end MonopoleEquations
