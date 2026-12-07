import MonopoleEquations.RoundFourSphere.ParallelTransportStatements
open scoped ContDiff Topology Quaternion
open Metric Set Filter
noncomputable section
namespace MonopoleEquations
namespace RayVelocityDifferenceBounds
variable {r s : ℕ}

theorem norm_one_le : ‖(1 : GaugeAmbientAlgebra r s)‖ ≤ 1 := by
  have h := CStarRing.norm_star_mul_self (x := (1 : GaugeAmbientAlgebra r s))
  rw [star_one, one_mul] at h
  nlinarith [norm_nonneg (1 : GaugeAmbientAlgebra r s), sq_nonneg (‖(1 : GaugeAmbientAlgebra r s)‖ - 1)]

theorem norm_le_one_of_mem_unitary {u : GaugeAmbientAlgebra r s} (hu : u ∈ unitary (GaugeAmbientAlgebra r s)) : ‖u‖ ≤ 1 := by
  have h := CStarRing.norm_coe_unitary_mul ⟨u, hu⟩ (1 : GaugeAmbientAlgebra r s)
  simp only [mul_one] at h
  rw [h]; exact norm_one_le

theorem norm_mul_mul_le (a b c : GaugeAmbientAlgebra r s) : ‖a * b * c‖ ≤ ‖a‖ * ‖b‖ * ‖c‖ :=
  (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))

theorem norm_mul_mul_sub_mul_mul_le {a b c a' b' c' : GaugeAmbientAlgebra r s} (hb : ‖b‖ ≤ 1) (hc : ‖c‖ ≤ 1) (ha' : ‖a'‖ ≤ 1)
    (hb' : ‖b'‖ ≤ 1) : ‖a * b * c - a' * b' * c'‖ ≤ ‖a - a'‖ + ‖b - b'‖ + ‖c - c'‖ := by
  have e : a * b * c - a' * b' * c' = (a - a') * b * c + a' * (b - b') * c + a' * b' * (c - c') := by
    noncomm_ring
  rw [e]
  have h1 : ‖(a - a') * b * c‖ ≤ ‖a - a'‖ := (norm_mul_mul_le _ _ _).trans (by
    calc ‖a - a'‖ * ‖b‖ * ‖c‖ ≤ ‖a - a'‖ * 1 * 1 := by gcongr
      _ = _ := by ring)
  have h2 : ‖a' * (b - b') * c‖ ≤ ‖b - b'‖ := (norm_mul_mul_le _ _ _).trans (by
    calc ‖a'‖ * ‖b - b'‖ * ‖c‖ ≤ 1 * ‖b - b'‖ * 1 := by gcongr
      _ = _ := by ring)
  have h3 : ‖a' * b' * (c - c')‖ ≤ ‖c - c'‖ := (norm_mul_mul_le _ _ _).trans (by
    calc ‖a'‖ * ‖b'‖ * ‖c - c'‖ ≤ 1 * 1 * ‖c - c'‖ := by gcongr
      _ = _ := by ring)
  exact (norm_add₃_le).trans (by linarith)

theorem norm_parallelTransport_le_one [Fact OrderedExponentialProperties] (b : ℝ → InfinitesimalGaugeAlgebra r s) (hb : ContinuousOn b (Icc 0 1)) : ‖parallelTransport b‖ ≤ 1 := by
  obtain ⟨⟨T, hT⟩, h2, -⟩ := (Fact.out : OrderedExponentialProperties) r s b hb
  obtain ⟨h1, hu, -⟩ := h2 T hT
  rw [h1]; exact norm_le_one_of_mem_unitary (hu 1 ⟨zero_le_one, le_rfl⟩)

theorem norm_parallelTransport_sub_le [Fact OrderedExponentialProperties] (b b' : ℝ → InfinitesimalGaugeAlgebra r s) (hb : ContinuousOn b (Icc 0 1))
    (hb' : ContinuousOn b' (Icc 0 1)) {K : ℝ} (hK : ∀ σ ∈ Icc (0 : ℝ) 1, ‖b σ - b' σ‖ ≤ K) :
    ‖parallelTransport b - parallelTransport b'‖ ≤ K := by
  obtain ⟨-, -, -, h4, -⟩ := (Fact.out : OrderedExponentialProperties) r s b hb
  refine (h4 b' hb').trans ?_
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1) (C := K)
    (f := fun σ => ‖b σ - b' σ‖) (fun σ hσ => by
      rw [Set.uIoc_of_le zero_le_one] at hσ
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
      exact hK σ ⟨hσ.1.le, hσ.2⟩)
  rw [sub_zero, abs_one, mul_one] at h
  exact (le_abs_self _).trans (by rwa [Real.norm_eq_abs] at h)

section
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
theorem contract_sub_right (u : RealFourSpace) (a a' : CotangentTensor W) : contract u (a - a') = contract u a - contract u a' := by
  simp [contract, smul_sub, Finset.sum_sub_distrib]
theorem contract_sub_left (u u' : RealFourSpace) (a : CotangentTensor W) : contract (u - u') a = contract u a - contract u' a := by
  simp [contract, sub_smul, Finset.sum_sub_distrib]
theorem norm_contract_le (u : RealFourSpace) (a : CotangentTensor W) : ‖contract u a‖ ≤ ‖u‖ * ‖a‖ := by
  calc ‖contract u a‖ ≤ ∑ m, ‖u m‖ * ‖a m‖ := by
        unfold contract
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
        rw [norm_smul]
    _ ≤ √(∑ m, ‖u m‖ ^ 2) * √(∑ m, ‖a m‖ ^ 2) := Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ = ‖u‖ * ‖a‖ := by rw [EuclideanSpace.norm_eq, PiLp.norm_eq_of_L2]
theorem norm_contract_sub_contract_le (u u' : RealFourSpace) (a a' : CotangentTensor W) :
    ‖contract u a - contract u' a'‖ ≤ ‖u - u'‖ * ‖a‖ + ‖u'‖ * ‖a - a'‖ := by
  have e : contract u a - contract u' a' = contract (u - u') a + contract u' (a - a') := by
    rw [contract_sub_left, contract_sub_right]; abel
  rw [e]
  exact (norm_add_le _ _).trans (add_le_add (norm_contract_le _ _) (norm_contract_le _ _))
theorem continuousOn_contract {X : Type} [TopologicalSpace X] {S : Set X} {u : X → RealFourSpace} {a : X → CotangentTensor W}
    (hu : ContinuousOn u S) (ha : ContinuousOn a S) : ContinuousOn (fun x => contract (u x) (a x)) S := by
  unfold contract
  refine continuousOn_finsetSum _ fun m _ => ?_
  exact ContinuousOn.smul ((PiLp.continuous_apply 2 _ m).comp_continuousOn hu)
    ((PiLp.continuous_apply 2 _ m).comp_continuousOn ha)
end

end RayVelocityDifferenceBounds
end MonopoleEquations
