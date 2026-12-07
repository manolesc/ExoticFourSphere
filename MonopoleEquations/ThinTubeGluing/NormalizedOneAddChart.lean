import MonopoleEquations.ThinTubeGluing.ModelSolutionData
import MonopoleEquations.GaugeRepresentations.UnitaryChart
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations DeckPeriodicTubeSolutions
namespace NormalizedOneAddChart

theorem normalizedOneAdd_eq_unitaryChart (ξ : GaugeAlgebra) : normalizedOneAdd ξ = InfinitesimalGaugeAlgebra.unitaryChart ξ := rfl

theorem sum_mul_self_inl_le_norm_sq (ξ : GaugeAlgebra) (a : Fin 2) :
    ∑ k : Fin 3, ξ (.inl (a, k)) * ξ (.inl (a, k)) ≤ ‖ξ‖ ^ 2 := by
  have h := GaugeAlgebraBracketFormulas.inner_def ξ ξ
  rw [real_inner_self_eq_norm_sq] at h
  rw [h]
  have h1 : ∑ k : Fin 3, ξ (.inl (a, k)) * ξ (.inl (a, k)) ≤
      ∑ a : Fin 2, ∑ k : Fin 3, ξ (.inl (a, k)) * ξ (.inl (a, k)) :=
    Finset.single_le_sum (f := fun a : Fin 2 => ∑ k : Fin 3, ξ (.inl (a, k)) * ξ (.inl (a, k)))
      (fun i _ => Finset.sum_nonneg fun k _ => mul_self_nonneg _) (Finset.mem_univ a)
  have h2 : 0 ≤ ∑ b : Fin 2, ξ (.inr b) * ξ (.inr b) :=
    Finset.sum_nonneg fun k _ => mul_self_nonneg _
  linarith

theorem mul_self_inr_le_norm_sq (ξ : GaugeAlgebra) (b : Fin 2) : ξ (.inr b) * ξ (.inr b) ≤ ‖ξ‖ ^ 2 := by
  have h := GaugeAlgebraBracketFormulas.inner_def ξ ξ
  rw [real_inner_self_eq_norm_sq] at h
  rw [h]
  have h1 : ξ (.inr b) * ξ (.inr b) ≤ ∑ b : Fin 2, ξ (.inr b) * ξ (.inr b) :=
    Finset.single_le_sum (f := fun b : Fin 2 => ξ (.inr b) * ξ (.inr b))
      (fun i _ => mul_self_nonneg _) (Finset.mem_univ b)
  have h2 : 0 ≤ ∑ a : Fin 2, ∑ k : Fin 3, ξ (.inl (a, k)) * ξ (.inl (a, k)) :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ => mul_self_nonneg _
  linarith

theorem norm_toGaugeAlgebra_fst_le (ξ : GaugeAlgebra) (a : Fin 2) : ‖(InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ).1 a‖ ≤ ‖ξ‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  have h := sum_mul_self_inl_le_norm_sq ξ a
  rw [Fin.sum_univ_three] at h
  rw [quaternion_norm_sq_eq_coords]
  simp only [InfinitesimalGaugeAlgebra.toGaugeAlgebra_fst, imaginaryQuaternion, quaternionMk_re, quaternionMk_imI, quaternionMk_imJ, quaternionMk_imK]
  nlinarith

theorem norm_toGaugeAlgebra_snd_le (ξ : GaugeAlgebra) (b : Fin 2) : ‖(InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ).2 b‖ ≤ ‖ξ‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  have h := mul_self_inr_le_norm_sq ξ b
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [InfinitesimalGaugeAlgebra.toGaugeAlgebra_snd]
  nlinarith

theorem norm_inv_norm_smul_add_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (u y : E) (hu : ‖u‖ = 1)
    (hne : u + y ≠ 0) : ‖‖u + y‖⁻¹ • (u + y) - u‖ ≤ 2 * ‖y‖ := by
  have hn : 0 < ‖u + y‖ := norm_pos_iff.2 hne
  have e : ‖u + y‖⁻¹ • (u + y) - u = (‖u + y‖⁻¹ - 1) • (u + y) + y := by
    rw [sub_smul, one_smul]; abel
  have h1 : ‖(‖u + y‖⁻¹ - 1) • (u + y)‖ = |1 - ‖u + y‖| := by
    rw [norm_smul, Real.norm_eq_abs, ← abs_of_pos hn, ← abs_mul, abs_of_pos hn, sub_mul,
      inv_mul_cancel₀ hn.ne', one_mul]
  have h2 : |1 - ‖u + y‖| ≤ ‖y‖ := by
    have := abs_norm_sub_norm_le u (u + y)
    rw [hu] at this
    simpa [norm_neg] using this
  rw [e]
  calc _ ≤ ‖(‖u + y‖⁻¹ - 1) • (u + y)‖ + ‖y‖ := norm_add_le _ _
    _ ≤ 2 * ‖y‖ := by rw [h1]; linarith

theorem inv_norm_smul_one_add_conj_eq {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] (h h' y : A) (hh : h * h' = 1)
    (hn : ‖h * (1 + y) * h'‖ = ‖1 + y‖) :
    ‖1 + h * y * h'‖⁻¹ • (1 + h * y * h') = h * (‖1 + y‖⁻¹ • (1 + y)) * h' := by
  have e : 1 + h * y * h' = h * (1 + y) * h' := by
    rw [mul_add, add_mul, mul_one, hh]
  rw [e, hn, mul_smul_comm, smul_mul_assoc]

theorem norm_normalizedOneAdd_sub_one_le (ξ : GaugeAlgebra) : ‖normalizedOneAdd ξ - 1‖ ≤ 2 * ‖ξ‖ := by
  have h0 : 0 ≤ 2 * ‖ξ‖ := by positivity
  refine norm_prod_le_iff.2 ⟨?_, ?_⟩
  · refine (pi_norm_le_iff_of_nonneg h0).2 fun a => ?_
    have := norm_inv_norm_smul_add_sub_le (1 : ℍ) ((InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ).1 a) norm_one (UnitaryChart.fst_one_add_toGaugeAlgebra_ne_zero ξ a)
    exact this.trans (by linarith [norm_toGaugeAlgebra_fst_le ξ a])
  · refine (pi_norm_le_iff_of_nonneg h0).2 fun b => ?_
    have := norm_inv_norm_smul_add_sub_le (1 : ℂ) ((InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ).2 b) norm_one (UnitaryChart.snd_one_add_toGaugeAlgebra_ne_zero ξ b)
    exact this.trans (by linarith [norm_toGaugeAlgebra_snd_le ξ b])

theorem normalizedOneAdd_adjointAction {h : GaugeAmbientAlgebra 2 2} (hh : h ∈ unitary (GaugeAmbientAlgebra 2 2)) (ξ : GaugeAlgebra) :
    normalizedOneAdd (InfinitesimalGaugeAlgebra.adjointAction h ξ) = h * normalizedOneAdd ξ * star h := by
  obtain ⟨h1, h2⟩ := (mem_unitary_iff h).1 hh
  have hm := Unitary.mul_star_self_of_mem hh
  have t := InfinitesimalGaugeAlgebra.toGaugeAlgebra_adjointAction h ξ
  unfold normalizedOneAdd
  rw [t]
  refine Prod.ext (funext fun a => ?_) (funext fun b => ?_)
  · have hm' : h.1 a * star (h.1 a) = 1 := congrFun (congrArg Prod.fst hm) a
    exact inv_norm_smul_one_add_conj_eq (h.1 a) (star (h.1 a)) ((InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ).1 a) hm'
      (by rw [norm_mul, norm_mul, Quaternion.norm_star, h1 a, one_mul, mul_one])
  · have hm' : h.2 b * star (h.2 b) = 1 := congrFun (congrArg Prod.snd hm) b
    exact inv_norm_smul_one_add_conj_eq (h.2 b) (star (h.2 b)) ((InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ).2 b) hm'
      (by rw [norm_mul, norm_mul, norm_star, h2 b, one_mul, mul_one])

end NormalizedOneAddChart

open NormalizedOneAddChart in
theorem normalizedOneAdd_isGaugeChart : NormalizedOneAddIsGaugeChart :=
  ⟨UnitaryChart.contDiff_unitaryChart, UnitaryChart.unitaryChart_zero, UnitaryChart.hasFDerivAt_unitaryChart_zero,
    fun ξ => ⟨UnitaryChart.unitaryChart_mem_unitary ξ, norm_normalizedOneAdd_sub_one_le ξ⟩, fun _ hh ξ => normalizedOneAdd_adjointAction hh ξ⟩

instance instFactNormalizedOneAddIsGaugeChart : Fact NormalizedOneAddIsGaugeChart := ⟨normalizedOneAdd_isGaugeChart⟩
end MonopoleEquations
