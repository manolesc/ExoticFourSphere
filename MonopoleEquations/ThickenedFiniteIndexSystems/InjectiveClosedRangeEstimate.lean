import MonopoleEquations.ThickenedFiniteIndexSystems.ThickeningCompletionProperties
open scoped Topology ContDiff
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace LevelwiseConvergence
open InnerProductScale

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem exists_norm_le_mul_norm_of_injective_of_isClosed_range [CompleteSpace E] [CompleteSpace F] (T : E →L[ℝ] F) (hi : Function.Injective T)
    (hc : IsClosed (Set.range T)) : ∃ C, 0 ≤ C ∧ ∀ x, ‖x‖ ≤ C * ‖T x‖ := by
  have hc' : IsClosed ((LinearMap.range (T : E →ₗ[ℝ] F) : Submodule ℝ F) : Set F) := by
    convert hc using 1; ext y; simp
  have : CompleteSpace (LinearMap.range (T : E →ₗ[ℝ] F)) := hc'.completeSpace_coe
  let T' : E →L[ℝ] LinearMap.range (T : E →ₗ[ℝ] F) :=
    T.codRestrict (LinearMap.range (T : E →ₗ[ℝ] F)) (fun x => LinearMap.mem_range_self _ x)
  have hinj : LinearMap.ker (T' : E →ₗ[ℝ] LinearMap.range (T : E →ₗ[ℝ] F)) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro x hx
    apply hi
    have h0 : T' x = 0 := hx
    have := congrArg Subtype.val h0
    simpa [T'] using this
  have hsurj : LinearMap.range (T' : E →ₗ[ℝ] LinearMap.range (T : E →ₗ[ℝ] F)) = ⊤ := by
    rw [LinearMap.range_eq_top]
    rintro ⟨y, x, rfl⟩
    exact ⟨x, rfl⟩
  let e := ContinuousLinearEquiv.ofBijective T' hinj hsurj
  refine ⟨‖(e.symm : LinearMap.range (T : E →ₗ[ℝ] F) →L[ℝ] E)‖, norm_nonneg _, fun x => ?_⟩
  have h1 : x = (e.symm : LinearMap.range (T : E →ₗ[ℝ] F) →L[ℝ] E) (e x) := by simp
  have h2 : ‖e x‖ = ‖T x‖ := rfl
  calc ‖x‖ = ‖(e.symm : LinearMap.range (T : E →ₗ[ℝ] F) →L[ℝ] E) (e x)‖ := by rw [← h1]
    _ ≤ ‖(e.symm : LinearMap.range (T : E →ₗ[ℝ] F) →L[ℝ] E)‖ * ‖e x‖ := ContinuousLinearMap.le_opNorm _ _
    _ = _ := by rw [h2]

theorem tendsto_of_norm_le_mul_norm_of_tendsto_apply {ι : Type} {l : Filter ι} (T : E →L[ℝ] F) (Tn : ι → E →L[ℝ] F) (C : ℝ)
    (hC : 0 ≤ C) (hT : ∀ x, ‖x‖ ≤ C * ‖T x‖) (hTn : Tendsto Tn l (𝓝 T)) (x : ι → E) (x₁ : E)
    (hx : Tendsto (fun n => Tn n (x n)) l (𝓝 (T x₁))) : Tendsto x l (𝓝 x₁) := by
  have ha : Tendsto (fun n => ‖Tn n - T‖) l (𝓝 0) := tendsto_iff_norm_sub_tendsto_zero.1 hTn
  have hb : Tendsto (fun n => ‖Tn n (x n) - T x₁‖) l (𝓝 0) := tendsto_iff_norm_sub_tendsto_zero.1 hx
  have hca : Tendsto (fun n => C * ‖Tn n - T‖) l (𝓝 0) := by simpa using ha.const_mul C
  have hev : ∀ᶠ n in l, C * ‖Tn n - T‖ < 1 / 2 := hca.eventually (eventually_lt_nhds (by norm_num))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (g := fun n => 2 * C * (‖Tn n - T‖ * ‖x₁‖ + ‖Tn n (x n) - T x₁‖))
    (Eventually.of_forall fun n => norm_nonneg _) ?_ ?_
  · filter_upwards [hev] with n hn
    have hd : T (x n - x₁) = (T - Tn n) (x n) + (Tn n (x n) - T x₁) := by
      simp only [map_sub, sub_apply]; abel
    have h1 : ‖(T - Tn n) (x n)‖ ≤ ‖Tn n - T‖ * ‖x n‖ := by
      rw [norm_sub_rev (Tn n)]; exact ContinuousLinearMap.le_opNorm _ _
    have h2 : ‖x n‖ ≤ ‖x n - x₁‖ + ‖x₁‖ := by
      calc ‖x n‖ = ‖(x n - x₁) + x₁‖ := by rw [sub_add_cancel]
        _ ≤ _ := norm_add_le _ _
    have h3 : ‖x n - x₁‖ ≤ C * (‖Tn n - T‖ * ‖x n‖ + ‖Tn n (x n) - T x₁‖) := by
      calc ‖x n - x₁‖ ≤ C * ‖T (x n - x₁)‖ := hT _
        _ ≤ C * (‖(T - Tn n) (x n)‖ + ‖Tn n (x n) - T x₁‖) := by
          rw [hd]; exact mul_le_mul_of_nonneg_left (norm_add_le _ _) hC
        _ ≤ _ := by gcongr
    have ha0 : 0 ≤ ‖Tn n - T‖ := norm_nonneg _
    have hd0 : 0 ≤ ‖x n - x₁‖ := norm_nonneg _
    have h4 : C * ‖Tn n - T‖ * ‖x n - x₁‖ ≤ 1 / 2 * ‖x n - x₁‖ :=
      mul_le_mul_of_nonneg_right hn.le hd0
    have h5 : C * (‖Tn n - T‖ * ‖x n‖) ≤ C * (‖Tn n - T‖ * (‖x n - x₁‖ + ‖x₁‖)) := by gcongr
    nlinarith
  · have : Tendsto (fun n => 2 * C * (‖Tn n - T‖ * ‖x₁‖ + ‖Tn n (x n) - T x₁‖)) l
        (𝓝 (2 * C * (0 * ‖x₁‖ + 0))) := ((ha.mul_const _).add hb).const_mul _
    simpa using this

theorem tendsto_apply_apply {ι : Type} {l : Filter ι}
    {A : ι → E →L[ℝ] F} {A₁ : E →L[ℝ] F} {x : ι → E} {x₁ : E} (hA : Tendsto A l (𝓝 A₁))
    (hx : Tendsto x l (𝓝 x₁)) : Tendsto (fun n => A n (x n)) l (𝓝 (A₁ x₁)) :=
  ((isBoundedBilinearMap_apply (𝕜 := ℝ) (E := E) (F := F)).continuous.tendsto (A₁, x₁)).comp
    (hA.prodMk_nhds hx)
end
end LevelwiseConvergence
end MonopoleEquations
