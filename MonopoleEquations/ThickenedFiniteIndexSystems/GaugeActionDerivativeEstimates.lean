import MonopoleEquations.ThickenedFiniteIndexSystems.FiniteIndexKernelCompactness
open scoped Topology ContDiff
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace GaugeSliceExistence

variable {X Y L L' G : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  [NormedAddCommGroup L] [NormedSpace ℝ L] [CompleteSpace L]
  [NormedAddCommGroup L'] [NormedSpace ℝ L'] [CompleteSpace L'] [Group G]

theorem norm_inv_le_two_of_norm_sub_one_le_half (A : Y ≃L[ℝ] Y) (hA : ‖(A : Y →L[ℝ] Y) - 1‖ ≤ 1 / 2) :
    ‖((A⁻¹ : Y ≃L[ℝ] Y) : Y →L[ℝ] Y)‖ ≤ 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun y => ?_
  set u := ((A⁻¹ : Y ≃L[ℝ] Y) : Y →L[ℝ] Y) y
  have hu : A u = y := A.apply_symm_apply y
  have h1 : ‖((A : Y →L[ℝ] Y) - 1) u‖ ≤ 1 / 2 * ‖u‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans (by gcongr)
  have h2 : ((A : Y →L[ℝ] Y) - 1) u = y - u := by
    rw [ContinuousLinearMap.sub_apply, ContinuousLinearEquiv.coe_coe, hu]; rfl
  rw [h2] at h1
  have h3 : ‖u‖ - ‖y‖ ≤ ‖y - u‖ := by rw [norm_sub_rev]; exact norm_sub_norm_le u y
  linarith

theorem fderiv_action_expMap_eq (𝒢 : ParametrizedGaugeSystem X Y L L' G) (hW : 𝒢.IsWeaklyAdmissible) (t₀ : ℝ) (x₀ : X) (ξ : L) (s : ℝ) (k : X) :
    fderiv ℝ (fun z : L × ℝ × X => 𝒢.action z.2.1 (𝒢.expMap z.1) z.2.2) (0, t₀, x₀) (ξ, s, k) =
      𝒢.infinitesimalAction t₀ x₀ ξ + k := by
  set Φ := (fun z : L × ℝ × X => 𝒢.action z.2.1 (𝒢.expMap z.1) z.2.2) with hΦ
  have hd : DifferentiableAt ℝ Φ (0, t₀, x₀) :=
    (hW.contDiff_action_expMap.differentiable (by simp)).differentiableAt
  set D := fderiv ℝ Φ (0, t₀, x₀) with hD_def
  have hD : HasFDerivAt Φ D (0, t₀, x₀) := hd.hasFDerivAt
  have ha : D (ξ, 0, 0) = 𝒢.infinitesimalAction t₀ x₀ ξ := by
    have hg : HasFDerivAt (fun ξ : L => ((ξ, t₀, x₀) : L × ℝ × X))
        ((ContinuousLinearMap.id ℝ L).prod 0) 0 :=
      (hasFDerivAt_id (0 : L)).prodMk (hasFDerivAt_const _ _)
    have hc := hD.comp (0 : L) hg
    have : 𝒢.infinitesimalAction t₀ x₀ = D.comp ((ContinuousLinearMap.id ℝ L).prod 0) := hc.fderiv
    rw [this]; simp; rfl
  have hb : D (0, s, 0) = 0 := by
    have hg : HasFDerivAt (fun s : ℝ => ((0, s, x₀) : L × ℝ × X))
        ((0 : ℝ →L[ℝ] L).prod ((ContinuousLinearMap.id ℝ ℝ).prod 0)) t₀ :=
      (hasFDerivAt_const _ _).prodMk ((hasFDerivAt_id t₀).prodMk (hasFDerivAt_const _ _))
    have hc := hD.comp t₀ hg
    have hconst : (Φ ∘ fun s : ℝ => ((0, s, x₀) : L × ℝ × X)) = fun _ => x₀ := by
      funext s; simp [hΦ, hW.expMap_zero, hW.action_one]
    rw [hconst] at hc
    have := hc.unique (hasFDerivAt_const x₀ t₀)
    have := congrArg (fun A : ℝ →L[ℝ] X => A s) this
    simpa using this
  have hc3 : D (0, 0, k) = k := by
    have hg : HasFDerivAt (fun k : X => ((0, t₀, k) : L × ℝ × X))
        ((0 : X →L[ℝ] L).prod ((0 : X →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ X))) x₀ :=
      (hasFDerivAt_const _ _).prodMk ((hasFDerivAt_const _ _).prodMk (hasFDerivAt_id x₀))
    have hc := hD.comp x₀ hg
    have hid : (Φ ∘ fun k : X => ((0, t₀, k) : L × ℝ × X)) = id := by
      funext k; simp [hΦ, hW.expMap_zero, hW.action_one]
    rw [hid] at hc
    have := hc.unique (hasFDerivAt_id x₀)
    have := congrArg (fun A : X →L[ℝ] X => A k) this
    simpa using this
  have hsplit : ((ξ, s, k) : L × ℝ × X) = (ξ, 0, 0) + (0, s, 0) + (0, 0, k) := by simp
  rw [hsplit, map_add, map_add, ha, hb, hc3, add_zero]

end GaugeSliceExistence
end MonopoleEquations
