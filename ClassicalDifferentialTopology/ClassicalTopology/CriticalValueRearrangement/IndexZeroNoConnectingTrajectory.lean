import ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement.ConnectingTrajectoryLevelCrossing
import ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement.IndexOrderedCriticalValues

open scoped Manifold Topology ContDiff
open Set Function Filter

noncomputable section

namespace ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement

open ClassicalDifferentialTopology.ClassicalTopology.CriticalPointTheory ClassicalDifferentialTopology.ClassicalTopology.VectorFieldFlow

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] in
lemma normalFormQuadratic_nonneg_of_eq_zero {d lam : ℕ} (hlam : lam = 0) (y : Fin d → ℝ) : 0 ≤ normalFormQuadratic lam y := by
  subst hlam
  unfold normalFormQuadratic
  exact Finset.sum_nonneg fun i _ => by simp [normalFormSign, sq_nonneg]

omit [FiniteDimensional ℝ E] in
theorem IsGradientAdaptedField.noConnectingTrajectory_of_negativeIndex_eq_zero {F : M → ℝ} {ξ : (x : M) → TangentSpace I x}
    (hF : ContMDiff I 𝓘(ℝ, ℝ) ∞ F) (hξ : ContMDiff I I.tangent 1 (fun x => (⟨x, ξ x⟩ : TangentBundle I M)))
    (hgl : IsGradientAdaptedField I F ξ) {x c : M} (hc : IsCriticalPoint I F c) (h0 : negativeIndex (secondDeriv I F c) = 0)
    (hxc : x ≠ c) : NoConnectingTrajectory ξ x c := by
  rintro ⟨γ, hγ, hx, hcv⟩
  have hderiv : ∀ s, HasDerivAt (F ∘ γ) (tangentDeriv I F (γ s) (ξ (γ s))) s := fun s =>
    hγ.hasDerivAt_comp s (hF.mdifferentiableAt (by simp))
  have hmono : Monotone (F ∘ γ) :=
    monotone_of_deriv_nonneg (fun s => (hderiv s).differentiableAt) fun s => by
      rw [(hderiv s).deriv]; exact hgl.directionalDeriv_nonneg _
  have hle : ∀ s, F (γ s) ≤ F c := fun s => hmono.ge_of_tendsto ((hF.continuous.tendsto c).comp hcv) s
  obtain ⟨Ψ, -⟩ := hgl.exists_normalFormChart c hc
  obtain ⟨t₀, ht₀⟩ := (hcv.eventually (Ψ.chart.open_source.mem_nhds Ψ.mem_source)).exists_forall_of_atTop
  have hge : ∀ s, t₀ ≤ s → F c ≤ F (γ s) := fun s hs => by
    rw [Ψ.eq_add_normalFormQuadratic _ (ht₀ s hs)]
    linarith [normalFormQuadratic_nonneg_of_eq_zero h0 (Ψ.chart (γ s))]
  set s₀ := t₀ + 1 with hs₀
  have hconst : (F ∘ γ) =ᶠ[𝓝 s₀] fun _ => F c :=
    eventuallyEq_of_mem (Ioi_mem_nhds (show t₀ < s₀ by rw [hs₀]; linarith)) fun r hr =>
      le_antisymm (hle r) (hge r (le_of_lt hr))
  have hD : tangentDeriv I F (γ s₀) (ξ (γ s₀)) = 0 := (hderiv s₀).unique (hconst.hasDerivAt_iff.2 (hasDerivAt_const s₀ _))
  have hcrit : IsCriticalPoint I F (γ s₀) := (hgl.directionalDeriv_eq_zero_iff _).1 hD
  have hcurve : IsMIntegralCurve (fun _ : ℝ => γ s₀) ξ := by
    intro s
    have h := hasMFDerivAt_const (I := 𝓘(ℝ, ℝ)) (I' := I) (γ s₀) s
    rwa [hgl.eq_zero_of_isCriticalPoint hcrit, ContinuousLinearMap.smulRight_zero]
  have hγeq : γ = fun _ => γ s₀ := isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless (t₀ := s₀) hξ hγ hcurve rfl
  rw [hγeq] at hx hcv
  exact hxc ((tendsto_nhds_unique tendsto_const_nhds hx).symm.trans (tendsto_nhds_unique tendsto_const_nhds hcv))

end

end ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement
