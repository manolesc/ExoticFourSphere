import MonopoleEquations.RoundFourSphere.LevelSetParametrization
open scoped Topology NNReal ContDiff
open Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace LocalSlice

variable {X Y L L' G : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  [NormedAddCommGroup L] [NormedSpace ℝ L] [CompleteSpace L]
  [NormedAddCommGroup L'] [NormedSpace ℝ L'] [CompleteSpace L'] [Group G]

theorem contDiff_fieldEquation (𝒢 : ParametrizedGaugeSystem X Y L L' G) (hP : 𝒢.SatisfiesGlobalAxioms) (t : ℝ) : ContDiff ℝ ∞ (𝒢.fieldEquation t) :=
  hP.contDiff_fieldEquation.comp (contDiff_const.prodMk contDiff_id)

theorem contDiff_action_expMap (𝒢 : ParametrizedGaugeSystem X Y L L' G) (hP : 𝒢.SatisfiesGlobalAxioms) (t : ℝ) :
    ContDiff ℝ ∞ (fun z : L × X => 𝒢.action t (𝒢.expMap z.1) z.2) :=
  hP.contDiff_action_expMap.comp (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd))

theorem action_expMap_zero (𝒢 : ParametrizedGaugeSystem X Y L L' G) (hP : 𝒢.SatisfiesGlobalAxioms) (t : ℝ) (x : X) : 𝒢.action t (𝒢.expMap 0) x = x := by
  rw [hP.expMap_zero, hP.action_one]

theorem hasFDerivAt_orbit (𝒢 : ParametrizedGaugeSystem X Y L L' G) (hP : 𝒢.SatisfiesGlobalAxioms) (t : ℝ) (x₀ : X) :
    HasFDerivAt (fun ξ => 𝒢.action t (𝒢.expMap ξ) x₀) (𝒢.infinitesimalAction t x₀) 0 := by
  have : ContDiff ℝ ∞ (fun ξ : L => 𝒢.action t (𝒢.expMap ξ) x₀) :=
    (contDiff_action_expMap 𝒢 hP t).comp (contDiff_id.prodMk contDiff_const)
  exact (this.differentiable (by simp) 0).hasFDerivAt

theorem linearizedEquation_infinitesimalAction_eq_zero (𝒢 : ParametrizedGaugeSystem X Y L L' G) (hP : 𝒢.SatisfiesGlobalAxioms) (t : ℝ) (x₀ : X) (hF0 : 𝒢.fieldEquation t x₀ = 0) (ξ : L) :
    𝒢.linearizedEquation t x₀ (𝒢.infinitesimalAction t x₀ ξ) = 0 := by
  have hF : HasFDerivAt (𝒢.fieldEquation t) (𝒢.linearizedEquation t x₀) (𝒢.action t (𝒢.expMap 0) x₀) := by
    rw [action_expMap_zero 𝒢 hP]; exact ((contDiff_fieldEquation 𝒢 hP t).differentiable (by simp) x₀).hasFDerivAt
  have h1 := hF.comp (0 : L) (hasFDerivAt_orbit 𝒢 hP t x₀)
  have hc : (𝒢.fieldEquation t ∘ fun ξ => 𝒢.action t (𝒢.expMap ξ) x₀) = fun _ => 0 := by
    funext ξ; simp [Function.comp, hP.fieldEquation_action, hF0]
  rw [hc] at h1
  have := h1.unique (hasFDerivAt_const 0 0)
  simpa using congrArg (fun T => T ξ) this

theorem hasFDerivAt_action_expMap (𝒢 : ParametrizedGaugeSystem X Y L L' G) (hP : 𝒢.SatisfiesGlobalAxioms) (t : ℝ) (x₀ : X) :
    HasFDerivAt (fun z : L × X => 𝒢.action t (𝒢.expMap z.1) z.2)
      ((𝒢.infinitesimalAction t x₀).coprod (ContinuousLinearMap.id ℝ X)) (0, x₀) := by
  have hd := ((contDiff_action_expMap 𝒢 hP t).differentiable (by simp) (0, x₀)).hasFDerivAt
  set D := fderiv ℝ (fun z : L × X => 𝒢.action t (𝒢.expMap z.1) z.2) (0, x₀)
  have h1 : D ∘L ContinuousLinearMap.inl ℝ L X = 𝒢.infinitesimalAction t x₀ := by
    have := hd.comp (0 : L) (hasFDerivAt_prodMk_left (𝕜 := ℝ) (0 : L) x₀)
    exact this.unique (hasFDerivAt_orbit 𝒢 hP t x₀)
  have h2 : D ∘L ContinuousLinearMap.inr ℝ L X = ContinuousLinearMap.id ℝ X := by
    have := hd.comp x₀ (hasFDerivAt_prodMk_right (𝕜 := ℝ) (0 : L) x₀)
    have h3 : ((fun z : L × X => 𝒢.action t (𝒢.expMap z.1) z.2) ∘ fun x => ((0 : L), x)) = id := by
      funext x; simp [action_expMap_zero 𝒢 hP]
    rw [h3] at this
    exact this.unique (hasFDerivAt_id x₀)
  have hD : (𝒢.infinitesimalAction t x₀).coprod (ContinuousLinearMap.id ℝ X) = D := by
    rw [← h1, ← h2]
    refine ContinuousLinearMap.ext fun z => ?_
    simp only [ContinuousLinearMap.coprod_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply, ← map_add]
    simp
  rw [hD]; exact hd

theorem isFiniteIndex_ker_subtypeL {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (ev : L →L[ℝ] E) : IsFiniteIndex ev.ker.subtypeL := by
  have hr : (ev.ker.subtypeL.range : Submodule ℝ L) = ev.ker := by
    simp
  refine ⟨?_, ?_, ?_⟩
  · have : ev.ker.subtypeL.ker = ⊥ := by simp
    rw [this]; infer_instance
  · rw [hr]; exact ev.isClosed_ker
  · rw [hr]; exact (LinearMap.quotKerEquivRange ev.toLinearMap).symm.finiteDimensional

theorem finiteDimensional_ker_inf_comap (DF : X →L[ℝ] Y) (δ : X →L[ℝ] L') (W : Submodule ℝ L') [FiniteDimensional ℝ W]
    (hk : FiniteDimensional ℝ (DF.prod δ).ker) :
    FiniteDimensional ℝ ↥(DF.ker ⊓ W.comap (δ : X →ₗ[ℝ] L')) := by
  rw [← Submodule.fg_iff_finiteDimensional]
  refine Submodule.fg_of_fg_map_of_fg_inf_ker (DF.prod δ).toLinearMap ?_ ?_
  · have hle : Submodule.map (DF.prod δ).toLinearMap (DF.ker ⊓ W.comap (δ : X →ₗ[ℝ] L')) ≤
        Submodule.map (LinearMap.inr ℝ Y L') W := by
      rintro _ ⟨a, ⟨ha1, ha2⟩, rfl⟩
      refine ⟨δ a, ha2, ?_⟩
      have : DF a = 0 := ha1
      simp [this]
    exact (Submodule.fg_iff_finiteDimensional _).2 (Submodule.finiteDimensional_of_le hle)
  · exact (Submodule.fg_iff_finiteDimensional _).2 (Submodule.finiteDimensional_of_le inf_le_right)

theorem exists_finiteDimensional_isCompl_le_of_dense (R S : Submodule ℝ L') (hR : IsClosed (R : Set L'))
    [FiniteDimensional ℝ (L' ⧸ R)] (hS : Dense (S : Set L')) :
    ∃ W : Submodule ℝ L', W ≤ S ∧ FiniteDimensional ℝ W ∧ IsCompl R W := by
  obtain ⟨W₀, hW₀⟩ := R.exists_isCompl
  haveI : FiniteDimensional ℝ W₀ := (R.quotientEquivOfIsCompl W₀ hW₀).finiteDimensional
  have hTop : Submodule.IsTopCompl R W₀ :=
    Submodule.IsCompl.isTopCompl_of_isClosed_of_finiteDimensional hW₀ hR
  let q : L' →L[ℝ] W₀ := W₀.projectionOntoL R hTop.symm
  let qS : S →ₗ[ℝ] W₀ := (q : L' →ₗ[ℝ] W₀).comp S.subtype
  have hsurj : Function.Surjective qS := by
    have hd : DenseRange qS := by
      have h1 : DenseRange (q : L' → W₀) := (Submodule.projectionOntoL_surjective hTop.symm).denseRange
      exact h1.comp hS.denseRange_val q.continuous
    have hc : IsClosed (LinearMap.range qS : Set W₀) := Submodule.closed_of_finiteDimensional _
    intro w
    have : w ∈ closure (Set.range qS) := hd w
    rw [← LinearMap.coe_range, hc.closure_eq] at this
    exact this
  obtain ⟨g, hg⟩ := qS.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hsurj)
  have hqg : ∀ u, q (g u : L') = u := fun u => by
    simpa [qS] using LinearMap.congr_fun hg u
  have hq0 : ∀ x, q x = 0 ↔ x ∈ R := fun x => Submodule.projectionOntoL_apply_eq_zero_iff hTop.symm
  refine ⟨LinearMap.range (S.subtype.comp g), ?_, inferInstance, ?_⟩
  · rintro _ ⟨u, rfl⟩; exact (g u).2
  · constructor
    · rw [Submodule.disjoint_def]
      rintro x hxR ⟨u, rfl⟩
      have h1 : q (g u : L') = 0 := (hq0 _).2 hxR
      rw [hqg] at h1
      simp [h1]
    · refine codisjoint_iff.2 (eq_top_iff.2 fun x _ => ?_)
      have h1 : x - (g (q x) : L') ∈ R := by
        rw [← hq0, map_sub, hqg, sub_self]
      exact Submodule.mem_sup.2 ⟨_, h1, _, ⟨q x, rfl⟩, by simp⟩

end LocalSlice
end MonopoleEquations
