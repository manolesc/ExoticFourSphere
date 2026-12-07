import MonopoleEquations.ThickenedFiniteIndexSystems.ChartTransitionLocalForm
open scoped Topology ContDiff
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace ChartTransitionSmoothness

theorem fibreFderiv_postcomp {r : ℕ} {Z W : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup W]
    [NormedSpace ℝ W] (K : ℝ → W → Z) (f : ℝ × RealCoordinateSpace r → W) (v : ℝ × RealCoordinateSpace r)
    (hK : DifferentiableAt ℝ (K v.1) (f v)) (hf : DifferentiableAt ℝ f v) :
    ParametrizedGaugeSystem.fibreFderiv (fun w => K w.1 (f w)) v = fderiv ℝ (K v.1) (f v) ∘L ParametrizedGaugeSystem.fibreFderiv f v := by
  unfold ParametrizedGaugeSystem.fibreFderiv
  exact fderiv_comp (g := K v.1) (f := fun u => f (v.1, u)) v.2 hK (differentiableAt_apply_prodMk_right hf)

variable {X Y L L' G : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [NormedAddCommGroup L]
  [NormedSpace ℝ L] [CompleteSpace L] [NormedAddCommGroup L'] [NormedSpace ℝ L'] [CompleteSpace L']
  [Group G] {𝒢 : ParametrizedGaugeSystem X Y L L' G}
variable {r : ℕ} {V V' : Set (ℝ × RealCoordinateSpace r)} {ψ ψ' : ℝ × RealCoordinateSpace r → X}

theorem contDiffAt_chartTransition_and_det_ne_zero (hQ : OrbitMapOpenSeparated) (hO : OrbitDirectionsEquivariant) (hS : HasLocalSlices) (hV : 𝒢.IsAdmissible)
    (hc : 𝒢.IsLiftedChart V ψ) (hc' : 𝒢.IsLiftedChart V' ψ') (τ : ℝ × RealCoordinateSpace r → ℝ × RealCoordinateSpace r)
    (hτ1 : ∀ w, (τ w).1 = w.1)
    (hτ : ∀ v ∈ V, (∃ v' ∈ V', 𝒢.toOrbitSpace (v'.1, ψ' v') = 𝒢.toOrbitSpace (v.1, ψ v)) →
      τ v ∈ V' ∧ 𝒢.toOrbitSpace ((τ v).1, ψ' (τ v)) = 𝒢.toOrbitSpace (v.1, ψ v))
    (v : ℝ × RealCoordinateSpace r) (hv : v ∈ V) (hW : ∃ v' ∈ V', 𝒢.toOrbitSpace (v'.1, ψ' v') = 𝒢.toOrbitSpace (v.1, ψ v)) :
    ContDiffAt ℝ ∞ τ v ∧ (ParametrizedGaugeSystem.fibreFderiv (fun w => (τ w).2) v).det ≠ 0 ∧
      ∃ (g₀ : G) (ξ ξ' : ℝ × RealCoordinateSpace r → L) (η : RealCoordinateSpace r →L[ℝ] L), ContDiffAt ℝ ∞ ξ v ∧
        ContDiffAt ℝ ∞ ξ' v ∧ ξ v = 0 ∧ ξ' v = 0 ∧
        (∀ᶠ w in 𝓝 v, ψ' (τ w) = 𝒢.action w.1 (𝒢.expMap (ξ' w) * (𝒢.expMap (ξ w))⁻¹ * g₀) (ψ w)) ∧
        ParametrizedGaugeSystem.fibreFderiv ψ' (τ v) ∘L ParametrizedGaugeSystem.fibreFderiv (fun w => (τ w).2) v =
          (𝒢.configurationAction g₀ : X →L[ℝ] X) ∘L ParametrizedGaugeSystem.fibreFderiv ψ v + 𝒢.infinitesimalAction v.1 (ψ' (τ v)) ∘L η := by
  have hten := tendsto_chartTransition hQ hV hc hc' τ hτ v hv hW
  obtain ⟨hτV, hτe⟩ := hτ v hv hW
  obtain ⟨-, g₀, hg₀⟩ := (toOrbitSpace_eq_iff hQ hV _ _).1 hτe.symm
  simp only at hg₀
  have hΩ : ((v.1, ψ' (τ v)) : ℝ × X) ∈ 𝒢.domain := by
    have := (hc'.mem_zeroSet (τ v) hτV).1
    rw [hτ1] at this
    exact this
  obtain ⟨N, ξs, s, -, hsl⟩ := hS X Y L L' G 𝒢 hV (v.1, ψ' (τ v)) hΩ univ Filter.univ_mem
  have hrel := eventually_chartTransition_eq_action_slice hQ hO hV hc hc' τ hτ1 hτ v hv hW g₀ hg₀ hsl
  have hNn : N ∈ 𝓝 ((v.1, ψ' (τ v)) : ℝ × X) := hsl.isOpen.mem_nhds hsl.basepoint_mem
  have hs : ContDiffAt ℝ ∞ s (v.1, ψ' (τ v)) := hsl.contDiffOn_slicePoint.contDiffAt hNn
  have hξs : ContDiffAt ℝ ∞ ξs (v.1, ψ' (τ v)) := hsl.contDiffOn_generator.contDiffAt hNn
  have hψ : ContDiffAt ℝ ∞ ψ v := hc.contDiffOn.contDiffAt (hc.isOpen.mem_nhds hv)
  have hψ' : ContDiffAt ℝ ∞ ψ' (τ v) := hc'.contDiffOn.contDiffAt (hc'.isOpen.mem_nhds hτV)
  have hact : ContDiff ℝ ∞ (fun z : ℝ × X => 𝒢.action z.1 g₀ z.2) := (hO X Y L L' G 𝒢 hV).2.2.1 g₀
  have h1ne : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  let P1 : ℝ × RealCoordinateSpace r → ℝ × X := fun w => (w.1, 𝒢.action w.1 g₀ (ψ w))
  have hP1 : ContDiffAt ℝ ∞ P1 v :=
    contDiffAt_fst.prodMk (hact.contDiffAt.comp v (contDiffAt_fst.prodMk hψ))
  have hP1v : P1 v = (v.1, ψ' (τ v)) := by simp [P1, hg₀]
  let ι₂ : ℝ × RealCoordinateSpace r → ℝ × X := fun w' => (w'.1, ψ' w')
  have hι₂ : ContDiffAt ℝ ∞ ι₂ (τ v) := contDiffAt_fst.prodMk hψ'
  have hP2v : ι₂ (τ v) = (v.1, ψ' (τ v)) := by simp [ι₂, hτ1]
  have hs1 : ContDiffAt ℝ ∞ (fun w => s (P1 w)) v := by
    have h := hs
    rw [← hP1v] at h
    exact h.comp v hP1
  have hξ1 : ContDiffAt ℝ ∞ (fun w => ξs (P1 w)) v := by
    have h := hξs
    rw [← hP1v] at h
    exact h.comp v hP1
  have hs2 : ContDiffAt ℝ ∞ (fun w' => s (ι₂ w')) (τ v) := by
    have h := hs
    rw [← hP2v] at h
    exact h.comp (τ v) hι₂
  have hfix := hsl.generator_eq_zero_and_eq_of_gaugeFixed (v.1, ψ' (τ v)) hsl.basepoint_mem (by simp)
  simp only at hfix
  have hαd : DifferentiableAt ℝ (fun y => ξs (v.1, y)) (ψ' (τ v)) :=
    differentiableAt_apply_prodMk_right (f := ξs) (p := (v.1, ψ' (τ v))) (hξs.differentiableAt h1ne)
  have hβd : DifferentiableAt ℝ (fun y => s (v.1, y)) (ψ' (τ v)) :=
    differentiableAt_apply_prodMk_right (f := s) (p := (v.1, ψ' (τ v))) (hs.differentiableAt h1ne)
  have hev : ∀ᶠ y in 𝓝 (ψ' (τ v)), 𝒢.action v.1 (𝒢.expMap (ξs (v.1, y))) (s (v.1, y)) = y := by
    have hc2 : ContinuousAt (fun y : X => ((v.1, y) : ℝ × X)) (ψ' (τ v)) := by fun_prop
    filter_upwards [hc2.eventually_mem hNn] with y hy
    exact (hsl.slice_decomposition _ hy).2.2
  have hSD := infinitesimalAction_fderiv_add_fderiv_eq hV v.1 (ψ' (τ v)) _ _ hαd hβd hfix.1 hfix.2 hev
  have hD₂ : ParametrizedGaugeSystem.fibreFderiv (fun w' => s (ι₂ w')) (τ v) =
      fderiv ℝ (fun y => s (v.1, y)) (ψ' (τ v)) ∘L ParametrizedGaugeSystem.fibreFderiv ψ' (τ v) := by
    have hK : DifferentiableAt ℝ (fun y => s ((τ v).1, y)) (ψ' (τ v)) := by
      rw [hτ1]; exact hβd
    have h := fibreFderiv_postcomp (fun t y => s (t, y)) ψ' (τ v) hK (hψ'.differentiableAt h1ne)
    simp only [hτ1] at h
    exact h
  have hD₁ : ParametrizedGaugeSystem.fibreFderiv (fun w => s (P1 w)) v = fderiv ℝ (fun y => s (v.1, y)) (ψ' (τ v)) ∘L
      ((𝒢.configurationAction g₀ : X →L[ℝ] X) ∘L ParametrizedGaugeSystem.fibreFderiv ψ v) := by
    have hK : HasFDerivAt (fun y => s (v.1, 𝒢.action v.1 g₀ y))
        (fderiv ℝ (fun y => s (v.1, y)) (ψ' (τ v)) ∘L (𝒢.configurationAction g₀ : X →L[ℝ] X)) (ψ v) := by
      have h1 := hasFDerivAt_action hV v.1 g₀ (ψ v)
      have h2 : HasFDerivAt (fun y => s (v.1, y)) (fderiv ℝ (fun y => s (v.1, y)) (ψ' (τ v)))
          (𝒢.action v.1 g₀ (ψ v)) := by
        rw [← hg₀]; exact hβd.hasFDerivAt
      exact h2.comp (ψ v) h1
    calc ParametrizedGaugeSystem.fibreFderiv (fun w => s (P1 w)) v =
        fderiv ℝ (fun y => s (v.1, 𝒢.action v.1 g₀ y)) (ψ v) ∘L ParametrizedGaugeSystem.fibreFderiv ψ v :=
          fibreFderiv_postcomp (fun t y => s (t, 𝒢.action t g₀ y)) ψ v hK.differentiableAt
            (hψ.differentiableAt h1ne)
      _ = _ := by rw [hK.fderiv, ContinuousLinearMap.comp_assoc]
  have hbas' := hc'.isBasis_fibreDeriv (τ v) hτV
  rw [hτ1] at hbas'
  have hinj2 : Function.Injective (ParametrizedGaugeSystem.fibreFderiv (fun w' => s (ι₂ w')) (τ v)) := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    rw [hD₂] at hu
    simp only [ContinuousLinearMap.comp_apply] at hu
    have h1 := hSD (ParametrizedGaugeSystem.fibreFderiv ψ' (τ v) u)
    rw [hu, add_zero] at h1
    have h2 : (ParametrizedGaugeSystem.fibreFderiv ψ' (τ v)).coprod (𝒢.infinitesimalAction v.1 (ψ' (τ v)))
        (u, -(fderiv ℝ (fun y => ξs (v.1, y)) (ψ' (τ v)) (ParametrizedGaugeSystem.fibreFderiv ψ' (τ v) u))) =
        (ParametrizedGaugeSystem.fibreFderiv ψ' (τ v)).coprod (𝒢.infinitesimalAction v.1 (ψ' (τ v))) (0, 0) := by
      simp [ContinuousLinearMap.coprod_apply, h1]
    exact congrArg Prod.fst (hbas'.1 h2)
  obtain ⟨Λ, hΛ⟩ := exists_leftInverse_of_injective _ hinj2
  let H : ℝ × RealCoordinateSpace r → ℝ × RealCoordinateSpace r := fun w' => (w'.1, Λ (s (ι₂ w')))
  have hH : ContDiffAt ℝ ∞ H (τ v) :=
    contDiffAt_fst.prodMk (Λ.contDiff.contDiffAt.comp (τ v) hs2)
  have hHd : HasFDerivAt H ((ContinuousLinearMap.fst ℝ ℝ (RealCoordinateSpace r)).prod
      (Λ ∘L fderiv ℝ (fun w' => s (ι₂ w')) (τ v))) (τ v) :=
    hasFDerivAt_fst.prodMk (Λ.hasFDerivAt.comp (τ v) (hs2.differentiableAt h1ne).hasFDerivAt)
  have hHinj : Function.Injective (fderiv ℝ H (τ v)) := by
    rw [hHd.fderiv, injective_iff_map_eq_zero]
    rintro ⟨a, u⟩ h
    have ha : a = 0 := congrArg Prod.fst h
    subst ha
    have h2 : Λ (fderiv ℝ (fun w' => s (ι₂ w')) (τ v) (0, u)) = 0 := congrArg Prod.snd h
    have h3 : fderiv ℝ (fun w' => s (ι₂ w')) (τ v) (0, u) =
        ParametrizedGaugeSystem.fibreFderiv (fun w' => s (ι₂ w')) (τ v) u := by
      rw [fibreFderiv_eq_fderiv_comp_inr _ _ (hs2.differentiableAt h1ne)]; rfl
    rw [h3, hΛ u] at h2
    rw [h2]; rfl
  obtain ⟨Hi, hHi, hHiev⟩ := exists_contDiffAt_leftInverse_of_injective_fderiv H (τ v) hH hHinj
  have hτev : τ =ᶠ[𝓝 v] fun w => Hi (w.1, Λ (s (P1 w))) := by
    filter_upwards [hten.eventually hHiev, hrel] with w h1 h2
    rw [← h1]
    show Hi ((τ w).1, Λ (s ((τ w).1, ψ' (τ w)))) = Hi (w.1, Λ (s (w.1, 𝒢.action w.1 g₀ (ψ w))))
    rw [hτ1, h2.1]
  have hG : ContDiffAt ℝ ∞ (fun w => ((w.1, Λ (s (P1 w))) : ℝ × RealCoordinateSpace r)) v :=
    contDiffAt_fst.prodMk (Λ.contDiff.contDiffAt.comp v hs1)
  have hHτ : H (τ v) = (v.1, Λ (s (P1 v))) := by
    show ((τ v).1, Λ (s ((τ v).1, ψ' (τ v)))) = (v.1, Λ (s (v.1, 𝒢.action v.1 g₀ (ψ v))))
    rw [hτ1, ← hg₀]
  have hτd : ContDiffAt ℝ ∞ τ v := by
    have h := hHi
    rw [hHτ] at h
    exact (h.comp v hG).congr_of_eventuallyEq hτev
  have hs1eq : (fun w => s (P1 w)) =ᶠ[𝓝 v] fun w => s (ι₂ (τ w)) := by
    filter_upwards [hrel] with w h
    show s (w.1, 𝒢.action w.1 g₀ (ψ w)) = s ((τ w).1, ψ' (τ w))
    rw [hτ1]; exact h.1
  have hchain : ParametrizedGaugeSystem.fibreFderiv (fun w => s (P1 w)) v =
      ParametrizedGaugeSystem.fibreFderiv (fun w' => s (ι₂ w')) (τ v) ∘L ParametrizedGaugeSystem.fibreFderiv (fun w => (τ w).2) v := by
    rw [fibreFderiv_congr_of_eventuallyEq hs1eq]
    exact fibreFderiv_comp_of_fst_eq (fun w' => s (ι₂ w')) τ v hτ1 (hs2.differentiableAt h1ne)
      (hτd.differentiableAt h1ne)
  have hDM : ∀ u, fderiv ℝ (fun y => s (v.1, y)) (ψ' (τ v))
      (ParametrizedGaugeSystem.fibreFderiv ψ' (τ v) (ParametrizedGaugeSystem.fibreFderiv (fun w => (τ w).2) v u) - 𝒢.configurationAction g₀ (ParametrizedGaugeSystem.fibreFderiv ψ v u)) = 0 := by
    intro u
    have h := DFunLike.congr_fun hchain u
    rw [hD₁, hD₂] at h
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe] at h
    rw [map_sub, h, sub_self]
  have hM : ∀ u, ParametrizedGaugeSystem.fibreFderiv ψ' (τ v) (ParametrizedGaugeSystem.fibreFderiv (fun w => (τ w).2) v u) - 𝒢.configurationAction g₀ (ParametrizedGaugeSystem.fibreFderiv ψ v u) =
      𝒢.infinitesimalAction v.1 (ψ' (τ v)) (fderiv ℝ (fun y => ξs (v.1, y)) (ψ' (τ v))
        (ParametrizedGaugeSystem.fibreFderiv ψ' (τ v) (ParametrizedGaugeSystem.fibreFderiv (fun w => (τ w).2) v u) - 𝒢.configurationAction g₀ (ParametrizedGaugeSystem.fibreFderiv ψ v u))) := by
    intro u
    have h := hSD (ParametrizedGaugeSystem.fibreFderiv ψ' (τ v) (ParametrizedGaugeSystem.fibreFderiv (fun w => (τ w).2) v u) - 𝒢.configurationAction g₀ (ParametrizedGaugeSystem.fibreFderiv ψ v u))
    rw [hDM u, add_zero] at h
    exact h.symm
  let η : RealCoordinateSpace r →L[ℝ] L := fderiv ℝ (fun y => ξs (v.1, y)) (ψ' (τ v)) ∘L
    (ParametrizedGaugeSystem.fibreFderiv ψ' (τ v) ∘L ParametrizedGaugeSystem.fibreFderiv (fun w => (τ w).2) v - (𝒢.configurationAction g₀ : X →L[ℝ] X) ∘L ParametrizedGaugeSystem.fibreFderiv ψ v)
  have hform : ParametrizedGaugeSystem.fibreFderiv ψ' (τ v) ∘L ParametrizedGaugeSystem.fibreFderiv (fun w => (τ w).2) v =
      (𝒢.configurationAction g₀ : X →L[ℝ] X) ∘L ParametrizedGaugeSystem.fibreFderiv ψ v + 𝒢.infinitesimalAction v.1 (ψ' (τ v)) ∘L η := by
    refine ContinuousLinearMap.ext fun u => ?_
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.sub_apply, η, ContinuousLinearEquiv.coe_coe]
    rw [← hM u]
    abel
  have hAinj : Function.Injective (ParametrizedGaugeSystem.fibreFderiv (fun w => (τ w).2) v) := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    have h1 := hM u
    rw [hu, map_zero, zero_sub] at h1
    have hΩv : ((v.1, ψ v) : ℝ × X) ∈ 𝒢.domain := (hc.mem_zeroSet v hv).1
    have hrange := ((hO X Y L L' G 𝒢 hV).2.2.2.2 v.1 (ψ v) hΩv).2 g₀
    have hmem : 𝒢.configurationAction g₀ (ParametrizedGaugeSystem.fibreFderiv ψ v u) ∈ ((𝒢.configurationAction g₀ : X →L[ℝ] X) ∘L 𝒢.infinitesimalAction v.1 (ψ v)).range := by
      rw [← hrange.1, ← hg₀]
      refine LinearMap.mem_range.2 ⟨-(fderiv ℝ (fun y => ξs (v.1, y)) (ψ' (τ v))
        (-𝒢.configurationAction g₀ (ParametrizedGaugeSystem.fibreFderiv ψ v u))), ?_⟩
      rw [ContinuousLinearMap.coe_coe, map_neg, ← h1, neg_neg]
    obtain ⟨k, hk⟩ := LinearMap.mem_range.1 hmem
    simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe] at hk
    have hk2 : 𝒢.infinitesimalAction v.1 (ψ v) k = ParametrizedGaugeSystem.fibreFderiv ψ v u := (𝒢.configurationAction g₀).injective hk
    have hbas := hc.isBasis_fibreDeriv v hv
    have h2 : (ParametrizedGaugeSystem.fibreFderiv ψ v).coprod (𝒢.infinitesimalAction v.1 (ψ v)) (u, -k) =
        (ParametrizedGaugeSystem.fibreFderiv ψ v).coprod (𝒢.infinitesimalAction v.1 (ψ v)) (0, 0) := by
      simp [ContinuousLinearMap.coprod_apply, hk2]
    exact congrArg Prod.fst (hbas.1 h2)
  have hξ2 : ContDiffAt ℝ ∞ (fun w => ξs (ι₂ (τ w))) v := by
    have h := hξs
    rw [← hP2v] at h
    exact h.comp v (hι₂.comp v hτd)
  refine ⟨hτd, det_ne_zero_of_injective _ hAinj, g₀, fun w => ξs (P1 w), fun w => ξs (ι₂ (τ w)), η,
    hξ1, hξ2, ?_, ?_, ?_, hform⟩
  · show ξs (P1 v) = 0
    rw [hP1v]; exact hfix.1
  · show ξs (ι₂ (τ v)) = 0
    rw [hP2v]; exact hfix.1
  · filter_upwards [hrel] with w h
    show ψ' (τ w) = 𝒢.action w.1 (𝒢.expMap (ξs ((τ w).1, ψ' (τ w))) *
      (𝒢.expMap (ξs (w.1, 𝒢.action w.1 g₀ (ψ w))))⁻¹ * g₀) (ψ w)
    rw [hτ1]; exact h.2

end ChartTransitionSmoothness
end MonopoleEquations
