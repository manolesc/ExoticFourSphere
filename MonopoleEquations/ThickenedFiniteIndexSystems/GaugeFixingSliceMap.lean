import MonopoleEquations.ThickenedFiniteIndexSystems.LevelCompletion
open scoped Topology ContDiff
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace LocalGaugeFixingGaugeAlgebraTarget
variable {X Y L L' G : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup L] [NormedSpace ℝ L] [CompleteSpace L]
  [NormedAddCommGroup L'] [NormedSpace ℝ L'] [CompleteSpace L'] [Group G] {𝒢 : ParametrizedGaugeSystem X Y L L' G}

def gaugeFixingSliceMap (𝒢 : ParametrizedGaugeSystem X Y L L' G) (t : ℝ) (x : X) (p : X × L) : X × L' :=
  (p.1, 𝒢.gaugeFixing t p.1 (𝒢.action t (𝒢.expMap p.2) x - p.1))

theorem action_expMap_zero_eq_self (h : 𝒢.SatisfiesGlobalAxioms) (t : ℝ) (x : X) : 𝒢.action t (𝒢.expMap 0) x = x := by
  rw [h.expMap_zero, h.action_one]

theorem contDiff_fun_action_expMap (h : 𝒢.SatisfiesGlobalAxioms) (t : ℝ) (x : X) : ContDiff ℝ ∞ fun ξ : L => 𝒢.action t (𝒢.expMap ξ) x :=
  h.contDiff_action_expMap.comp (contDiff_id.prodMk (contDiff_const : ContDiff ℝ ∞ fun _ : L => ((t, x) : ℝ × X)))

theorem contDiff_gaugeFixingOperator (h : 𝒢.SatisfiesGlobalAxioms) (t : ℝ) : ContDiff ℝ ∞ fun w : X => 𝒢.gaugeFixing t w :=
  h.contDiff_gaugeFixing.comp ((contDiff_const : ContDiff ℝ ∞ fun _ : X => t).prodMk contDiff_id)

theorem contDiff_gaugeFixingSliceMap (h : 𝒢.SatisfiesGlobalAxioms) (t : ℝ) (x : X) : ContDiff ℝ ∞ (gaugeFixingSliceMap 𝒢 t x) := by
  unfold gaugeFixingSliceMap
  refine contDiff_fst.prodMk ?_
  exact ((contDiff_gaugeFixingOperator h t).comp contDiff_fst).clm_apply
    (((contDiff_fun_action_expMap h t x).comp contDiff_snd).sub contDiff_fst)

def gaugeFixingSliceMapDeriv (𝒢 : ParametrizedGaugeSystem X Y L L' G) (t : ℝ) (x : X) : X × L →L[ℝ] X × L' :=
  (ContinuousLinearMap.fst ℝ X L).prod
    (𝒢.gaugeFixing t x ∘L (𝒢.infinitesimalAction t x ∘L ContinuousLinearMap.snd ℝ X L - ContinuousLinearMap.fst ℝ X L))

theorem hasFDerivAt_gaugeFixingSliceMap (h : 𝒢.SatisfiesGlobalAxioms) (t : ℝ) (x : X) :
    HasFDerivAt (gaugeFixingSliceMap 𝒢 t x) (gaugeFixingSliceMapDeriv 𝒢 t x) (x, 0) := by
  have hB : HasFDerivAt (fun p : X × L => 𝒢.gaugeFixing t p.1)
      ((fderiv ℝ (fun w : X => 𝒢.gaugeFixing t w) x).comp (ContinuousLinearMap.fst ℝ X L)) (x, 0) :=
    ((contDiff_gaugeFixingOperator h t).differentiable (by simp)).differentiableAt.hasFDerivAt.comp (x, (0 : L))
      hasFDerivAt_fst
  have hA : HasFDerivAt (fun ξ : L => 𝒢.action t (𝒢.expMap ξ) x) (𝒢.infinitesimalAction t x) 0 :=
    ((contDiff_fun_action_expMap h t x).differentiable (by simp)).differentiableAt.hasFDerivAt
  have hu : HasFDerivAt (fun p : X × L => 𝒢.action t (𝒢.expMap p.2) x - p.1)
      (𝒢.infinitesimalAction t x ∘L ContinuousLinearMap.snd ℝ X L - ContinuousLinearMap.fst ℝ X L) (x, 0) :=
    have h1 : HasFDerivAt (fun p : X × L => 𝒢.action t (𝒢.expMap p.2) x) (𝒢.infinitesimalAction t x ∘L ContinuousLinearMap.snd ℝ X L)
      (x, 0) := by
      have h2 : HasFDerivAt (@Prod.snd X L) (ContinuousLinearMap.snd ℝ X L) ((x, (0 : L)) : X × L) :=
        hasFDerivAt_snd
      exact HasFDerivAt.comp (g := fun ξ : L => 𝒢.action t (𝒢.expMap ξ) x) ((x, (0 : L)) : X × L) hA h2
    h1.sub hasFDerivAt_fst
  have hΦ := hB.clm_apply hu
  have h0 : 𝒢.action t (𝒢.expMap (x, (0 : L)).2) x - (x, (0 : L)).1 = 0 := by
    simp [action_expMap_zero_eq_self h]
  rw [h0, map_zero, add_zero] at hΦ
  exact hasFDerivAt_fst.prodMk hΦ

theorem range_gaugeFixingSliceMapDeriv_eq_top (t : ℝ) (x : X) (hinv : (𝒢.gaugeFixing t x ∘L 𝒢.infinitesimalAction t x).IsInvertible) :
    (gaugeFixingSliceMapDeriv 𝒢 t x).range = ⊤ := by
  rw [LinearMap.range_eq_top]
  rintro ⟨a, b⟩
  obtain ⟨η, hη⟩ := hinv.surjective (b + 𝒢.gaugeFixing t x a)
  refine ⟨(a, η), ?_⟩
  show ((a, 𝒢.gaugeFixing t x (𝒢.infinitesimalAction t x η - a)) : X × L') = (a, b)
  rw [ContinuousLinearMap.comp_apply] at hη
  rw [map_sub, hη]; simp

theorem exists_expMap_gaugeFixing_eq_zero_of_near (h : 𝒢.SatisfiesGlobalAxioms) (t : ℝ) (x : X) (hinv : (𝒢.gaugeFixing t x ∘L 𝒢.infinitesimalAction t x).IsInvertible)
    (ε : ℝ) (hε : 0 < ε) : ∃ ε' > 0, ∀ w : X, ‖w - x‖ < ε' → ∃ ξ : L, ‖ξ‖ < ε ∧
      𝒢.gaugeFixing t w (𝒢.action t (𝒢.expMap ξ) x - w) = 0 := by
  have hs : HasStrictFDerivAt (gaugeFixingSliceMap 𝒢 t x) (gaugeFixingSliceMapDeriv 𝒢 t x) (x, 0) :=
    (contDiff_gaugeFixingSliceMap h t x).contDiffAt.hasStrictFDerivAt' (hasFDerivAt_gaugeFixingSliceMap h t x) (by simp)
  have hmap := hs.map_nhds_eq_of_surj (range_gaugeFixingSliceMapDeriv_eq_top t x hinv)
  have hP0 : gaugeFixingSliceMap 𝒢 t x (x, 0) = (x, 0) := by simp [gaugeFixingSliceMap, action_expMap_zero_eq_self h]
  rw [hP0] at hmap
  have hU : gaugeFixingSliceMap 𝒢 t x '' Metric.ball (x, (0 : L)) ε ∈ 𝓝 ((x, (0 : L')) : X × L') := by
    rw [← hmap]; exact image_mem_map (Metric.ball_mem_nhds _ hε)
  obtain ⟨ε', hε', hb⟩ := Metric.mem_nhds_iff.1 hU
  refine ⟨ε', hε', fun w hw => ?_⟩
  have hw' : ((w, (0 : L')) : X × L') ∈ Metric.ball ((x, (0 : L')) : X × L') ε' := by
    rw [Metric.mem_ball, Prod.dist_eq]; simpa [dist_eq_norm] using hw
  obtain ⟨⟨a, ξ⟩, hm, he⟩ := hb hw'
  simp only [gaugeFixingSliceMap, Prod.mk.injEq] at he
  obtain ⟨rfl, he⟩ := he
  refine ⟨ξ, ?_, he⟩
  rw [Metric.mem_ball, Prod.dist_eq] at hm
  have := (le_max_right _ _).trans_lt hm
  simpa [dist_eq_norm] using this

end LocalGaugeFixingGaugeAlgebraTarget
end MonopoleEquations
