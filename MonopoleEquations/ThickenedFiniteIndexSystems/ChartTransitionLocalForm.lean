import MonopoleEquations.ThickenedFiniteIndexSystems.GroupActionOrbitSpace
open scoped Topology ContDiff
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace ChartTransitionSmoothness

variable {X Y L L' G : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [NormedAddCommGroup L]
  [NormedSpace ℝ L] [CompleteSpace L] [NormedAddCommGroup L'] [NormedSpace ℝ L'] [CompleteSpace L']
  [Group G] {𝒢 : ParametrizedGaugeSystem X Y L L' G}
variable {r : ℕ} {V V' : Set (ℝ × RealCoordinateSpace r)} {ψ ψ' : ℝ × RealCoordinateSpace r → X}

theorem eventually_chartTransition_eq_action_slice (hQ : OrbitMapOpenSeparated) (hO : OrbitDirectionsEquivariant) (hV : 𝒢.IsAdmissible) (hc : 𝒢.IsLiftedChart V ψ)
    (hc' : 𝒢.IsLiftedChart V' ψ') (τ : ℝ × RealCoordinateSpace r → ℝ × RealCoordinateSpace r) (hτ1 : ∀ w, (τ w).1 = w.1)
    (hτ : ∀ v ∈ V, (∃ v' ∈ V', 𝒢.toOrbitSpace (v'.1, ψ' v') = 𝒢.toOrbitSpace (v.1, ψ v)) →
      τ v ∈ V' ∧ 𝒢.toOrbitSpace ((τ v).1, ψ' (τ v)) = 𝒢.toOrbitSpace (v.1, ψ v))
    (v : ℝ × RealCoordinateSpace r) (hv : v ∈ V) (hW : ∃ v' ∈ V', 𝒢.toOrbitSpace (v'.1, ψ' v') = 𝒢.toOrbitSpace (v.1, ψ v))
    (g₀ : G) (hg₀ : ψ' (τ v) = 𝒢.action v.1 g₀ (ψ v)) {N : Set (ℝ × X)} {ξs : ℝ × X → L}
    {s : ℝ × X → X} (hsl : 𝒢.IsLocalSlice (v.1, ψ' (τ v)) N ξs s) :
    ∀ᶠ w in 𝓝 v, s (w.1, 𝒢.action w.1 g₀ (ψ w)) = s (w.1, ψ' (τ w)) ∧
      ψ' (τ w) = 𝒢.action w.1 (𝒢.expMap (ξs (w.1, ψ' (τ w))) *
        (𝒢.expMap (ξs (w.1, 𝒢.action w.1 g₀ (ψ w))))⁻¹ * g₀) (ψ w) := by
  have hten := tendsto_chartTransition hQ hV hc hc' τ hτ v hv hW
  obtain ⟨hτV, -⟩ := hτ v hv hW
  have hact : Continuous (fun z : ℝ × X => 𝒢.action z.1 g₀ z.2) :=
    ((hO X Y L L' G 𝒢 hV).2.2.1 g₀).continuous
  have hψ : ContinuousAt ψ v := hc.contDiffOn.continuousOn.continuousAt (hc.isOpen.mem_nhds hv)
  have hψ' : ContinuousAt ψ' (τ v) := hc'.contDiffOn.continuousOn.continuousAt (hc'.isOpen.mem_nhds hτV)
  have hP1 : ContinuousAt (fun w : ℝ × RealCoordinateSpace r => ((w.1, 𝒢.action w.1 g₀ (ψ w)) : ℝ × X)) v := by
    have h1 : ContinuousAt (fun w : ℝ × RealCoordinateSpace r => ((w.1, ψ w) : ℝ × X)) v :=
      continuousAt_fst.prodMk hψ
    exact continuousAt_fst.prodMk (hact.continuousAt.comp h1)
  have hNv : ((v.1, 𝒢.action v.1 g₀ (ψ v)) : ℝ × X) ∈ N := by rw [← hg₀]; exact hsl.basepoint_mem
  have E1 : ∀ᶠ w in 𝓝 v, ((w.1, 𝒢.action w.1 g₀ (ψ w)) : ℝ × X) ∈ N :=
    hP1.eventually_mem (hsl.isOpen.mem_nhds hNv)
  have hcont₂ : ContinuousAt (fun w' : ℝ × RealCoordinateSpace r => ((w'.1, ψ' w') : ℝ × X)) (τ v) :=
    continuousAt_fst.prodMk hψ'
  have hNτ : (((τ v).1, ψ' (τ v)) : ℝ × X) ∈ N := by rw [hτ1]; exact hsl.basepoint_mem
  have E2 : ∀ᶠ w in 𝓝 v, (((τ w).1, ψ' (τ w)) : ℝ × X) ∈ N :=
    hten.eventually (hcont₂.eventually_mem (hsl.isOpen.mem_nhds hNτ))
  have E3 : ∀ᶠ w in 𝓝 v, w ∈ {v ∈ V | ∃ v' ∈ V', 𝒢.toOrbitSpace (v'.1, ψ' v') = 𝒢.toOrbitSpace (v.1, ψ v)} :=
    (isOpen_chart_overlap hQ hV hc hc').mem_nhds ⟨hv, hW⟩
  filter_upwards [E1, E2, E3] with w h1 h2 h3
  rw [hτ1] at h2
  obtain ⟨hwV, hwW⟩ := h3
  obtain ⟨-, hτwe⟩ := hτ w hwV hwW
  obtain ⟨-, g, hg⟩ := (toOrbitSpace_eq_iff hQ hV _ _).1 hτwe.symm
  simp only at hg
  obtain ⟨hs1N, hs1δ, hs1a⟩ := hsl.slice_decomposition _ h1
  obtain ⟨hs2N, hs2δ, hs2a⟩ := hsl.slice_decomposition _ h2
  simp only at hs1N hs1δ hs1a hs2N hs2δ hs2a
  have hk : 𝒢.action w.1 ((𝒢.expMap (ξs (w.1, ψ' (τ w))))⁻¹ * g * g₀⁻¹ *
      𝒢.expMap (ξs (w.1, 𝒢.action w.1 g₀ (ψ w)))) (s (w.1, 𝒢.action w.1 g₀ (ψ w))) = s (w.1, ψ' (τ w)) := by
    simp only [hV.act_mul]
    rw [hs1a, action_inv_action hV, ← hg]
    have h5 := action_inv_action hV w.1 (𝒢.expMap (ξs (w.1, ψ' (τ w)))) (s (w.1, ψ' (τ w)))
    rw [hs2a] at h5
    exact h5
  have hTriv := hsl.triv_of_gaugeFixed_of_act_gaugeFixed w.1 _ _ hs1N (by rw [hk]; exact hs2N) hs1δ (by rw [hk]; exact hs2δ)
  have heq : s (w.1, 𝒢.action w.1 g₀ (ψ w)) = s (w.1, ψ' (τ w)) := by
    rw [← hk, hTriv.1 w.1]
  refine ⟨heq, ?_⟩
  calc ψ' (τ w) = 𝒢.action w.1 (𝒢.expMap (ξs (w.1, ψ' (τ w)))) (s (w.1, ψ' (τ w))) := hs2a.symm
    _ = 𝒢.action w.1 (𝒢.expMap (ξs (w.1, ψ' (τ w)))) ((𝒢.action w.1 (𝒢.expMap (ξs (w.1, 𝒢.action w.1 g₀ (ψ w))))⁻¹
          (𝒢.action w.1 (𝒢.expMap (ξs (w.1, 𝒢.action w.1 g₀ (ψ w)))) (s (w.1, 𝒢.action w.1 g₀ (ψ w)))))) := by
        rw [action_inv_action hV, heq]
    _ = _ := by rw [hs1a]; simp only [hV.act_mul]

end ChartTransitionSmoothness
end MonopoleEquations
