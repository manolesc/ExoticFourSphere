import MonopoleEquations.ThickenedFiniteIndexSystems.OrbitActionDifferentiability
open scoped Topology ContDiff
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace OrbitTangentSpace
open ParametrizedGaugeSystem

variable {X Y L L' G : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] [NormedAddCommGroup L] [NormedSpace ℝ L] [NormedAddCommGroup L'] [NormedSpace ℝ L']
  [Group G] {𝒢 : ParametrizedGaugeSystem X Y L L' G}

theorem configurationAction_apply_inv_apply (g : G) (w : X) : 𝒢.configurationAction g (𝒢.configurationAction g⁻¹ w) = w := by
  have H : 𝒢.configurationAction g * 𝒢.configurationAction g⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  exact congrArg (fun e : X ≃L[ℝ] X => e w) H

theorem action_expMap_eq_of_isLocalSlice (h : 𝒢.IsAdmissible) {t : ℝ} {y : X} {N : Set (ℝ × X)} {ξ' : ℝ × X → L}
    {s : ℝ × X → X} (hS : 𝒢.IsLocalSlice (t, y) N ξ' s) (w : X) (k : G) (hw : (t, w) ∈ N)
    (hk : w = 𝒢.action t k y) : 𝒢.action t (𝒢.expMap (ξ' (t, w))) y = w := by
  obtain ⟨hsN, hsδ, hsact⟩ := hS.slice_decomposition (t, w) hw
  dsimp only at hsN hsδ hsact
  generalize hu : 𝒢.expMap (ξ' (t, w)) = u at hsact ⊢
  have hs : s (t, w) = 𝒢.action t (u⁻¹ * k) y := by
    calc s (t, w) = 𝒢.action t (u⁻¹ * u) (s (t, w)) := by rw [inv_mul_cancel, h.act_one]
      _ = 𝒢.action t u⁻¹ w := by rw [h.act_mul, hsact]
      _ = _ := by rw [h.act_mul, hk]
  have hT := hS.triv_of_gaugeFixed_of_act_gaugeFixed t y (u⁻¹ * k) hS.basepoint_mem (by rw [← hs]; exact hsN) (by simp)
    (by dsimp only; rw [← hs]; exact hsδ)
  rw [hT.1 t y] at hs
  rw [hs] at hsact
  exact hsact

theorem exists_configurationAction_comp_infinitesimalAction_eq [CompleteSpace X] [CompleteSpace Y] [CompleteSpace L] [CompleteSpace L'] [Fact HasLocalSlices]
    (h : 𝒢.IsAdmissible) (t : ℝ) (x : X) (g : G) (hz : (t, x) ∈ 𝒢.domain) :
    ∃ A : L →L[ℝ] L, (𝒢.configurationAction g : X →L[ℝ] X) ∘L 𝒢.infinitesimalAction t x = 𝒢.infinitesimalAction t (𝒢.action t g x) ∘L A := by
  have hy : (t, 𝒢.action t g x) ∈ 𝒢.domain := h.act_mem_domain t x g hz
  obtain ⟨N, ξ', s, -, hS⟩ :=
    (Fact.out : HasLocalSlices) X Y L L' G 𝒢 h (t, 𝒢.action t g x) hy univ univ_mem
  let φ : L → X := fun ξ => 𝒢.action t g (𝒢.action t (𝒢.expMap ξ) x)
  have hφ0 : φ 0 = 𝒢.action t g x := by simp only [φ, action_expMap_zero h]
  have hφd : HasFDerivAt φ ((𝒢.configurationAction g : X →L[ℝ] X) ∘L 𝒢.infinitesimalAction t x) 0 :=
    (hasFDerivAt_action h t g _).comp 0 (hasFDerivAt_action_expMap_zero h t x)
  have hactc : Continuous fun y : X => 𝒢.action t g y :=
    continuous_iff_continuousAt.2 fun y => (hasFDerivAt_action h t g y).continuousAt
  have hφc : Continuous fun ξ => ((t, φ ξ) : ℝ × X) :=
    continuous_const.prodMk (hactc.comp (contDiff_action_expMap h t x).continuous)
  let η : L → L := fun ξ => ξ' (t, φ ξ)
  have hξ' : DifferentiableAt ℝ ξ' (t, φ 0) := by
    rw [hφ0]
    exact (hS.contDiffOn_generator.contDiffAt (hS.isOpen.mem_nhds hS.basepoint_mem)).differentiableAt (by simp)
  have hη : DifferentiableAt ℝ η 0 :=
    hξ'.comp (0 : L) ((hasFDerivAt_const t (0 : L)).prodMk hφd).differentiableAt
  have hη0 : η 0 = 0 := by
    simp only [η, hφ0]
    exact (hS.generator_eq_zero_and_eq_of_gaugeFixed (t, 𝒢.action t g x) hS.basepoint_mem (by simp)).1
  have hO : HasFDerivAt (fun ζ : L => 𝒢.action t (𝒢.expMap ζ) (𝒢.action t g x)) (𝒢.infinitesimalAction t (𝒢.action t g x)) (η 0) := by
    rw [hη0]; exact hasFDerivAt_action_expMap_zero h t _
  have hR := hO.comp (0 : L) hη.hasFDerivAt
  have hN : ∀ᶠ ξ in 𝓝 (0 : L), (t, φ ξ) ∈ N := by
    have : N ∈ 𝓝 ((t, φ 0) : ℝ × X) := by rw [hφ0]; exact hS.isOpen.mem_nhds hS.basepoint_mem
    exact hφc.continuousAt.preimage_mem_nhds this
  have hev : φ =ᶠ[𝓝 0] ((fun ζ : L => 𝒢.action t (𝒢.expMap ζ) (𝒢.action t g x)) ∘ η) := by
    filter_upwards [hN] with ξ hξ
    have hk : φ ξ = 𝒢.action t (g * 𝒢.expMap ξ * g⁻¹) (𝒢.action t g x) := by
      simp only [φ, ← h.act_mul, mul_assoc, inv_mul_cancel, mul_one]
    exact (action_expMap_eq_of_isLocalSlice h hS (φ ξ) _ hξ hk).symm
  exact ⟨fderiv ℝ η 0, hφd.unique (hR.congr_of_eventuallyEq hev)⟩

theorem range_infinitesimalAction_action [CompleteSpace X] [CompleteSpace Y] [CompleteSpace L] [CompleteSpace L']
    [Fact HasLocalSlices] (h : 𝒢.IsAdmissible) (t : ℝ) (x : X) (g : G) (hz : (t, x) ∈ 𝒢.domain) :
    (𝒢.infinitesimalAction t (𝒢.action t g x)).range = ((𝒢.configurationAction g : X →L[ℝ] X) ∘L 𝒢.infinitesimalAction t x).range := by
  obtain ⟨A, hA⟩ := exists_configurationAction_comp_infinitesimalAction_eq h t x g hz
  obtain ⟨B, hB⟩ := exists_configurationAction_comp_infinitesimalAction_eq h t (𝒢.action t g x) g⁻¹ (h.act_mem_domain t x g hz)
  have hx : 𝒢.action t g⁻¹ (𝒢.action t g x) = x := by rw [← h.act_mul, inv_mul_cancel, h.act_one]
  rw [hx] at hB
  apply le_antisymm
  · rintro _ ⟨v, rfl⟩
    refine ⟨B v, ?_⟩
    have H := congrArg (fun M : L →L[ℝ] X => 𝒢.configurationAction g (M v)) hB
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, configurationAction_apply_inv_apply] at H
    exact H.symm
  · rintro _ ⟨v, rfl⟩
    refine ⟨A v, ?_⟩
    have H := congrArg (fun M : L →L[ℝ] X => M v) hA
    simp only [ContinuousLinearMap.comp_apply] at H
    exact H.symm

end OrbitTangentSpace
end MonopoleEquations
