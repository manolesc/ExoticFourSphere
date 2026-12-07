import MonopoleEquations.ThickenedFiniteIndexSystems.EquivariantKernelSection
import MonopoleEquations.ThickenedFiniteIndexSystems.ActionSaturation
open scoped Topology ContDiff
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace SliceTransport
open ParametrizedGaugeSystem EquivariantCutoffSection

variable {X Y L L' G Λ H : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] [NormedAddCommGroup L] [NormedSpace ℝ L] [NormedAddCommGroup L'] [NormedSpace ℝ L']
  [Group G] [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup H] [NormedSpace ℝ H]
  {𝒢 : ParametrizedGaugeSystem X Y L L' G} {Θ : EquivariantKernelBundle X Y G Λ H} {z₀ : ℝ × X} {N : Set (ℝ × X)} {ξ : ℝ × X → L}
  {s : ℝ × X → X}

open Classical in
def transportFromSlice (𝒢 : ParametrizedGaugeSystem X Y L L' G) (Θ : EquivariantKernelBundle X Y G Λ H) (z₀ : ℝ × X) (N : Set (ℝ × X)) (f : ℝ × X → Λ)
    (t : ℝ) (x : X) : Λ :=
  if h : ∃ p : G × X, (t, p.2) ∈ N ∧ 𝒢.gaugeFixing z₀.1 z₀.2 (p.2 - z₀.2) = 0 ∧ 𝒢.action t p.1 p.2 = x then
    Θ.extensionAction h.choose.1 (f (t, h.choose.2)) else 0

theorem transportFromSlice_action_of_mem (hv : 𝒢.IsAdmissible) (htr : ∀ g, 𝒢.ActsTrivially g → Θ.extensionAction g = 1) (hs : 𝒢.IsLocalSlice z₀ N ξ s)
    (f : ℝ × X → Λ) {t : ℝ} {x : X} (g : G) (h1 : (t, x) ∈ N) (h2 : 𝒢.gaugeFixing z₀.1 z₀.2 (x - z₀.2) = 0) :
    transportFromSlice 𝒢 Θ z₀ N f t (𝒢.action t g x) = Θ.extensionAction g (f (t, x)) := by
  have h : ∃ p : G × X, (t, p.2) ∈ N ∧ 𝒢.gaugeFixing z₀.1 z₀.2 (p.2 - z₀.2) = 0 ∧
      𝒢.action t p.1 p.2 = 𝒢.action t g x := ⟨(g, x), h1, h2, rfl⟩
  rw [transportFromSlice, dif_pos h]
  obtain ⟨a1, a2, a3⟩ := h.choose_spec
  generalize h.choose = p at a1 a2 a3
  have e : 𝒢.action t (g⁻¹ * p.1) p.2 = x := by rw [hv.act_mul, a3, action_inv_action hv]
  have tr := hs.triv_of_gaugeFixed_of_act_gaugeFixed t p.2 (g⁻¹ * p.1) a1 (e ▸ h1) a2 (e ▸ h2)
  have e1 : p.2 = x := by rw [← e, tr.1]
  have e2 : Θ.extensionAction p.1 = Θ.extensionAction g := by
    have := htr _ tr
    rw [map_mul, map_inv, inv_mul_eq_one] at this
    exact this.symm
  rw [e1, e2]

theorem transportFromSlice_action (hv : 𝒢.IsAdmissible) (htr : ∀ g, 𝒢.ActsTrivially g → Θ.extensionAction g = 1) (hs : 𝒢.IsLocalSlice z₀ N ξ s)
    (f : ℝ × X → Λ) (t : ℝ) (x : X) (g : G) :
    transportFromSlice 𝒢 Θ z₀ N f t (𝒢.action t g x) = Θ.extensionAction g (transportFromSlice 𝒢 Θ z₀ N f t x) := by
  by_cases h : ∃ p : G × X, (t, p.2) ∈ N ∧ 𝒢.gaugeFixing z₀.1 z₀.2 (p.2 - z₀.2) = 0 ∧ 𝒢.action t p.1 p.2 = x
  · obtain ⟨p, a1, a2, rfl⟩ := h
    rw [← hv.act_mul, transportFromSlice_action_of_mem hv htr hs f _ a1 a2, transportFromSlice_action_of_mem hv htr hs f _ a1 a2, map_mul]
    rfl
  · rw [transportFromSlice, transportFromSlice, dif_neg h, dif_neg, map_zero]
    rintro ⟨p, a1, a2, a3⟩
    exact h ⟨(g⁻¹ * p.1, p.2), a1, a2, by rw [hv.act_mul, a3, action_inv_action hv]⟩

theorem mem_saturation_of_transportFromSlice_ne_zero (hv : 𝒢.IsAdmissible) (htr : ∀ g, 𝒢.ActsTrivially g → Θ.extensionAction g = 1) (hs : 𝒢.IsLocalSlice z₀ N ξ s)
    (f : ℝ × X → Λ) {z : ℝ × X} (hz : transportFromSlice 𝒢 Θ z₀ N f z.1 z.2 ≠ 0) :
    z ∈ saturation 𝒢 {w | f w ≠ 0 ∧ 𝒢.gaugeFixing z₀.1 z₀.2 (w.2 - z₀.2) = 0} := by
  obtain ⟨t, x⟩ := z
  by_cases h : ∃ p : G × X, (t, p.2) ∈ N ∧ 𝒢.gaugeFixing z₀.1 z₀.2 (p.2 - z₀.2) = 0 ∧ 𝒢.action t p.1 p.2 = x
  · obtain ⟨p, a1, a2, rfl⟩ := h
    simp only at hz
    rw [transportFromSlice_action_of_mem hv htr hs f _ a1 a2] at hz
    refine ⟨p.1⁻¹, ?_⟩
    simp only [action_inv_action hv]
    refine ⟨fun h0 => hz ?_, a2⟩
    rw [h0, map_zero]
  · exact absurd (dif_neg h) hz

theorem kernelOperator_transportFromSlice_eq_zero (hv : 𝒢.IsAdmissible) (htr : ∀ g, 𝒢.ActsTrivially g → Θ.extensionAction g = 1) (hs : 𝒢.IsLocalSlice z₀ N ξ s)
    (heq : ∀ t x g ξ, (t, x) ∈ Θ.domain → Θ.kernelOperator t (𝒢.action t g x) (Θ.extensionAction g ξ) = Θ.targetAction g (Θ.kernelOperator t x ξ))
    (hN : N ⊆ Θ.domain) {f : ℝ × X → Λ} (hf : ∀ t x, (t, x) ∈ N → Θ.kernelOperator t x (f (t, x)) = 0) (t : ℝ) (x : X) :
    Θ.kernelOperator t x (transportFromSlice 𝒢 Θ z₀ N f t x) = 0 := by
  by_cases h : ∃ p : G × X, (t, p.2) ∈ N ∧ 𝒢.gaugeFixing z₀.1 z₀.2 (p.2 - z₀.2) = 0 ∧ 𝒢.action t p.1 p.2 = x
  · obtain ⟨p, a1, a2, rfl⟩ := h
    rw [transportFromSlice_action_of_mem hv htr hs f _ a1 a2, heq _ _ _ _ (hN a1), hf _ _ a1, map_zero]
  · rw [transportFromSlice, dif_neg h, map_zero]

theorem transportFromSlice_eq_of_action_mem (hv : 𝒢.IsAdmissible) (htr : ∀ g, 𝒢.ActsTrivially g → Θ.extensionAction g = 1) (hs : 𝒢.IsLocalSlice z₀ N ξ s)
    (f : ℝ × X → Λ) (g : G) {z : ℝ × X} (hz : (z.1, 𝒢.action z.1 g z.2) ∈ N) :
    transportFromSlice 𝒢 Θ z₀ N f z.1 z.2 = (Θ.extensionAction g⁻¹ : Λ →L[ℝ] Λ)
      ((Θ.extensionAction (𝒢.expMap (ξ (z.1, 𝒢.action z.1 g z.2))) : Λ →L[ℝ] Λ) (f (z.1, s (z.1, 𝒢.action z.1 g z.2)))) := by
  obtain ⟨a1, a2, a3⟩ := hs.slice_decomposition _ hz
  have := transportFromSlice_action_of_mem hv htr hs f (g⁻¹ * 𝒢.expMap (ξ (z.1, 𝒢.action z.1 g z.2))) a1 a2
  simp only at this a3
  rw [hv.act_mul, a3, action_inv_action hv] at this
  rw [this, map_mul]
  rfl

theorem transportFromSlice_eventuallyEq_of_action_mem (hv : 𝒢.IsAdmissible) (htr : ∀ g, 𝒢.ActsTrivially g → Θ.extensionAction g = 1) (hs : 𝒢.IsLocalSlice z₀ N ξ s)
    (f : ℝ × X → Λ) (g : G) {z : ℝ × X} (hz : (z.1, 𝒢.action z.1 g z.2) ∈ N) :
    (fun z : ℝ × X => transportFromSlice 𝒢 Θ z₀ N f z.1 z.2) =ᶠ[𝓝 z] fun z =>
      (Θ.extensionAction g⁻¹ : Λ →L[ℝ] Λ) ((Θ.extensionAction (𝒢.expMap (ξ (z.1, 𝒢.action z.1 g z.2))) : Λ →L[ℝ] Λ)
        (f (z.1, s (z.1, 𝒢.action z.1 g z.2)))) := by
  filter_upwards [(hs.isOpen.preimage (contDiff_prodMk_action hv g).continuous).mem_nhds hz] with w hw
  exact transportFromSlice_eq_of_action_mem hv htr hs f g hw

theorem contDiffAt_transportFromSlice (hv : 𝒢.IsAdmissible) (hΛ : ContDiff ℝ ∞ fun η => (Θ.extensionAction (𝒢.expMap η) : Λ →L[ℝ] Λ))
    (htr : ∀ g, 𝒢.ActsTrivially g → Θ.extensionAction g = 1) (hs : 𝒢.IsLocalSlice z₀ N ξ s) {f : ℝ × X → Λ}
    (hf : ∀ w ∈ N, ContDiffAt ℝ ∞ f w) {z : ℝ × X} (hz : z ∈ saturation 𝒢 N) :
    ContDiffAt ℝ ∞ (fun z : ℝ × X => transportFromSlice 𝒢 Θ z₀ N f z.1 z.2) z := by
  obtain ⟨g, hg⟩ := hz
  have hm := (contDiff_prodMk_action hv g).contDiffAt (x := z)
  have p1 : ContDiffAt ℝ ∞ (fun z : ℝ × X => ((z.1, s (z.1, 𝒢.action z.1 g z.2)) : ℝ × X)) z :=
    contDiffAt_fst.prodMk ((hs.contDiffOn_slicePoint.contDiffAt (hs.isOpen.mem_nhds hg)).comp z hm)
  have p2 : ContDiffAt ℝ ∞ (fun z : ℝ × X => ξ (z.1, 𝒢.action z.1 g z.2)) z :=
    (hs.contDiffOn_generator.contDiffAt (hs.isOpen.mem_nhds hg)).comp z hm
  have p3 : ContDiffAt ℝ ∞ (fun z : ℝ × X => f (z.1, s (z.1, 𝒢.action z.1 g z.2))) z :=
    (hf _ (hs.slice_decomposition _ hg).1).comp z p1
  refine ContDiffAt.congr_of_eventuallyEq ?_ (transportFromSlice_eventuallyEq_of_action_mem hv htr hs f g hg)
  exact (Θ.extensionAction g⁻¹ : Λ →L[ℝ] Λ).contDiff.contDiffAt.comp z ((hΛ.contDiffAt.comp z p2).clm_apply p3)

end SliceTransport
end MonopoleEquations
