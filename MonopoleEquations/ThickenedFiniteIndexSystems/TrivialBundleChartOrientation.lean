import MonopoleEquations.ThickenedFiniteIndexSystems.TrivialBundleFiberDirections
open scoped Topology ContDiff
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace TrivialBundleCharts
open ParametrizedGaugeSystem

variable {X Y L L' G : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [NormedAddCommGroup L] [NormedSpace ℝ L]
  [CompleteSpace L] [NormedAddCommGroup L'] [NormedSpace ℝ L'] [CompleteSpace L'] [Group G]
  (𝒢 : ParametrizedGaugeSystem X Y L L' G)

theorem orientationSign_eq_one_or_neg_one {r : ℕ} (R : ℝ → X →L[ℝ] (Y × L') × RealCoordinateSpace r) (t : ℝ) (x : X) (v : RealCoordinateSpace r →L[ℝ] X) :
    𝒢.orientationSign R t x v = 1 ∨ 𝒢.orientationSign R t x v = -1 := by
  unfold ParametrizedGaugeSystem.orientationSign; split_ifs <;> simp

theorem isLiftedChart_inter {r : ℕ} {V : Set (ℝ × RealCoordinateSpace r)} {ψ : ℝ × RealCoordinateSpace r → X} (h : 𝒢.IsLiftedChart V ψ)
    {U : Set (ℝ × RealCoordinateSpace r)} (hU : IsOpen U) : 𝒢.IsLiftedChart (V ∩ U) ψ where
  isOpen := h.isOpen.inter hU
  contDiffOn := h.contDiffOn.mono inter_subset_left
  mem_zeroSet v hv := h.mem_zeroSet v hv.1
  injOn_toOrbitSpace := h.injOn_toOrbitSpace.mono inter_subset_left
  exists_isOpen_image_eq_inter O hO hOo := h.exists_isOpen_image_eq_inter O (hO.trans inter_subset_left) hOo
  isBasis_fibreDeriv v hv := h.isBasis_fibreDeriv v hv.1

theorem exists_isKernelBasisModOrbit_orientationSign_eq_one [Fact BasisSignWellDefined] (hV : 𝒢.IsAdmissible) {r : ℕ} (hr : 0 < r) {R : ℝ → X →L[ℝ] (Y × L') × RealCoordinateSpace r}
    (hR : 𝒢.InvariantOrientation r R) {z : ℝ × X} (hz : z ∈ 𝒢.zeroSet) (hs : Function.Surjective (𝒢.linearizedEquation z.1 z.2)) :
    ∃ v₀ : RealCoordinateSpace r →L[ℝ] X, 𝒢.IsKernelBasisModOrbit z.1 z.2 v₀ ∧ 𝒢.gaugeFixing z.1 z.2 ∘L v₀ = 0 ∧ 𝒢.orientationSign R z.1 z.2 v₀ = 1 := by
  have hS := (Fact.out : BasisSignWellDefined) X Y L L' G 𝒢 hV r R hR z.1 z.2 hz hs
  obtain ⟨v, hv⟩ := hS.1
  obtain ⟨e, he⟩ := hV.isInvertible_gaugeFixing_comp_infinitesimalAction z.1 z.2 hz.1
  set η : RealCoordinateSpace r →L[ℝ] L := -((e.symm : L' →L[ℝ] L) ∘L 𝒢.gaugeFixing z.1 z.2 ∘L v)
  have h1 := (hS.2 v hv).2.2.1 1 η (by
    rw [ContinuousLinearMap.det, ContinuousLinearMap.coe_one, map_one]; norm_num)
  set v₁ := v ∘L 1 + 𝒢.infinitesimalAction z.1 z.2 ∘L η
  have hδ : 𝒢.gaugeFixing z.1 z.2 ∘L v₁ = 0 := by
    have hee : 𝒢.gaugeFixing z.1 z.2 ∘L 𝒢.infinitesimalAction z.1 z.2 ∘L (e.symm : L' →L[ℝ] L) = ContinuousLinearMap.id ℝ L' := by
      rw [← ContinuousLinearMap.comp_assoc, ← he]; ext y; simp
    ext u
    have := congrArg (fun f => f (𝒢.gaugeFixing z.1 z.2 (v u))) hee
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearEquiv.coe_coe] at this
    simp [v₁, η, this]
  rcases orientationSign_eq_one_or_neg_one 𝒢 R z.1 z.2 v₁ with h | h
  · exact ⟨v₁, h1.1, hδ, h⟩
  · obtain ⟨A, hA⟩ := exists_det_neg hr
    have h2 := (hS.2 v₁ h1.1).2.2.1 A 0 hA.ne
    refine ⟨v₁ ∘L A + 𝒢.infinitesimalAction z.1 z.2 ∘L 0, h2.1, ?_, ?_⟩
    · rw [ContinuousLinearMap.comp_add, ← ContinuousLinearMap.comp_assoc, hδ]; simp
    · rw [h2.2, h, if_neg (not_lt.2 hA.le)]; norm_num

theorem continuousAt_fibreFderiv {r : ℕ} {V : Set (ℝ × RealCoordinateSpace r)} {ψ : ℝ × RealCoordinateSpace r → X} (hV : IsOpen V)
    (hψ : ContDiffOn ℝ ∞ ψ V) {p : ℝ × RealCoordinateSpace r} (hp : p ∈ V) : ContinuousAt (fibreFderiv ψ) p := by
  have hd : ∀ w ∈ V, fibreFderiv ψ w = fderiv ℝ ψ w ∘L ContinuousLinearMap.inr ℝ ℝ (RealCoordinateSpace r) := fun w hw =>
    fibreFderiv_eq_fderiv_comp_inr ψ w ((hψ.differentiableOn (by simp)).differentiableAt (hV.mem_nhds hw))
  have hc : ContinuousAt (fun w => fderiv ℝ ψ w ∘L ContinuousLinearMap.inr ℝ ℝ (RealCoordinateSpace r)) p :=
    ((hψ.continuousOn_fderiv_of_isOpen hV (by simp)).continuousAt (hV.mem_nhds hp)).clm_comp
      continuousAt_const
  exact hc.congr (Filter.eventually_of_mem (hV.mem_nhds hp) fun w hw => (hd w hw).symm)

theorem exists_isLiftedChart_orientationSign_eq_one [Fact BasisSignWellDefined] [Fact HasLiftedCharts] (hV : 𝒢.IsAdmissible) {r : ℕ} (hr : 0 < r)
    {R : ℝ → X →L[ℝ] (Y × L') × RealCoordinateSpace r} (hR : 𝒢.InvariantOrientation r R)
    (hsurj : ∀ z ∈ 𝒢.zeroSet, Function.Surjective (𝒢.linearizedEquation z.1 z.2)) {z : ℝ × X} (hz : z ∈ 𝒢.zeroSet) :
    ∃ (V : Set (ℝ × RealCoordinateSpace r)) (ψ : ℝ × RealCoordinateSpace r → X), 𝒢.IsLiftedChart V ψ ∧ (z.1, 0) ∈ V ∧ ψ (z.1, 0) = z.2 ∧
      ∀ v ∈ V, 𝒢.orientationSign R v.1 (ψ v) (fibreFderiv ψ v) = 1 := by
  obtain ⟨v₀, hb, hδ, hsg⟩ := exists_isKernelBasisModOrbit_orientationSign_eq_one 𝒢 hV hr hR hz (hsurj z hz)
  obtain ⟨V, ψ, hch, h0, hψ0, hDu0, -⟩ :=
    (Fact.out : HasLiftedCharts) X Y L L' G 𝒢 hV r z hz (hsurj z hz) v₀ hb hδ univ univ_mem
  have hS := (Fact.out : BasisSignWellDefined) X Y L L' G 𝒢 hV r R hR z.1 z.2 hz (hsurj z hz)
  have hev := (hS.2 v₀ hb).2.2.2.2
  set h : ℝ × RealCoordinateSpace r → (ℝ × X) × (RealCoordinateSpace r →L[ℝ] X) := fun v => ((v.1, ψ v), fibreFderiv ψ v) with hh
  have hc : ContinuousAt h (z.1, 0) := by
    have hψc : ContinuousAt ψ (z.1, 0) := hch.contDiffOn.continuousOn.continuousAt (hch.isOpen.mem_nhds h0)
    exact (continuousAt_fst.prodMk hψc).prodMk (continuousAt_fibreFderiv hch.isOpen hch.contDiffOn h0)
  have hh0 : h (z.1, 0) = ((z.1, z.2), v₀) := by simp [h, hψ0, hDu0]
  have ht : Tendsto h (𝓝 (z.1, 0)) (𝓝 ((z.1, z.2), v₀)) := by rw [← hh0]; exact hc.tendsto
  obtain ⟨U, hU, hUo, hU0⟩ := _root_.eventually_nhds_iff.1 (ht.eventually hev)
  refine ⟨V ∩ U, ψ, isLiftedChart_inter 𝒢 hch hUo, ⟨h0, hU0⟩, hψ0, fun v hv => ?_⟩
  exact (hU v hv.2 (hch.mem_zeroSet v hv.1) (hch.isBasis_fibreDeriv v hv.1)).2.trans hsg

theorem det_fibreFderiv_transition_pos [Fact BasisSignWellDefined] (hV : 𝒢.IsAdmissible) {r : ℕ} {R : ℝ → X →L[ℝ] (Y × L') × RealCoordinateSpace r}
    (hR : 𝒢.InvariantOrientation r R) (hsurj : ∀ z ∈ 𝒢.zeroSet, Function.Surjective (𝒢.linearizedEquation z.1 z.2))
    {V V' : Set (ℝ × RealCoordinateSpace r)} {ψ ψ' : ℝ × RealCoordinateSpace r → X} (hc : 𝒢.IsLiftedChart V ψ) (hc' : 𝒢.IsLiftedChart V' ψ')
    (hg : ∀ v ∈ V, 𝒢.orientationSign R v.1 (ψ v) (fibreFderiv ψ v) = 1) (hg' : ∀ v ∈ V', 𝒢.orientationSign R v.1 (ψ' v) (fibreFderiv ψ' v) = 1)
    (τ : ℝ × RealCoordinateSpace r → ℝ × RealCoordinateSpace r) (v : ℝ × RealCoordinateSpace r) (hv : v ∈ V)
    (h : τ v ∈ V' ∧ (τ v).1 = v.1 ∧ 𝒢.toOrbitSpace ((τ v).1, ψ' (τ v)) = 𝒢.toOrbitSpace (v.1, ψ v) ∧
      (fibreFderiv (fun w => (τ w).2) v).det ≠ 0 ∧
      ∃ (g₀ : G) (ξ ξ' : ℝ × RealCoordinateSpace r → L) (η : RealCoordinateSpace r →L[ℝ] L), ContDiffAt ℝ ∞ ξ v ∧ ContDiffAt ℝ ∞ ξ' v ∧
        ξ v = 0 ∧ ξ' v = 0 ∧
        (∀ᶠ w in 𝓝 v, ψ' (τ w) = 𝒢.action w.1 (𝒢.expMap (ξ' w) * (𝒢.expMap (ξ w))⁻¹ * g₀) (ψ w)) ∧
        fibreFderiv ψ' (τ v) ∘L fibreFderiv (fun w => (τ w).2) v =
          (𝒢.configurationAction g₀ : X →L[ℝ] X) ∘L fibreFderiv ψ v + 𝒢.infinitesimalAction v.1 (ψ' (τ v)) ∘L η) :
    0 < (fibreFderiv (fun w => (τ w).2) v).det := by
  obtain ⟨hτv, ht, -, hdet, g₀, ξ, ξ', η, -, -, hξ, hξ', hev, hD⟩ := h
  have hx' : ψ' (τ v) = 𝒢.action v.1 g₀ (ψ v) := by
    rw [hev.self_of_nhds, hξ, hξ', hV.exp_zero]; simp
  have hz := hc.mem_zeroSet v hv
  have hS := (Fact.out : BasisSignWellDefined) X Y L L' G 𝒢 hV r R hR v.1 (ψ v) hz (hsurj _ hz)
  have hgauge := ((hS.2 (fibreFderiv ψ v) (hc.isBasis_fibreDeriv v hv)).2.2.2.1 g₀).2
  have hz' : (v.1, 𝒢.action v.1 g₀ (ψ v)) ∈ 𝒢.zeroSet := by rw [← hx', ← ht]; exact hc'.mem_zeroSet _ hτv
  have hb' : 𝒢.IsKernelBasisModOrbit v.1 (𝒢.action v.1 g₀ (ψ v)) (fibreFderiv ψ' (τ v)) := by
    rw [← hx', ← ht]; exact hc'.isBasis_fibreDeriv _ hτv
  have hsg' : 𝒢.orientationSign R v.1 (𝒢.action v.1 g₀ (ψ v)) (fibreFderiv ψ' (τ v)) = 1 := by
    rw [← hx', ← ht]; exact hg' _ hτv
  have hS' := (Fact.out : BasisSignWellDefined) X Y L L' G 𝒢 hV r R hR v.1 _ hz' (hsurj _ hz')
  have hcb := ((hS'.2 _ hb').2.2.1 (fibreFderiv (fun w => (τ w).2) v) (-η) hdet).2
  have heq : fibreFderiv ψ' (τ v) ∘L fibreFderiv (fun w => (τ w).2) v + 𝒢.infinitesimalAction v.1 (𝒢.action v.1 g₀ (ψ v)) ∘L (-η) =
      (𝒢.configurationAction g₀ : X →L[ℝ] X) ∘L fibreFderiv ψ v := by
    rw [hD, hx', ContinuousLinearMap.comp_neg]; abel
  rw [heq, hgauge, hg v hv, hsg', one_mul] at hcb
  by_contra hneg
  rw [if_neg hneg] at hcb
  norm_num at hcb

end TrivialBundleCharts
end MonopoleEquations
