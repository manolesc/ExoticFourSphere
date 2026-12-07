import MonopoleEquations.ThickenedFiniteIndexSystems.ParametrizedGaugeSystem
open scoped Topology ContDiff
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace LocalSliceExistence

theorem isOpen_setOf_isInvertible {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] : IsOpen {T : E →L[ℝ] F | T.IsInvertible} :=
  ContinuousLinearEquiv.isOpen

theorem exists_openPartialHomeomorph_contDiffOn_symm {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) (hf : ContDiff ℝ ∞ f) (a : E)
    (ha : (fderiv ℝ f a).IsInvertible) :
    ∃ Φ : OpenPartialHomeomorph E F, (Φ : E → F) = f ∧ a ∈ Φ.source ∧
      ContDiffOn ℝ ∞ Φ.symm Φ.target := by
  have hd : Differentiable ℝ f := hf.differentiable (by simp)
  have hU : IsOpen {x | (fderiv ℝ f x).IsInvertible} :=
    isOpen_setOf_isInvertible.preimage (hf.continuous_fderiv (by simp))
  obtain ⟨e, he⟩ := ha
  have h1 : HasFDerivAt f (e : E →L[ℝ] F) a := he ▸ (hd a).hasFDerivAt
  let Φ₀ := hf.contDiffAt.toOpenPartialHomeomorph f h1 (by simp)
  refine ⟨Φ₀.restrOpen _ hU, rfl, ⟨hf.contDiffAt.mem_toOpenPartialHomeomorph_source h1 _, ⟨e, he⟩⟩, ?_⟩
  intro y hy
  have hs := (Φ₀.restrOpen _ hU).map_target hy
  obtain ⟨e', he'⟩ := hs.2
  refine ((Φ₀.restrOpen _ hU).contDiffAt_symm (f₀' := e') hy ?_ hf.contDiffAt).contDiffWithinAt
  rw [he']
  exact (hd _).hasFDerivAt

variable {X Y L L' G : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup L] [NormedSpace ℝ L] [CompleteSpace L]
  [NormedAddCommGroup L'] [NormedSpace ℝ L'] [CompleteSpace L'] [Group G] {𝒢 : ParametrizedGaugeSystem X Y L L' G}

theorem action_expMap_zero (h : 𝒢.IsAdmissible) (t : ℝ) (x : X) : 𝒢.action t (𝒢.expMap 0) x = x := by rw [h.exp_zero, h.act_one]

theorem continuous_action (h : 𝒢.IsAdmissible) (g : G) : Continuous fun z : ℝ × X => 𝒢.action z.1 g z.2 := by
  have : (fun z : ℝ × X => 𝒢.action z.1 g z.2) = fun z => 𝒢.action z.1 g 0 + 𝒢.configurationAction g z.2 := by
    funext z
    have := h.act_sub_act z.1 g z.2 0
    rw [sub_zero] at this
    rw [← this]; abel
  rw [this]
  exact ((h.contDiff_act_zero g).continuous.comp continuous_fst).add ((𝒢.configurationAction g).continuous.comp continuous_snd)

theorem infinitesimalAction_eq_fderiv_comp_inl (h : 𝒢.IsAdmissible) (t : ℝ) (x : X) :
    𝒢.infinitesimalAction t x = (fderiv ℝ (fun z : L × ℝ × X => 𝒢.action z.2.1 (𝒢.expMap z.1) z.2.2) (0, t, x)) ∘L
      ContinuousLinearMap.inl ℝ L (ℝ × X) := by
  have h1 := (h.contDiff_act_exp.differentiable (by simp) (0, t, x)).hasFDerivAt
  have h2 := h1.comp (0 : L) (hasFDerivAt_prodMk_left (𝕜 := ℝ) (0 : L) (t, x))
  exact h2.fderiv

theorem continuous_infinitesimalAction (h : 𝒢.IsAdmissible) : Continuous fun z : ℝ × X => 𝒢.infinitesimalAction z.1 z.2 := by
  simp only [infinitesimalAction_eq_fderiv_comp_inl h]
  have := h.contDiff_act_exp.continuous_fderiv (by simp)
  exact (this.comp (continuous_const.prodMk continuous_id)).clm_comp continuous_const

theorem fderiv_action_expMap_apply (h : 𝒢.IsAdmissible) (t : ℝ) (x : X) (v : L × ℝ × X) :
    fderiv ℝ (fun z : L × ℝ × X => 𝒢.action z.2.1 (𝒢.expMap z.1) z.2.2) (0, t, x) v
      = 𝒢.infinitesimalAction t x v.1 + v.2.2 := by
  have h1 := (h.contDiff_act_exp.differentiable (by simp) (0, t, x)).hasFDerivAt
  have h2 := h1.comp (t, x) (hasFDerivAt_prodMk_right (0 : L) (t, x))
  have h3 : ((fun z : L × ℝ × X => 𝒢.action z.2.1 (𝒢.expMap z.1) z.2.2) ∘ fun y : ℝ × X => ((0 : L), y))
      = Prod.snd := by
    funext y; exact action_expMap_zero h _ _
  rw [h3] at h2
  have h4 := congrArg (fun T : (ℝ × X) →L[ℝ] X => T v.2) (h2.unique hasFDerivAt_snd)
  have hv : v = (v.1, 0) + (0, v.2) := by simp
  rw [infinitesimalAction_eq_fderiv_comp_inl h]
  conv_lhs => rw [hv, map_add]
  congr 1

def sliceMap (𝒢 : ParametrizedGaugeSystem X Y L L' G) (z₀ : ℝ × X) (z : L × ℝ × X) : (ℝ × X) × L' :=
  ((z.2.1, 𝒢.action z.2.1 (𝒢.expMap z.1) z.2.2), 𝒢.gaugeFixing z₀.1 z₀.2 (z.2.2 - z₀.2))

theorem exists_openPartialHomeomorph_sliceMap (h : 𝒢.IsAdmissible) (z₀ : ℝ × X) (hz : z₀ ∈ 𝒢.domain) :
    ∃ Φ : OpenPartialHomeomorph (L × ℝ × X) ((ℝ × X) × L'), (Φ : _ → _) = sliceMap 𝒢 z₀ ∧
      (0, z₀) ∈ Φ.source ∧ ContDiffOn ℝ ∞ Φ.symm Φ.target := by
  obtain ⟨t, x⟩ := z₀
  have hs : ContDiff ℝ ∞ (sliceMap 𝒢 (t, x)) := by
    refine ((contDiff_fst.comp contDiff_snd).prodMk h.contDiff_act_exp).prodMk ?_
    exact (𝒢.gaugeFixing t x).contDiff.comp ((contDiff_snd.comp contDiff_snd).sub contDiff_const)
  refine exists_openPartialHomeomorph_contDiffOn_symm _ hs _ ?_
  have h1 := (h.contDiff_act_exp.differentiable (by simp) (0, t, x)).hasFDerivAt
  have ha : HasFDerivAt (fun z : L × ℝ × X => z.2.1)
      ((ContinuousLinearMap.fst ℝ ℝ X) ∘L ContinuousLinearMap.snd ℝ L (ℝ × X)) (0, t, x) :=
    ((ContinuousLinearMap.fst ℝ ℝ X) ∘L ContinuousLinearMap.snd ℝ L (ℝ × X)).hasFDerivAt
  have hb : HasFDerivAt (fun z : L × ℝ × X => z.2.2)
      ((ContinuousLinearMap.snd ℝ ℝ X) ∘L ContinuousLinearMap.snd ℝ L (ℝ × X)) (0, t, x) :=
    ((ContinuousLinearMap.snd ℝ ℝ X) ∘L ContinuousLinearMap.snd ℝ L (ℝ × X)).hasFDerivAt
  have hc := (ha.prodMk h1).prodMk ((𝒢.gaugeFixing t x).hasFDerivAt.comp _ (hb.sub_const x))
  have hD : ∀ v, fderiv ℝ (sliceMap 𝒢 (t, x)) (0, t, x) v
      = ((v.2.1, 𝒢.infinitesimalAction t x v.1 + v.2.2), 𝒢.gaugeFixing t x v.2.2) := by
    intro v
    have : fderiv ℝ (sliceMap 𝒢 (t, x)) (0, t, x) = _ := hc.fderiv
    rw [this, ← fderiv_action_expMap_apply h]
    rfl
  have hl := h.isInvertible_gaugeFixing_comp_infinitesimalAction t x hz
  refine ⟨ContinuousLinearEquiv.ofBijective _ ?_ ?_, rfl⟩
  · rw [LinearMap.ker_eq_bot']
    rintro ⟨a, b, c⟩ hv
    have hv' := hD (a, b, c)
    rw [ContinuousLinearMap.coe_coe] at hv
    rw [hv] at hv'
    simp only [Prod.ext_iff, Prod.fst_zero, Prod.snd_zero] at hv'
    obtain ⟨⟨e1, e2⟩, e3⟩ := hv'
    have e4 : a = 0 := by
      apply hl.injective
      have := congrArg (𝒢.gaugeFixing t x) e2
      rw [map_add, ← e3, map_zero, add_zero] at this
      simp [← this]
    subst e4
    simp only [map_zero, zero_add] at e2
    simp [← e1, ← e2]
  · rw [LinearMap.range_eq_top]
    rintro ⟨⟨τ, v⟩, l⟩
    obtain ⟨a, ha⟩ := hl.surjective (𝒢.gaugeFixing t x v - l)
    refine ⟨(a, τ, v - 𝒢.infinitesimalAction t x a), ?_⟩
    rw [ContinuousLinearMap.coe_coe, hD]
    rw [ContinuousLinearMap.comp_apply] at ha
    simp [ha]

theorem eventually_isInvertible_segment_gaugeFixing_comp_infinitesimalAction (h : 𝒢.IsAdmissible) (z₀ : ℝ × X) (hz : z₀ ∈ 𝒢.domain) :
    ∀ᶠ z in 𝓝 z₀, ∀ θ ∈ Icc (0 : ℝ) 1,
      (((1 - θ) • 𝒢.gaugeFixing z₀.1 z₀.2 + θ • 𝒢.gaugeFixing z.1 z.2) ∘L 𝒢.infinitesimalAction z.1 z.2).IsInvertible := by
  refine isCompact_Icc.eventually_forall_of_forall_eventually fun θ _ => ?_
  have hδ : ContinuousAt (fun z : ℝ × X => 𝒢.gaugeFixing z.1 z.2) z₀ :=
    h.continuousOn_gaugeFixing.continuousAt (h.isOpen_domain.mem_nhds hz)
  have hc : ContinuousAt (fun w : (ℝ × X) × ℝ =>
      ((1 - w.2) • 𝒢.gaugeFixing z₀.1 z₀.2 + w.2 • 𝒢.gaugeFixing w.1.1 w.1.2) ∘L 𝒢.infinitesimalAction w.1.1 w.1.2) (z₀, θ) := by
    refine ContinuousAt.clm_comp (ContinuousAt.add ?_ ?_)
      ((continuous_infinitesimalAction h).comp continuous_fst).continuousAt
    · exact ((continuous_const.sub continuous_snd).smul continuous_const).continuousAt
    · have h2 := ContinuousAt.comp (f := Prod.fst) (x := (z₀, θ)) hδ continuousAt_fst
      exact continuousAt_snd.smul h2
  refine hc.preimage_mem_nhds (isOpen_setOf_isInvertible.mem_nhds ?_)
  have : (1 - θ) • 𝒢.gaugeFixing z₀.1 z₀.2 + θ • 𝒢.gaugeFixing z₀.1 z₀.2 = 𝒢.gaugeFixing z₀.1 z₀.2 := by
    rw [← add_smul]; simp
  show ContinuousLinearMap.IsInvertible _
  simp only [this]
  exact h.isInvertible_gaugeFixing_comp_infinitesimalAction _ _ hz

end LocalSliceExistence
end MonopoleEquations
