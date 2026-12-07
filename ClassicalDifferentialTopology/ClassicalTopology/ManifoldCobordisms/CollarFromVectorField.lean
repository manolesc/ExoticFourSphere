import ClassicalDifferentialTopology.ClassicalTopology.ManifoldCobordisms.SmoothBoundaryCollar

open scoped Topology Manifold ContDiff NNReal
open Set Function Filter Metric
open ClassicalDifferentialTopology.ClassicalTopology.ManifoldTriad

noncomputable section

namespace ClassicalDifferentialTopology.ClassicalTopology.ManifoldBoundaryCollar

variable {n : ℕ} {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace (n + 1)) W]
  [IsManifold (𝓡∂ (n + 1)) ∞ W] [T2Space W] [CompactSpace W]

variable (n) in
structure CollarFieldData (S : Set W) (β : W → ℝ) (Y : (x : W) → TangentSpace (𝓡∂ (n + 1)) x) : Prop where
  subset_boundary : S ⊆ (𝓡∂ (n + 1)).boundary W
  isOpen_in_boundary : ∀ z ∈ S, ∃ U ∈ 𝓝 z, U ∩ (𝓡∂ (n + 1)).boundary W ⊆ S
  contMDiff_height : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ, ℝ) ∞ β
  contMDiff_vectorField : ContMDiff (𝓡∂ (n + 1)) (𝓡∂ (n + 1)).tangent ∞
    (fun x => (⟨x, Y x⟩ : TangentBundle (𝓡∂ (n + 1)) W))
  height_eq_zero_iff : ∀ x, β x = 0 ↔ x ∈ S
  height_nonneg : ∀ x, 0 ≤ β x
  normalCoord_pos : ∀ z ∈ S, 0 < normalCoord (n := n) (Y z)
  directionalDeriv_eq_one : ∀ᶠ x in 𝓝ˢ S, directionalDeriv (n := n) β x (Y x) = 1

namespace CollarFieldData

variable {S : Set W} {β : W → ℝ} {Y : (x : W) → TangentSpace (𝓡∂ (n + 1)) x}

omit [T2Space W] [CompactSpace W] in
lemma height_pos_iff_not_mem (D : CollarFieldData n S β Y) (x : W) : 0 < β x ↔ x ∉ S := by
  rw [← D.height_eq_zero_iff x]
  exact ⟨fun h h0 => h.ne' h0, fun h => lt_of_le_of_ne (D.height_nonneg x) (Ne.symm h)⟩

omit [T2Space W] [CompactSpace W] in
lemma isClosed (D : CollarFieldData n S β Y) : IsClosed S := by
  have : S = β ⁻¹' {0} := Set.ext fun x => (D.height_eq_zero_iff x).symm
  rw [this]
  exact isClosed_singleton.preimage D.contMDiff_height.continuous

omit [T2Space W] in
lemma isCompact (D : CollarFieldData n S β Y) : IsCompact S := D.isClosed.isCompact

omit [IsManifold (𝓡∂ (n + 1)) ∞ W] [T2Space W] [CompactSpace W] in
lemma extChartAt_mem_halfSpace (p : W) {w : W} (hw : w ∈ (extChartAt (𝓡∂ (n + 1)) p).source) :
    extChartAt (𝓡∂ (n + 1)) p w ∈ halfSpace (n + 1) := by
  rw [halfSpace_eq_range]
  exact extChartAt_target_subset_range p ((extChartAt (𝓡∂ (n + 1)) p).map_source hw)

omit [CompactSpace W] in
theorem eqOn_of_forward_integral_curves (D : CollarFieldData n S β Y) {γ₁ γ₂ : ℝ → W} {δ : ℝ}
    (h₁c : ContinuousOn γ₁ (Icc 0 δ)) (h₂c : ContinuousOn γ₂ (Icc 0 δ)) (h0 : γ₁ 0 = γ₂ 0)
    (h₁d : ∀ t ∈ Ioo 0 δ, HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡∂ (n + 1)) γ₁ t ((1 : ℝ →L[ℝ] ℝ).smulRight (Y (γ₁ t))))
    (h₂d : ∀ t ∈ Ioo 0 δ, HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡∂ (n + 1)) γ₂ t ((1 : ℝ →L[ℝ] ℝ).smulRight (Y (γ₂ t))))
    (h₁i : ∀ t ∈ Ioo 0 δ, γ₁ t ∈ (𝓡∂ (n + 1)).interior W)
    (h₂i : ∀ t ∈ Ioo 0 δ, γ₂ t ∈ (𝓡∂ (n + 1)).interior W) :
    EqOn γ₁ γ₂ (Icc 0 δ) := by
  rcases lt_trichotomy δ 0 with hδ | rfl | hδ
  · intro t ht; exact absurd (ht.1.trans ht.2) (not_le.2 hδ)
  · intro t ht
    have : t = 0 := le_antisymm ht.2 ht.1
    subst this; exact h0
  have hY := D.contMDiff_vectorField
  obtain ⟨U, hUo, hxU, hUH, hcd⟩ := exists_isOpen_contDiffOn_vectorFieldInChart hY (γ₁ 0)
  obtain ⟨a, ha, haU, K, hK⟩ :=
    exists_dist_le_mul_dist_of_contDiffOn hUo hxU (extChartAt_self_mem_halfSpace (γ₁ 0)) hcd
  set V : Set W := (extChartAt (𝓡∂ (n + 1)) (γ₁ 0)).source ∩
    extChartAt (𝓡∂ (n + 1)) (γ₁ 0) ⁻¹' ball (extChartAt (𝓡∂ (n + 1)) (γ₁ 0) (γ₁ 0)) a
  have hVo : IsOpen V := isOpen_extChartAt_preimage' (γ₁ 0) isOpen_ball
  have hxV : γ₁ 0 ∈ V := ⟨mem_extChartAt_source (γ₁ 0), mem_ball_self ha⟩
  have hV₁ : γ₁ ⁻¹' V ∈ 𝓝[Icc 0 δ] 0 := h₁c 0 ⟨le_rfl, hδ.le⟩ (hVo.mem_nhds hxV)
  have hV₂ : γ₂ ⁻¹' V ∈ 𝓝[Icc 0 δ] 0 :=
    h₂c 0 ⟨le_rfl, hδ.le⟩ (hVo.mem_nhds (show γ₂ 0 ∈ V by rw [← h0]; exact hxV))
  have hpre : γ₁ ⁻¹' V ∩ γ₂ ⁻¹' V ∈ 𝓝[≥] (0 : ℝ) := by
    rw [← nhdsWithin_Icc_eq_nhdsGE hδ]; exact inter_mem hV₁ hV₂
  obtain ⟨u, hu, huV⟩ := mem_nhdsGE_iff_exists_Ico_subset.1 hpre
  set δ₁ : ℝ := min (u / 2) (δ / 2) with hδ₁
  have hδ₁pos : 0 < δ₁ := lt_min (by linarith [mem_Ioi.1 hu]) (by linarith)
  have hδ₁δ : δ₁ < δ := (min_le_right _ _).trans_lt (by linarith)
  have hmemV : ∀ t ∈ Icc 0 δ₁, γ₁ t ∈ V ∧ γ₂ t ∈ V := fun t ht =>
    huV ⟨ht.1, (ht.2.trans (min_le_left _ _)).trans_lt (by linarith [mem_Ioi.1 hu])⟩
  have hsub : Icc 0 δ₁ ⊆ Icc 0 δ := Icc_subset_Icc_right hδ₁δ.le
  have key : EqOn (extChartAt (𝓡∂ (n + 1)) (γ₁ 0) ∘ γ₁) (extChartAt (𝓡∂ (n + 1)) (γ₁ 0) ∘ γ₂)
      (Icc 0 δ₁) := by
    refine eqOn_of_forall_Ioo_hasDerivAt hK ?_ ?_
      (congrArg (extChartAt (𝓡∂ (n + 1)) (γ₁ 0)) h0) ?_ ?_ ?_ ?_
    · exact (continuousOn_extChartAt _).comp (h₁c.mono hsub) fun t ht => (hmemV t ht).1.1
    · exact (continuousOn_extChartAt _).comp (h₂c.mono hsub) fun t ht => (hmemV t ht).2.1
    · intro t ht
      exact hasDerivAt_extChartAt_comp_of_hasMFDerivAt (h₁d t ⟨ht.1, ht.2.trans hδ₁δ⟩)
        (by rw [← extChartAt_source (I := 𝓡∂ (n + 1))]; exact (hmemV t (Ioo_subset_Icc_self ht)).1.1)
    · intro t ht
      exact hasDerivAt_extChartAt_comp_of_hasMFDerivAt (h₂d t ⟨ht.1, ht.2.trans hδ₁δ⟩)
        (by rw [← extChartAt_source (I := 𝓡∂ (n + 1))]; exact (hmemV t (Ioo_subset_Icc_self ht)).2.1)
    · intro t ht
      obtain ⟨hs, hb⟩ := (hmemV t (Ioo_subset_Icc_self ht)).1
      exact ⟨ball_subset_closedBall hb, extChartAt_mem_halfSpace _ hs⟩
    · intro t ht
      obtain ⟨hs, hb⟩ := (hmemV t (Ioo_subset_Icc_self ht)).2
      exact ⟨ball_subset_closedBall hb, extChartAt_mem_halfSpace _ hs⟩
  have key' : EqOn γ₁ γ₂ (Icc 0 δ₁) := fun t ht =>
    (extChartAt (𝓡∂ (n + 1)) (γ₁ 0)).injOn (hmemV t ht).1.1 (hmemV t ht).2.1 (key ht)
  have ht₀ : δ₁ / 2 ∈ Ioo 0 δ := ⟨by linarith, by linarith⟩
  have hIoo : EqOn γ₁ γ₂ (Ioo 0 δ) :=
    isMIntegralCurveOn_Ioo_eqOn_of_contMDiff ht₀ (fun t ht => h₁i t ht)
      (hY.of_le (by exact_mod_cast le_top)) (fun t ht => (h₁d t ht).hasMFDerivWithinAt)
      (fun t ht => (h₂d t ht).hasMFDerivWithinAt) (key' ⟨by linarith, by linarith⟩)
  exact hIoo.of_subset_closure h₁c h₂c Ioo_subset_Icc_self (by rw [closure_Ioo hδ.ne])

structure LocalCollar (D : CollarFieldData n S β Y) (z : W) where
  flowDomain : Set W
  sweptSet : Set W
  time : ℝ
  flow : W → ℝ → W
  isOpen_flowDomain : IsOpen flowDomain
  isOpen_sweptSet : IsOpen sweptSet
  center_mem_nbhd : z ∈ sweptSet
  nbhd_subset_domain : sweptSet ⊆ flowDomain
  width_pos : 0 < time
  flow_zero : ∀ w ∈ flowDomain, flow w 0 = w
  continuousOn_flow : ContinuousOn (fun p : W × ℝ => flow p.1 p.2) (flowDomain ×ˢ Icc 0 time)
  flow_mem_interior : ∀ w ∈ flowDomain, ∀ t ∈ Ioc 0 time, flow w t ∈ (𝓡∂ (n + 1)).interior W
  hasMFDerivAt_flow : ∀ w ∈ flowDomain, ∀ t ∈ Ioo 0 time,
    HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡∂ (n + 1)) (flow w) t ((1 : ℝ →L[ℝ] ℝ).smulRight (Y (flow w t)))
  height_flow_eq : ∀ w ∈ flowDomain, ∀ t ∈ Icc 0 time, β (flow w t) = β w + t
  exists_flow_eq_of_height_le : ∀ w ∈ sweptSet, 0 < β w → β w ≤ time → ∃ x ∈ flowDomain, x ∈ S ∧ flow x (β w) = w

omit [T2Space W] [CompactSpace W] in
lemma height_eq_add_of_integral_curve (D : CollarFieldData n S β Y) {γ : ℝ → W} {a b : ℝ} (hab : a ≤ b)
    (hγc : ContinuousOn γ (Icc a b))
    (hγd : ∀ t ∈ Ioo a b, HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡∂ (n + 1)) γ t ((1 : ℝ →L[ℝ] ℝ).smulRight (Y (γ t))))
    (hN : ∀ t ∈ Ioo a b, directionalDeriv (n := n) β (γ t) (Y (γ t)) = 1) : β (γ b) = β (γ a) + (b - a) := by
  refine eq_add_sub_of_hasDerivAt_one (g := β ∘ γ) hab
    (D.contMDiff_height.continuous.comp_continuousOn hγc) fun t ht => ?_
  have := hasDerivAt_comp_directionalDeriv_of_hasMFDerivAt
    (D.contMDiff_height.mdifferentiableAt (by simp))
    (hγd t ht)
  rwa [hN t ht] at this

omit [T2Space W] [CompactSpace W] in
theorem exists_localCollar (D : CollarFieldData n S β Y) {z : W} (hz : z ∈ S) :
    Nonempty (LocalCollar D z) := by
  have hY := D.contMDiff_vectorField
  set e := extChartAt (𝓡∂ (n + 1)) z with he
  set F := vectorFieldInChart z Y with hF
  have hx₀ : e z ∈ halfSpace (n + 1) := extChartAt_self_mem_halfSpace z
  obtain ⟨U₁, hU₁o, hzU₁, hU₁H, hcd⟩ := exists_isOpen_contDiffOn_vectorFieldInChart hY z
  obtain ⟨U₂, hU₂o, hzU₂, hU₂t, c, hc, hcF⟩ :=
    exists_isOpen_vectorFieldInChart_apply_zero_ge hY (D.normalCoord_pos z hz)
  have hN : {x : W | directionalDeriv (n := n) β x (Y x) = 1} ∈ 𝓝 z :=
    mem_nhdsSet_iff_forall.1 (D.directionalDeriv_eq_one) z hz
  have hN' : e.symm ⁻¹' {x : W | directionalDeriv (n := n) β x (Y x) = 1} ∈ 𝓝 (e z) := by
    refine (continuousAt_extChartAt_symm z).preimage_mem_nhds ?_
    rwa [extChartAt_to_inv]
  obtain ⟨ρ, hρ, hρN⟩ := Metric.mem_nhds_iff.1 hN'
  obtain ⟨US, hUS, hUSS⟩ := D.isOpen_in_boundary z hz
  have hUS' : e.symm ⁻¹' US ∈ 𝓝 (e z) := by
    refine (continuousAt_extChartAt_symm z).preimage_mem_nhds ?_
    rwa [extChartAt_to_inv]
  obtain ⟨ρS, hρS, hρSU⟩ := Metric.mem_nhds_iff.1 hUS'
  set U : Set (EuclideanSpace ℝ (Fin (n + 1))) := U₁ ∩ U₂ ∩ (ball (e z) ρ ∩ ball (e z) ρS) with hU
  have hUo : IsOpen U := (hU₁o.inter hU₂o).inter (isOpen_ball.inter isOpen_ball)
  have hzU : e z ∈ U := ⟨⟨hzU₁, hzU₂⟩, ⟨mem_ball_self hρ, mem_ball_self hρS⟩⟩
  obtain ⟨a, ha, haU, K, hK⟩ := exists_dist_le_mul_dist_of_contDiffOn hUo hzU hx₀
    (hcd.mono (inter_subset_inter_left _ fun y hy => hy.1.1))
  have hSa : ∀ y ∈ closedBall (e z) (a : ℝ), e.symm y ∈ (𝓡∂ (n + 1)).boundary W → e.symm y ∈ S :=
    fun y hy hb => hUSS ⟨hρSU (haU hy).2.2, hb⟩
  have htarget : closedBall (e z) a ∩ halfSpace (n + 1) ⊆ e.target := fun y hy =>
    hU₁H ▸ ⟨(haU hy.1).1.1, hy.2⟩
  have hcF' : ∀ y ∈ closedBall (e z) (a : ℝ) ∩ halfSpace (n + 1), c ≤ F y 0 := fun y hy =>
    hcF y ⟨(haU hy.1).1.2, hy.2⟩
  have hNa : ∀ y ∈ closedBall (e z) (a : ℝ), directionalDeriv (n := n) β (e.symm y) (Y (e.symm y)) = 1 :=
    fun y hy => hρN (haU hy).2.1
  have hin : ∀ y ∈ closedBall (e z) (a : ℝ), y 0 = 0 → 0 ≤ F y 0 := fun y hy hy0 =>
    hc.le.trans (hcF' y ⟨hy, by rw [mem_halfSpace, hy0]⟩)
  obtain ⟨εf, hεf, Φ, hΦc, hΦ⟩ := exists_oneSidedLocalFlow hx₀ ha hK hin
  obtain ⟨εb, hεb, α, hαc, hα⟩ := exists_twoSidedLocalFlow_comp_halfSpaceRetraction hx₀ ha hK
  set ε : ℝ := min εf (εb / 2) with hε
  have hεpos : 0 < ε := lt_min hεf (by linarith)
  have hεf' : ε ≤ εf := min_le_left _ _
  have hεb' : ε ≤ εb / 2 := min_le_right _ _
  set V : Set W := e.source ∩ e ⁻¹' ball (e z) (a / 2) with hV
  set O : Set W := e.source ∩ e ⁻¹' ball (e z) (a / 8) with hO
  set φ : W → ℝ → W := fun w t => e.symm (Φ (e w, t)) with hφ
  have hVo : IsOpen V := isOpen_extChartAt_preimage' z isOpen_ball
  have hOo : IsOpen O := isOpen_extChartAt_preimage' z isOpen_ball
  have hVin : ∀ w ∈ V, e w ∈ closedBall (e z) (a / 2 : ℝ) ∩ halfSpace (n + 1) := fun w hw =>
    ⟨ball_subset_closedBall hw.2, extChartAt_mem_halfSpace z hw.1⟩
  have hΦV : ∀ w ∈ V, Φ (e w, 0) = e w ∧
      (∀ t ∈ Icc 0 εf, Φ (e w, t) ∈ closedBall (e z) (a : ℝ) ∩ halfSpace (n + 1)) ∧
      (∀ t ∈ Icc 0 εf, HasDerivWithinAt (fun s => Φ (e w, s)) (F (Φ (e w, t))) (Icc 0 εf) t) ∧
      ∀ t ∈ Icc 0 εf, (e w) 0 + c * t ≤ Φ (e w, t) 0 := fun w hw => by
    obtain ⟨h0, hm, hd, hc'⟩ := hΦ (e w) (hVin w hw)
    exact ⟨h0, hm, hd, hc' c hcF'⟩
  have hφint : ∀ w ∈ V, ∀ t ∈ Ioc 0 ε, φ w t ∈ (𝓡∂ (n + 1)).interior W := by
    intro w hw t ht
    obtain ⟨-, hm, -, hc'⟩ := hΦV w hw
    have htf : t ∈ Icc 0 εf := ⟨ht.1.le, ht.2.trans hεf'⟩
    have hpos : 0 < Φ (e w, t) 0 := by
      have h1 := hc' t htf
      have h2 : 0 ≤ (e w) 0 := extChartAt_apply_zero_nonneg z w
      have h3 : 0 < c * t := mul_pos hc ht.1
      linarith
    have hyt : Φ (e w, t) ∈ e.target := htarget (hm t htf)
    have hsrc : e.symm (Φ (e w, t)) ∈ (chartAt (EuclideanHalfSpace (n + 1)) z).source := by
      rw [← extChartAt_source (I := 𝓡∂ (n + 1))]; exact e.map_target hyt
    have := (extChartAt_apply_zero_pos_iff (p := z) hsrc).1
    rw [e.right_inv hyt] at this
    exact this hpos
  have hφd : ∀ w ∈ V, ∀ t ∈ Ioo 0 ε,
      HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡∂ (n + 1)) (φ w) t ((1 : ℝ →L[ℝ] ℝ).smulRight (Y (φ w t))) := by
    intro w hw t ht
    obtain ⟨-, hm, hd, hc'⟩ := hΦV w hw
    have htf : t ∈ Icc 0 εf := ⟨ht.1.le, ht.2.le.trans hεf'⟩
    have hderiv : HasDerivAt (fun s => Φ (e w, s)) (F (Φ (e w, t))) t :=
      (hd t htf).hasDerivAt (Icc_mem_nhds ht.1 (ht.2.trans_le hεf'))
    have hpos : 0 < Φ (e w, t) 0 := by
      have h1 := hc' t htf
      have h2 : 0 ≤ (e w) 0 := extChartAt_apply_zero_nonneg z w
      have h3 : 0 < c * t := mul_pos hc ht.1
      linarith
    have hmem : Φ (e w, t) ∈ interior e.target :=
      mem_interior_extChartAt_target (htarget (hm t htf)) hpos
    exact ClassicalDifferentialTopology.ClassicalTopology.VectorFieldFlow.hasMFDerivAt_extChartAt_symm_comp (X := Y) (x₀ := z) hderiv hmem
  have hφc : ContinuousOn (fun p : W × ℝ => φ p.1 p.2) (V ×ˢ Icc 0 ε) := by
    have h1 : ContinuousOn (fun p : W × ℝ => ((e p.1, p.2) : EuclideanSpace ℝ (Fin (n + 1)) × ℝ))
        (V ×ˢ Icc 0 ε) :=
      ((continuousOn_extChartAt z).comp continuousOn_fst fun p hp => hp.1.1).prodMk continuousOn_snd
    refine (continuousOn_extChartAt_symm z).comp (hΦc.comp h1 fun p hp => ?_) fun p hp => ?_
    · exact ⟨hVin p.1 hp.1, ⟨hp.2.1, hp.2.2.trans hεf'⟩⟩
    · exact htarget ((hΦV p.1 hp.1).2.1 p.2 ⟨hp.2.1, hp.2.2.trans hεf'⟩)
  have hφ0 : ∀ w ∈ V, φ w 0 = w := fun w hw => by
    simp only [hφ, (hΦV w hw).1]; exact e.left_inv hw.1
  have hφβ : ∀ w ∈ V, ∀ t ∈ Icc 0 ε, β (φ w t) = β w + t := by
    intro w hw t ht
    have hcw : ContinuousOn (φ w) (Icc 0 t) :=
      (continuousOn_extChartAt_symm z).comp
        (hΦc.comp ((continuousOn_const (c := e w)).prodMk continuousOn_id) fun s hs =>
          ⟨hVin w hw, ⟨hs.1, (hs.2.trans ht.2).trans hεf'⟩⟩)
        fun s hs => htarget ((hΦV w hw).2.1 s ⟨hs.1, (hs.2.trans ht.2).trans hεf'⟩)
    have := height_eq_add_of_integral_curve D ht.1 hcw (fun s hs => hφd w hw s ⟨hs.1, hs.2.trans_le ht.2⟩)
      fun s hs => hNa _ ((hΦV w hw).2.1 s ⟨hs.1.le, (hs.2.le.trans ht.2).trans hεf'⟩).1
    rwa [hφ0 w hw, sub_zero] at this
  have hreach : ∀ w ∈ O, 0 < β w → β w ≤ ε → ∃ x ∈ V, x ∈ S ∧ φ x (β w) = w := by
    intro w hw hβpos hβle
    set s : ℝ := β w with hs
    set y := e w with hy
    have hws : w ∈ e.source := hw.1
    have hyb : y ∈ closedBall (e z) (a / 2 : ℝ) := by
      have h1 : dist (e w) (e z) < a / 8 := mem_ball.1 hw.2
      have h2 : (0 : ℝ) < a := ha
      exact mem_closedBall.2 (by rw [hy]; linarith)
    obtain ⟨hα0, hαm, hαd, hαs⟩ := hα y hyb
    have hsεb : s ≤ εb / 2 := hβle.trans hεb'
    set u : ℝ → ℝ := fun t => α (y, t) 0 with hu
    have hIcc : Icc (-s) 0 ⊆ Icc (-εb) εb := Icc_subset_Icc (by linarith) hεb.le
    have hαcy : ContinuousOn (fun t => α (y, t)) (Icc (-s) 0) :=
      hαc.comp ((continuousOn_const (c := y)).prodMk continuousOn_id) fun t ht => ⟨hyb, hIcc ht⟩
    have huc : ContinuousOn u (Icc (-s) 0) := (PiLp.continuous_apply 2 _ 0).comp_continuousOn hαcy
    have hwint : w ∈ (𝓡∂ (n + 1)).interior W := by
      rw [← ModelWithCorners.compl_boundary, mem_compl_iff]
      intro hb
      have hwS : w ∈ S := by
        have := hSa (e w) (by
          have h1 : dist (e w) (e z) < a / 8 := mem_ball.1 hw.2
          have h2 : (0 : ℝ) < a := ha
          exact mem_closedBall.2 (by linarith)) (by rw [e.left_inv hws]; exact hb)
        rwa [e.left_inv hws] at this
      exact (D.height_pos_iff_not_mem w).1 hβpos hwS
    have hu0 : 0 < u 0 := by
      show 0 < α (y, 0) 0
      rw [hα0]
      exact (extChartAt_apply_zero_pos_iff (p := z)
        (by rwa [← extChartAt_source (I := 𝓡∂ (n + 1))])).2 hwint
    have hseg : ∀ τ ∈ Ico (-s) 0, (∀ t ∈ Ioc τ 0, 0 < u t) →
        β w = β (e.symm (α (y, τ))) - τ := by
      intro τ hτ hpos
      have hIτ : Icc τ 0 ⊆ Icc (-s) 0 := Icc_subset_Icc_left hτ.1
      have htgt : ∀ t ∈ Icc τ 0, 0 ≤ u t → α (y, t) ∈ e.target := fun t ht hut =>
        htarget ⟨hαm t (hIcc (hIτ ht)), mem_halfSpace.2 hut⟩
      have huτ0 : 0 ≤ u τ := by
        haveI := left_nhdsWithin_Ioc_neBot hτ.2
        exact ge_of_tendsto ((huc τ (hIτ (left_mem_Icc.2 hτ.2.le))).mono_left
          (nhdsWithin_mono τ fun r hr => hIτ ⟨hr.1.le, hr.2⟩))
          (eventually_mem_nhdsWithin.mono fun r hr => (hpos r hr).le)
      have hunn' : ∀ t ∈ Icc τ 0, 0 ≤ u t := fun t ht => by
        rcases eq_or_lt_of_le ht.1 with h | h
        · rw [← h]; exact huτ0
        · exact (hpos t ⟨h, ht.2⟩).le
      have hγc : ContinuousOn (fun t => e.symm (α (y, t))) (Icc τ 0) :=
        (continuousOn_extChartAt_symm z).comp (hαcy.mono hIτ) fun t ht => htgt t ht (hunn' t ht)
      have hγd : ∀ t ∈ Ioo τ 0, HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡∂ (n + 1)) (fun t => e.symm (α (y, t))) t
          ((1 : ℝ →L[ℝ] ℝ).smulRight (Y (e.symm (α (y, t))))) := by
        intro t ht
        have ht' : t ∈ Icc (-εb) εb := hIcc (hIτ (Ioo_subset_Icc_self ht))
        have hut : 0 < u t := hpos t ⟨ht.1, ht.2.le⟩
        have hH : α (y, t) ∈ halfSpace (n + 1) := mem_halfSpace.2 hut.le
        have hderiv : HasDerivAt (fun s => α (y, s)) (F (α (y, t))) t := by
          have h1 : -εb < t := by linarith [ht.1, hτ.1, hsεb, hεb]
          have h2 : t < εb := by linarith [ht.2, hεb]
          have := (hαd t ht').hasDerivAt (Icc_mem_nhds h1 h2)
          simpa only [comp_apply, halfSpaceRetraction_of_mem hH] using this
        exact ClassicalDifferentialTopology.ClassicalTopology.VectorFieldFlow.hasMFDerivAt_extChartAt_symm_comp (X := Y) (x₀ := z) hderiv
          (mem_interior_extChartAt_target (htarget ⟨hαm t ht', hH⟩) hut)
      have h0' : e.symm (α (y, 0)) = w := by rw [hα0]; exact e.left_inv hws
      have := height_eq_add_of_integral_curve D (γ := fun t => e.symm (α (y, t))) hτ.2.le hγc hγd fun t ht =>
        hNa _ (hαm t (hIcc (hIτ (Ioo_subset_Icc_self ht))))
      simp only [zero_sub] at this
      rw [h0'] at this
      linarith
    have hzero : ∃ t ∈ Icc (-s) 0, u t ≤ 0 := by
      by_contra hne
      push Not at hne
      have h1 := hseg (-s) ⟨le_rfl, by linarith⟩ fun t ht => hne t ⟨ht.1.le, ht.2⟩
      have hβ0 : β (e.symm (α (y, -s))) = 0 := by rw [hs] at h1 ⊢; linarith
      have hbd : e.symm (α (y, -s)) ∈ (𝓡∂ (n + 1)).boundary W :=
        D.subset_boundary ((D.height_eq_zero_iff _).1 hβ0)
      have hm : α (y, -s) ∈ e.target :=
        htarget ⟨hαm (-s) (hIcc ⟨le_rfl, by linarith⟩),
          mem_halfSpace.2 (hne (-s) ⟨le_rfl, by linarith⟩).le⟩
      have := (extChartAt_symm_mem_boundary_iff hm).1 hbd
      exact absurd this (hne (-s) ⟨le_rfl, by linarith⟩).ne'
    obtain ⟨τ, hτ, huτ, hpos⟩ := exists_last_zero huc hu0 hzero
    have h1 := hseg τ hτ hpos
    have hτm : α (y, τ) ∈ e.target :=
      htarget ⟨hαm τ (hIcc ⟨hτ.1, hτ.2.le⟩), mem_halfSpace.2 huτ.ge⟩
    have hbd' : e.symm (α (y, τ)) ∈ (𝓡∂ (n + 1)).boundary W := (extChartAt_symm_mem_boundary_iff hτm).2 huτ
    have hbd : e.symm (α (y, τ)) ∈ S := hSa _ (hαm τ (hIcc ⟨hτ.1, hτ.2.le⟩)) hbd'
    have hβ0 : β (e.symm (α (y, τ))) = 0 := (D.height_eq_zero_iff _).2 hbd
    have hτs : τ = -s := by rw [hβ0] at h1; linarith [hs]
    set y₀ := α (y, τ) with hy₀
    have hy₀d : dist y₀ (e z) < a / 2 := by
      have h2 : dist y₀ y ≤ a / 4 := hαs τ ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
      have h3 : dist y (e z) < a / 8 := mem_ball.1 hw.2
      have h4 := dist_triangle y₀ y (e z)
      have h5 : (0 : ℝ) < a := ha
      linarith
    have hy₀b : y₀ ∈ closedBall (e z) (a / 2 : ℝ) := mem_closedBall.2 hy₀d.le
    set x := e.symm y₀ with hxdef
    have hxs : x ∈ e.source := e.map_target hτm
    have hex : e x = y₀ := e.right_inv hτm
    have hxV : x ∈ V := ⟨hxs, by rw [mem_preimage, hex]; exact mem_ball.2 hy₀d⟩
    refine ⟨x, hxV, hbd, ?_⟩
    obtain ⟨hΦ0, hΦm, hΦd, -⟩ := hΦV x hxV
    rw [hex] at hΦ0 hΦm hΦd
    have hsf : s ≤ εf := hβle.trans hεf'
    have hy₀H : y₀ ∈ halfSpace (n + 1) := mem_halfSpace.2 huτ.ge
    have hunn : ∀ t ∈ Icc τ 0, 0 ≤ u t := fun t ht => by
      rcases eq_or_lt_of_le ht.1 with h | h
      · rw [← h]; exact huτ.ge
      · exact (hpos t ⟨h, ht.2⟩).le
    have huniq : EqOn (fun t => Φ (y₀, t)) (fun t => α (y, t + τ)) (Icc 0 s) := by
      refine eqOn_of_forall_hasDerivWithinAt_Ici hK ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · exact hΦc.comp ((continuousOn_const (c := y₀)).prodMk continuousOn_id) fun t ht =>
          ⟨⟨hy₀b, hy₀H⟩, ⟨ht.1, ht.2.trans hsf⟩⟩
      · exact fun t ht => hasDerivWithinAt_Ici_of_Icc (hΦd t ⟨ht.1, ht.2.le.trans hsf⟩)
          ⟨ht.1, ht.2.trans_le hsf⟩
      · exact fun t ht => hΦm t ⟨ht.1, ht.2.le.trans hsf⟩
      · exact hαcy.comp (continuousOn_id.add continuousOn_const) fun t ht =>
          ⟨by linarith [ht.1], by linarith [ht.2]⟩
      · intro t ht
        have ht' : t + τ ∈ Icc (-εb) εb := ⟨by linarith [ht.1], by linarith [ht.2]⟩
        have hH : α (y, t + τ) ∈ halfSpace (n + 1) :=
          mem_halfSpace.2 (hunn (t + τ) ⟨by linarith [ht.1], by linarith [ht.2]⟩)
        have h1 : HasDerivAt (fun r => α (y, r)) (F (α (y, t + τ))) (t + τ) := by
          have := (hαd (t + τ) ht').hasDerivAt
            (Icc_mem_nhds (by linarith [ht.1]) (by linarith [ht.2]))
          simpa only [comp_apply, halfSpaceRetraction_of_mem hH] using this
        exact (h1.comp_add_const t τ).hasDerivWithinAt
      · intro t ht
        exact ⟨hαm (t + τ) ⟨by linarith [ht.1], by linarith [ht.2]⟩,
          mem_halfSpace.2 (hunn (t + τ) ⟨by linarith [ht.1], by linarith [ht.2]⟩)⟩
      · show Φ (y₀, 0) = α (y, 0 + τ)
        rw [zero_add, hΦ0]
    have hend := huniq (right_mem_Icc.2 hβpos.le)
    simp only at hend
    rw [show s + τ = 0 by linarith, hα0] at hend
    show e.symm (Φ (e x, β w)) = w
    rw [hex, ← hs, hend, hy, e.left_inv hws]
  have hzO : z ∈ O := ⟨mem_extChartAt_source z, mem_ball_self (by positivity)⟩
  have hOV : O ⊆ V := fun w hw => ⟨hw.1, mem_ball.2 ((mem_ball.1 hw.2).trans_le (by
    have : (0 : ℝ) ≤ a := a.2
    linarith))⟩
  exact ⟨⟨V, O, ε, φ, hVo, hOo, hzO, hOV, hεpos, hφ0, hφc, hφint, hφd, hφβ, hreach⟩⟩

private theorem exists_pos_forall_le {ι : Type*} (T : Finset ι) (ε : ι → ℝ)
    (hε : ∀ i, 0 < ε i) : ∃ ε₁ > (0 : ℝ), ∀ i ∈ T, ε₁ ≤ ε i := by
  rcases T.eq_empty_or_nonempty with h | h
  · exact ⟨1, one_pos, by simp [h]⟩
  · obtain ⟨i, hi, hi'⟩ := T.exists_mem_eq_inf' h ε
    exact ⟨T.inf' h ε, hi' ▸ hε i, fun i hi => T.inf'_le ε hi⟩

structure FlowEmbedding (D : CollarFieldData n S β Y) where
  width : ℝ
  map : ↥S × ℝ → W
  width_pos : 0 < width
  map_mk_zero : ∀ x, map (x, 0) = x
  continuousOn_map : ContinuousOn map (univ ×ˢ Icc 0 width)
  map_mem_interior : ∀ x, ∀ t ∈ Ioc 0 width, map (x, t) ∈ (𝓡∂ (n + 1)).interior W
  hasMFDerivAt_map : ∀ x, ∀ t ∈ Ioo 0 width,
    HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡∂ (n + 1)) (fun s => map (x, s)) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (Y (map (x, t))))
  height_map : ∀ x, ∀ t ∈ Icc 0 width, β (map (x, t)) = t
  injOn_map : InjOn map (univ ×ˢ Icc 0 width)
  image_prod_Icc : map '' (univ ×ˢ Icc 0 width) = β ⁻¹' Icc 0 width
  image_prod_Ico : map '' (univ ×ˢ Ico 0 width) = β ⁻¹' Ico 0 width

theorem exists_collar (D : CollarFieldData n S β Y) : Nonempty (FlowEmbedding D) := by
  classical
  let L : (x : ↥S) → LocalCollar D (x : W) := fun x => (exists_localCollar D x.2).some
  have hcov : S ⊆ ⋃ x : ↥S, (L x).sweptSet := fun z hz =>
    mem_iUnion.2 ⟨⟨z, hz⟩, (L ⟨z, hz⟩).center_mem_nbhd⟩
  obtain ⟨T, hT⟩ := D.isCompact.elim_finite_subcover (fun x => (L x).sweptSet)
    (fun x => (L x).isOpen_sweptSet) hcov
  obtain ⟨s₀, hs₀, hs₀U⟩ : ∃ s₀ > (0 : ℝ), ∀ w : W, β w < s₀ → w ∈ ⋃ i ∈ T, (L i).sweptSet := by
    set C : Set W := (⋃ i ∈ T, (L i).sweptSet)ᶜ with hC
    have hCc : IsCompact C :=
      (isOpen_biUnion fun i _ => (L i).isOpen_sweptSet).isClosed_compl.isCompact
    rcases C.eq_empty_or_nonempty with hCe | hCne
    · refine ⟨1, one_pos, fun w _ => ?_⟩
      by_contra h
      have : w ∈ C := h
      rw [hCe] at this
      exact this
    · obtain ⟨w₀, hw₀C, hmin⟩ :=
        hCc.exists_isMinOn hCne D.contMDiff_height.continuous.continuousOn
      have hpos : 0 < β w₀ := (D.height_pos_iff_not_mem w₀).2 fun hb => hw₀C (hT hb)
      refine ⟨β w₀, hpos, fun w hw => ?_⟩
      by_contra h
      exact absurd (hmin (show w ∈ C from h)) (not_le.2 hw)
  obtain ⟨ε₁, hε₁, hε₁le⟩ := exists_pos_forall_le T (fun i => (L i).time) fun i => (L i).width_pos
  set ε : ℝ := min ε₁ s₀ / 2 with hε
  have hεpos : 0 < ε := by positivity
  have hεL : ∀ i ∈ T, 2 * ε ≤ (L i).time := fun i hi => by
    rw [hε]; linarith [hε₁le i hi, min_le_left ε₁ s₀]
  have hεs₀ : 2 * ε ≤ s₀ := by rw [hε]; linarith [min_le_right ε₁ s₀]
  have hidx : ∀ x : ↥S, ∃ i ∈ T, (x : W) ∈ (L i).sweptSet := fun x => by
    simpa only [mem_iUnion, exists_prop] using hT x.2
  choose idx hidxT hidxO using hidx
  set c : ↥S × ℝ → W := fun p => (L (idx p.1)).flow p.1 p.2 with hc
  have hβx : ∀ x : ↥S, β (x : W) = 0 := fun x => (D.height_eq_zero_iff _).2 x.2
  have hcontφ : ∀ (i : ↥S) (w : W), w ∈ (L i).flowDomain → ContinuousOn ((L i).flow w) (Icc 0 (L i).time) :=
    fun i w hw => (L i).continuousOn_flow.comp ((continuousOn_const (c := w)).prodMk continuousOn_id)
      fun t ht => ⟨hw, ht⟩
  have hagree : ∀ (x : ↥S) (i : ↥S), (x : W) ∈ (L i).flowDomain →
      ∀ t ∈ Icc 0 (min (L i).time (L (idx x)).time), (L i).flow x t = c (x, t) := by
    intro x i hxi t ht
    have hxj : (x : W) ∈ (L (idx x)).flowDomain := (L (idx x)).nbhd_subset_domain (hidxO x)
    refine eqOn_of_forward_integral_curves D (δ := min (L i).time (L (idx x)).time)
      ((hcontφ i x hxi).mono (Icc_subset_Icc_right (min_le_left _ _)))
      ((hcontφ (idx x) x hxj).mono (Icc_subset_Icc_right (min_le_right _ _)))
      (by rw [(L i).flow_zero x hxi, (L (idx x)).flow_zero x hxj])
      (fun s hs => (L i).hasMFDerivAt_flow x hxi s ⟨hs.1, hs.2.trans_le (min_le_left _ _)⟩)
      (fun s hs => (L (idx x)).hasMFDerivAt_flow x hxj s ⟨hs.1, hs.2.trans_le (min_le_right _ _)⟩)
      (fun s hs => (L i).flow_mem_interior x hxi s ⟨hs.1, hs.2.le.trans (min_le_left _ _)⟩)
      (fun s hs => (L (idx x)).flow_mem_interior x hxj s ⟨hs.1, hs.2.le.trans (min_le_right _ _)⟩) ht
  have hεidx : ∀ x : ↥S, ε ≤ (L (idx x)).time := fun x => by linarith [hεL (idx x) (hidxT x)]
  have hc0 : ∀ x : ↥S, c (x, 0) = x := fun x =>
    (L (idx x)).flow_zero x ((L (idx x)).nbhd_subset_domain (hidxO x))
  have hcβ : ∀ x : ↥S, ∀ t ∈ Icc 0 ε, β (c (x, t)) = t := fun x t ht => by
    have := (L (idx x)).height_flow_eq x ((L (idx x)).nbhd_subset_domain (hidxO x)) t ⟨ht.1, ht.2.trans (hεidx x)⟩
    rw [hβx x, zero_add] at this
    exact this
  have hcint : ∀ x : ↥S, ∀ t ∈ Ioc 0 ε, c (x, t) ∈ (𝓡∂ (n + 1)).interior W := fun x t ht =>
    (L (idx x)).flow_mem_interior x ((L (idx x)).nbhd_subset_domain (hidxO x)) t ⟨ht.1, ht.2.trans (hεidx x)⟩
  have hcd : ∀ x : ↥S, ∀ t ∈ Ioo 0 ε, HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡∂ (n + 1)) (fun s => c (x, s)) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (Y (c (x, t)))) := fun x t ht =>
    (L (idx x)).hasMFDerivAt_flow x ((L (idx x)).nbhd_subset_domain (hidxO x)) t ⟨ht.1, ht.2.trans_le (hεidx x)⟩
  have hccont : ContinuousOn c (univ ×ˢ Icc 0 ε) := by
    rintro ⟨x₀, t₀⟩ ⟨-, ht₀⟩
    set i₀ := idx x₀
    have hA : {p : ↥S × ℝ | (p.1 : W) ∈ (L i₀).flowDomain} ∈ 𝓝 (x₀, t₀) :=
      ((L i₀).isOpen_flowDomain.preimage (continuous_subtype_val.comp continuous_fst)).mem_nhds
        ((L i₀).nbhd_subset_domain (hidxO x₀))
    have heq : c =ᶠ[𝓝[univ ×ˢ Icc 0 ε] (x₀, t₀)] fun p => (L i₀).flow p.1 p.2 := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds hA, self_mem_nhdsWithin] with p hp hp'
      exact (hagree p.1 i₀ hp p.2 ⟨hp'.2.1, le_min (hp'.2.2.trans (by linarith [hεL i₀ (hidxT x₀)]))
        (hp'.2.2.trans (hεidx p.1))⟩).symm
    have hφc : ContinuousWithinAt (fun p : ↥S × ℝ => (L i₀).flow p.1 p.2) (univ ×ˢ Icc 0 ε)
        (x₀, t₀) := by
      have h1 : ContinuousWithinAt (fun p : ↥S × ℝ => ((p.1 : W), p.2))
          ({p : ↥S × ℝ | (p.1 : W) ∈ (L i₀).flowDomain} ∩ univ ×ˢ Icc 0 ε) (x₀, t₀) :=
        ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd).continuousWithinAt
      have hg : ContinuousWithinAt (fun q : W × ℝ => (L i₀).flow q.1 q.2) ((L i₀).flowDomain ×ˢ Icc 0 (L i₀).time)
          ((x₀ : W), t₀) :=
        (L i₀).continuousOn_flow ((x₀ : W), t₀) ⟨(L i₀).nbhd_subset_domain (hidxO x₀),
          ⟨ht₀.1, ht₀.2.trans (by linarith [hεL i₀ (hidxT x₀)])⟩⟩
      have h2 := ContinuousWithinAt.comp (f := fun p : ↥S × ℝ => ((p.1 : W), p.2))
        (x := (x₀, t₀)) hg h1
        (fun p hp => ⟨hp.1, ⟨hp.2.2.1, hp.2.2.2.trans (by linarith [hεL i₀ (hidxT x₀)])⟩⟩)
      exact (h2.mono_of_mem_nhdsWithin (inter_mem (mem_nhdsWithin_of_mem_nhds hA)
        self_mem_nhdsWithin))
    exact hφc.congr_of_eventuallyEq heq (by simp only [hc, i₀])
  have hcinj : InjOn c (univ ×ˢ Icc 0 ε) := by
    rintro ⟨x, t⟩ ⟨-, ht⟩ ⟨x', t'⟩ ⟨-, ht'⟩ h
    dsimp only at ht ht' h
    have htt : t = t' := by rw [← hcβ x t ht, ← hcβ x' t' ht']; exact congrArg β h
    subst htt
    suffices hx : (x : W) = x' by rw [Subtype.ext hx]
    rcases ht.1.eq_or_lt with h0 | h0
    · rw [← h0] at h; rwa [hc0, hc0] at h
    · have hcc : ∀ y : ↥S, ContinuousOn (fun s => c (y, s)) (Icc 0 (2 * ε)) := fun y =>
        (hcontφ (idx y) y ((L (idx y)).nbhd_subset_domain (hidxO y))).mono
          (Icc_subset_Icc_right (hεL (idx y) (hidxT y)))
      have hIoo : EqOn (fun s => c (x, s)) (fun s => c (x', s)) (Ioo 0 (2 * ε)) := by
        refine isMIntegralCurveOn_Ioo_eqOn_of_contMDiff (t₀ := t) ⟨h0, by linarith [ht.2]⟩
          (fun s hs => (L (idx x)).flow_mem_interior x ((L (idx x)).nbhd_subset_domain (hidxO x)) s
            ⟨hs.1, hs.2.le.trans (hεL _ (hidxT x))⟩)
          (D.contMDiff_vectorField.of_le (by exact_mod_cast le_top)) ?_ ?_ h
        · exact fun s hs => ((L (idx x)).hasMFDerivAt_flow x ((L (idx x)).nbhd_subset_domain (hidxO x)) s
            ⟨hs.1, hs.2.trans_le (hεL _ (hidxT x))⟩).hasMFDerivWithinAt
        · exact fun s hs => ((L (idx x')).hasMFDerivAt_flow x' ((L (idx x')).nbhd_subset_domain (hidxO x')) s
            ⟨hs.1, hs.2.trans_le (hεL _ (hidxT x'))⟩).hasMFDerivWithinAt
      have hIcc := hIoo.of_subset_closure (hcc x) (hcc x') Ioo_subset_Icc_self
        (by rw [closure_Ioo (by linarith : (0 : ℝ) ≠ 2 * ε)])
      have := hIcc (left_mem_Icc.2 (by linarith))
      simp only at this
      rwa [hc0, hc0] at this
  have hreach : ∀ w : W, β w ≤ ε → ∃ x : ↥S, c (x, β w) = w := by
    intro w hw
    obtain ⟨i, hi, hwO⟩ : ∃ i ∈ T, w ∈ (L i).sweptSet := by
      simpa only [mem_iUnion, exists_prop] using hs₀U w (by linarith)
    rcases (D.height_nonneg w).eq_or_lt with h0 | hpos
    · have hwb : w ∈ S := (D.height_eq_zero_iff w).1 h0.symm
      exact ⟨⟨w, hwb⟩, by rw [← h0]; exact hc0 ⟨w, hwb⟩⟩
    · obtain ⟨x₀, hx₀V, hx₀b, hx₀⟩ := (L i).exists_flow_eq_of_height_le w hwO hpos (by linarith [hεL i hi])
      refine ⟨⟨x₀, hx₀b⟩, ?_⟩
      rw [← hagree ⟨x₀, hx₀b⟩ i hx₀V (β w) ⟨hpos.le, le_min (by linarith [hεL i hi])
        (hw.trans (hεidx _))⟩]
      exact hx₀
  have himIcc : c '' (univ ×ˢ Icc 0 ε) = β ⁻¹' Icc 0 ε := by
    refine Subset.antisymm ?_ fun w hw => ?_
    · rintro _ ⟨⟨x, t⟩, ⟨-, ht⟩, rfl⟩
      rw [mem_preimage, hcβ x t ht]; exact ht
    · obtain ⟨x, hx⟩ := hreach w hw.2
      exact ⟨(x, β w), ⟨mem_univ _, hw⟩, hx⟩
  have himIco : c '' (univ ×ˢ Ico 0 ε) = β ⁻¹' Ico 0 ε := by
    refine Subset.antisymm ?_ fun w hw => ?_
    · rintro _ ⟨⟨x, t⟩, ⟨-, ht⟩, rfl⟩
      rw [mem_preimage, hcβ x t (Ico_subset_Icc_self ht)]; exact ht
    · obtain ⟨x, hx⟩ := hreach w hw.2.le
      exact ⟨(x, β w), ⟨mem_univ _, hw⟩, hx⟩
  exact ⟨⟨ε, c, hεpos, hc0, hccont, hcint, hcd, hcβ, hcinj, himIcc, himIco⟩⟩

namespace FlowEmbedding

variable {D : CollarFieldData n S β Y} (C : FlowEmbedding D)

theorem isClosedEmbedding :
    Topology.IsClosedEmbedding (fun p : ↥S × Icc (0 : ℝ) C.width => C.map (p.1, p.2)) :=
  haveI : CompactSpace S := isCompact_iff_compactSpace.1 D.isCompact
  Continuous.isClosedEmbedding
    (C.continuousOn_map.comp_continuous (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
      fun p => ⟨mem_univ _, p.2.2⟩)
    fun p q h => by
      obtain ⟨h1, h2⟩ := Prod.mk.inj (C.injOn_map ⟨mem_univ _, p.2.2⟩ ⟨mem_univ _, q.2.2⟩ h)
      exact Prod.ext h1 (Subtype.ext h2)

def prodIcoHomeomorph : ↥S × Ico (0 : ℝ) C.width ≃ₜ ↥(β ⁻¹' Ico 0 C.width : Set W) :=
  have hι : Topology.IsEmbedding
      (Prod.map id (inclusion Ico_subset_Icc_self) : ↥S × Ico (0 : ℝ) C.width → ↥S × Icc (0 : ℝ) C.width) :=
    Topology.IsEmbedding.id.prodMap (Topology.IsEmbedding.inclusion Ico_subset_Icc_self)
  have hG := C.isClosedEmbedding.isEmbedding.comp hι
  have hrange : range ((fun p : ↥S × Icc (0 : ℝ) C.width => C.map (p.1, p.2)) ∘
      Prod.map id (inclusion Ico_subset_Icc_self)) = (β ⁻¹' Ico 0 C.width : Set W) := by
    rw [← C.image_prod_Ico]
    ext w
    constructor
    · rintro ⟨⟨x, t⟩, rfl⟩
      exact ⟨(x, (t : ℝ)), ⟨mem_univ _, t.2⟩, rfl⟩
    · rintro ⟨⟨x, t⟩, ⟨-, ht⟩, rfl⟩
      exact ⟨(x, ⟨t, ht⟩), rfl⟩
  hG.toHomeomorph.trans (Homeomorph.setCongr hrange)

@[simp] lemma prodIcoHomeomorph_apply_coe (p : ↥S × Ico (0 : ℝ) C.width) :
    (C.prodIcoHomeomorph p : W) = C.map (p.1, p.2) := rfl

end FlowEmbedding

namespace FlowEmbedding

def restrictWidth {D : CollarFieldData n S β Y} (C : FlowEmbedding D) (ε' : ℝ) (hε' : 0 < ε') (hle : ε' ≤ C.width) :
    FlowEmbedding D where
  width := ε'
  map := C.map
  width_pos := hε'
  map_mk_zero := C.map_mk_zero
  continuousOn_map := C.continuousOn_map.mono (prod_mono Subset.rfl (Icc_subset_Icc_right hle))
  map_mem_interior x t ht := C.map_mem_interior x t ⟨ht.1, ht.2.trans hle⟩
  hasMFDerivAt_map x t ht := C.hasMFDerivAt_map x t ⟨ht.1, ht.2.trans_le hle⟩
  height_map x t ht := C.height_map x t ⟨ht.1, ht.2.trans hle⟩
  injOn_map := C.injOn_map.mono (prod_mono Subset.rfl (Icc_subset_Icc_right hle))
  image_prod_Icc := by
    refine Subset.antisymm ?_ fun w hw => ?_
    · rintro _ ⟨⟨x, t⟩, ⟨-, ht⟩, rfl⟩
      rw [mem_preimage, C.height_map x t ⟨ht.1, ht.2.trans hle⟩]; exact ht
    · obtain ⟨⟨x, t⟩, ⟨-, ht⟩, hx⟩ := (C.image_prod_Icc.symm.subset ⟨hw.1, hw.2.trans hle⟩ :
        w ∈ C.map '' (univ ×ˢ Icc 0 C.width))
      have : t = β w := by rw [← hx, C.height_map x t ht]
      exact ⟨(x, t), ⟨mem_univ _, by rw [this]; exact hw⟩, hx⟩
  image_prod_Ico := by
    refine Subset.antisymm ?_ fun w hw => ?_
    · rintro _ ⟨⟨x, t⟩, ⟨-, ht⟩, rfl⟩
      rw [mem_preimage, C.height_map x t ⟨ht.1, ht.2.le.trans hle⟩]; exact ht
    · obtain ⟨⟨x, t⟩, ⟨-, ht⟩, hx⟩ := (C.image_prod_Icc.symm.subset ⟨hw.1, hw.2.le.trans hle⟩ :
        w ∈ C.map '' (univ ×ˢ Icc 0 C.width))
      have : t = β w := by rw [← hx, C.height_map x t ht]
      exact ⟨(x, t), ⟨mem_univ _, by rw [this]; exact hw⟩, hx⟩

variable {D : CollarFieldData n S β Y} (C : FlowEmbedding D)

omit [T2Space W] [CompactSpace W] in
lemma continuousOn_curve (x : ↥S) : ContinuousOn (fun s => C.map (x, s)) (Icc 0 C.width) :=
  C.continuousOn_map.comp ((continuousOn_const (c := x)).prodMk continuousOn_id) fun _ ht =>
    ⟨mem_univ _, ht⟩

def extendedMap : W × ℝ → W := fun p =>
  haveI := Classical.dec (p.1 ∈ S)
  if h : p.1 ∈ S then C.map (⟨p.1, h⟩, p.2) else p.1

omit [T2Space W] [CompactSpace W] in
lemma extendedMap_apply {w : W} (hw : w ∈ S) (t : ℝ) : C.extendedMap (w, t) = C.map (⟨w, hw⟩, t) := by
  simp only [extendedMap, dif_pos hw]

omit [CompactSpace W] in
lemma eq_map_of_forward_integral_curve {x : ↥S} {γ : ℝ → W} {δ : ℝ} (hδ : δ ≤ C.width)
    (hγc : ContinuousOn γ (Icc 0 δ)) (hγ0 : γ 0 = x)
    (hγd : ∀ t ∈ Ioo 0 δ, HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡∂ (n + 1)) γ t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (Y (γ t))))
    (hγi : ∀ t ∈ Ioo 0 δ, γ t ∈ (𝓡∂ (n + 1)).interior W) : ∀ t ∈ Icc 0 δ, γ t = C.map (x, t) :=
  eqOn_of_forward_integral_curves D hγc ((C.continuousOn_curve x).mono (Icc_subset_Icc_right hδ))
    (by rw [hγ0, C.map_mk_zero]) hγd (fun t ht => C.hasMFDerivAt_map x t ⟨ht.1, ht.2.trans_le hδ⟩) hγi
    fun t ht => C.map_mem_interior x t ⟨ht.1, ht.2.le.trans hδ⟩

end FlowEmbedding

omit [CompactSpace W] in
theorem FlowEmbedding.exists_local_contMDiffOn_extendedMap {D : CollarFieldData n S β Y} (C : FlowEmbedding D) {z : W} (hz : z ∈ S) :
    ∃ V : Set W, IsOpen V ∧ z ∈ V ∧ ∃ ε' : ℝ, 0 < ε' ∧ ε' ≤ C.width ∧
      ContMDiffOn ((𝓡∂ (n + 1)).prod 𝓘(ℝ, ℝ)) (𝓡∂ (n + 1)) ∞ C.extendedMap ((V ∩ S) ×ˢ Icc 0 ε') ∧
      ∃ g : W → W, ContMDiffOn (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) ∞ g V ∧
        ∀ w ∈ V, β w ≤ ε' → ∃ hb : g w ∈ S, C.map (⟨g w, hb⟩, β w) = w := by
  have hY := D.contMDiff_vectorField
  set e := extChartAt (𝓡∂ (n + 1)) z with he
  set F := vectorFieldInChart z Y with hF
  have hx₀ : e z ∈ halfSpace (n + 1) := extChartAt_self_mem_halfSpace z
  obtain ⟨U₁, hU₁o, hzU₁, hU₁H, hcd⟩ := exists_isOpen_contDiffOn_vectorFieldInChart hY z
  obtain ⟨U₂, hU₂o, hzU₂, hU₂t, c₀, hc₀, hcF⟩ :=
    exists_isOpen_vectorFieldInChart_apply_zero_ge hY (D.normalCoord_pos z hz)
  have hN : {x : W | directionalDeriv (n := n) β x (Y x) = 1} ∈ 𝓝 z :=
    mem_nhdsSet_iff_forall.1 (D.directionalDeriv_eq_one) z hz
  have hN' : e.symm ⁻¹' {x : W | directionalDeriv (n := n) β x (Y x) = 1} ∈ 𝓝 (e z) := by
    refine (continuousAt_extChartAt_symm z).preimage_mem_nhds ?_
    rwa [extChartAt_to_inv]
  obtain ⟨ρ, hρ, hρN⟩ := Metric.mem_nhds_iff.1 hN'
  obtain ⟨US, hUS, hUSS⟩ := D.isOpen_in_boundary z hz
  have hUS' : e.symm ⁻¹' US ∈ 𝓝 (e z) := by
    refine (continuousAt_extChartAt_symm z).preimage_mem_nhds ?_
    rwa [extChartAt_to_inv]
  obtain ⟨ρS, hρS, hρSU⟩ := Metric.mem_nhds_iff.1 hUS'
  set U : Set (EuclideanSpace ℝ (Fin (n + 1))) := U₁ ∩ U₂ ∩ (ball (e z) ρ ∩ ball (e z) ρS) with hU
  have hUo : IsOpen U := (hU₁o.inter hU₂o).inter (isOpen_ball.inter isOpen_ball)
  have hzU : e z ∈ U := ⟨⟨hzU₁, hzU₂⟩, ⟨mem_ball_self hρ, mem_ball_self hρS⟩⟩
  obtain ⟨aL, haL, haLU, K, hK⟩ := exists_dist_le_mul_dist_of_contDiffOn hUo hzU hx₀
    (hcd.mono (inter_subset_inter_left _ fun y hy => hy.1.1))
  have hSa : ∀ y ∈ closedBall (e z) (aL : ℝ), e.symm y ∈ (𝓡∂ (n + 1)).boundary W → e.symm y ∈ S :=
    fun y hy hb => hUSS ⟨hρSU (haLU hy).2.2, hb⟩
  have htarget : closedBall (e z) aL ∩ halfSpace (n + 1) ⊆ e.target := fun y hy =>
    hU₁H ▸ ⟨(haLU hy.1).1.1, hy.2⟩
  have hcF' : ∀ y ∈ closedBall (e z) (aL : ℝ) ∩ halfSpace (n + 1), c₀ ≤ F y 0 := fun y hy =>
    hcF y ⟨(haLU hy.1).1.2, hy.2⟩
  have hNa : ∀ y ∈ closedBall (e z) (aL : ℝ), directionalDeriv (n := n) β (e.symm y) (Y (e.symm y)) = 1 :=
    fun y hy => hρN (haLU hy).2.1
  have hFs : ContDiffOn ℝ ∞ F (ball (e z) aL ∩ halfSpace (n + 1)) :=
    (contDiffOn_vectorFieldInChart hY z).mono fun y hy => htarget ⟨ball_subset_closedBall hy.1, hy.2⟩
  have hin : ∀ y ∈ ball (e z) (aL : ℝ), y 0 = 0 → 0 ≤ F y 0 := fun y hy hy0 =>
    hc₀.le.trans (hcF' y ⟨ball_subset_closedBall hy, by rw [mem_halfSpace, hy0]⟩)
  obtain ⟨a, b, εs, δ, ha, hεs, haδ, hεδ, hab, hbU, Φ, hΦs, hΦ0, hΦode, hΦfwd⟩ :=
    exists_oneSidedLocalFlow_contDiffOn isOpen_ball (mem_ball_self haL) hx₀ hFs hin
  have hbL : closedBall (e z) b ∩ halfSpace (n + 1) ⊆ closedBall (e z) aL ∩ halfSpace (n + 1) :=
    inter_subset_inter_left _ ((hbU.trans ball_subset_closedBall))
  set ε' : ℝ := min εs C.width with hε'
  have hε'pos : 0 < ε' := lt_min hεs C.width_pos
  have hε's : ε' ≤ εs := min_le_left _ _
  have hε'C : ε' ≤ C.width := min_le_right _ _
  set V : Set W := e.source ∩ e ⁻¹' ball (e z) a ∩ β ⁻¹' Iio δ with hV
  have hVo : IsOpen V :=
    (isOpen_extChartAt_preimage' z isOpen_ball).inter (isOpen_Iio.preimage D.contMDiff_height.continuous)
  have hzV : z ∈ V := ⟨⟨mem_extChartAt_source z, mem_ball_self ha⟩, by
    rw [mem_preimage, (D.height_eq_zero_iff z).2 hz]; exact mem_Iio.2 (ha.trans haδ)⟩
  have hVδ : ∀ w ∈ V, e w ∈ ball (e z) δ := fun w hw => ball_subset_ball haδ.le hw.1.2
  have hVH : ∀ w ∈ V, e w ∈ halfSpace (n + 1) := fun w hw => extChartAt_mem_halfSpace z hw.1.1
  have hfwd : ∀ x : ↥S, (x : W) ∈ V → ∀ t ∈ Icc 0 ε', e.symm (Φ (e x, t)) = C.map (x, t) := by
    intro x hxV
    have hxa : e x ∈ closedBall (e z) a ∩ halfSpace (n + 1) :=
      ⟨ball_subset_closedBall hxV.1.2, hVH x hxV⟩
    obtain ⟨hm, hd, hc'⟩ := hΦfwd (e x) hxa
    have hint : ∀ t ∈ Ioc 0 εs, Φ (e x, t) ∈ interior e.target := fun t ht => by
      refine mem_interior_extChartAt_target (htarget (hbL (hm t ⟨ht.1.le, ht.2⟩))) ?_
      have h1 := hc' c₀ (fun y hy => hcF' y (hbL hy)) t ⟨ht.1.le, ht.2⟩
      have h2 : 0 ≤ (e x) 0 := extChartAt_apply_zero_nonneg z x
      have h3 : 0 < c₀ * t := mul_pos hc₀ ht.1
      linarith
    refine C.eq_map_of_forward_integral_curve hε'C ?_ ?_ ?_ ?_
    · refine (continuousOn_extChartAt_symm z).comp
        (hΦs.continuousOn.comp ((continuousOn_const (c := e x)).prodMk continuousOn_id)
          fun t ht => ⟨hVδ x hxV, ⟨by linarith [ht.1], ht.2.trans_lt (hε's.trans_lt hεδ)⟩⟩)
        fun t ht => htarget (hbL (hm t ⟨ht.1, ht.2.trans hε's⟩))
    · show e.symm (Φ (e x, 0)) = x
      rw [hΦ0 _ (hVδ x hxV)]; exact e.left_inv hxV.1.1
    · intro t ht
      have hderiv : HasDerivAt (fun s => Φ (e x, s)) (F (Φ (e x, t))) t :=
        (hd t ⟨ht.1.le, ht.2.le.trans hε's⟩).hasDerivAt (Icc_mem_nhds ht.1 (ht.2.trans_le hε's))
      exact ClassicalDifferentialTopology.ClassicalTopology.VectorFieldFlow.hasMFDerivAt_extChartAt_symm_comp (X := Y) (x₀ := z) hderiv
        (hint t ⟨ht.1, ht.2.le.trans hε's⟩)
    · intro t ht
      have hyt := hint t ⟨ht.1, ht.2.le.trans hε's⟩
      have hyt' : Φ (e x, t) ∈ e.target := interior_subset hyt
      have hsrc : e.symm (Φ (e x, t)) ∈ (chartAt (EuclideanHalfSpace (n + 1)) z).source := by
        rw [← extChartAt_source (I := 𝓡∂ (n + 1))]; exact e.map_target hyt'
      have := (extChartAt_apply_zero_pos_iff (p := z) hsrc).1
      rw [e.right_inv hyt'] at this
      refine this ?_
      have h1 := hc' c₀ (fun y hy => hcF' y (hbL hy)) t ⟨ht.1.le, ht.2.le.trans hε's⟩
      have h2 : 0 ≤ (e x) 0 := extChartAt_apply_zero_nonneg z x
      have h3 : 0 < c₀ * t := mul_pos hc₀ ht.1
      linarith
  have hsmooth : ContMDiffOn ((𝓡∂ (n + 1)).prod 𝓘(ℝ, ℝ)) (𝓡∂ (n + 1)) ∞ C.extendedMap
      ((V ∩ S) ×ˢ Icc 0 ε') := by
    have h1 : ContMDiffOn ((𝓡∂ (n + 1)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) ∞
        (fun p : W × ℝ => e p.1) (V ×ˢ Icc 0 ε') :=
      (contMDiffOn_extChartAt (I := 𝓡∂ (n + 1)) (x := z) (n := ∞)).comp contMDiffOn_fst
        fun p hp => by rw [← extChartAt_source (I := 𝓡∂ (n + 1))]; exact hp.1.1.1
    have h2 : ContMDiffOn ((𝓡∂ (n + 1)).prod 𝓘(ℝ, ℝ))
        𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)) × ℝ) ∞
        (fun p : W × ℝ => ((e p.1, p.2) : EuclideanSpace ℝ (Fin (n + 1)) × ℝ))
        (V ×ˢ Icc 0 ε') :=
      h1.prodMk_space contMDiffOn_snd
    have h3 : ContMDiffOn ((𝓡∂ (n + 1)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) ∞
        (fun p : W × ℝ => Φ (e p.1, p.2)) (V ×ˢ Icc 0 ε') :=
      hΦs.comp_contMDiffOn_of_mapsTo h2 fun p hp =>
        ⟨hVδ _ hp.1, ⟨by linarith [hp.2.1], hp.2.2.trans_lt (hε's.trans_lt hεδ)⟩⟩
    have h4 : ContMDiffOn ((𝓡∂ (n + 1)).prod 𝓘(ℝ, ℝ)) (𝓡∂ (n + 1)) ∞
        (fun p : W × ℝ => e.symm (Φ (e p.1, p.2))) (V ×ˢ Icc 0 ε') :=
      (contMDiffOn_extChartAt_symm (I := 𝓡∂ (n + 1)) z).comp h3 fun p hp => by
        obtain ⟨hm, -, -⟩ := hΦfwd (e p.1) ⟨ball_subset_closedBall hp.1.1.2, hVH _ hp.1⟩
        exact htarget (hbL (hm p.2 ⟨hp.2.1, hp.2.2.trans hε's⟩))
    refine (h4.mono (prod_mono inter_subset_left Subset.rfl)).congr fun p hp => ?_
    rw [C.extendedMap_apply hp.1.2]
    exact (hfwd ⟨p.1, hp.1.2⟩ hp.1.1 p.2 hp.2).symm
  have hback : ∀ w ∈ V, ∃ ht : Φ (e w, -β w) ∈ e.target,
      ∃ hb : e.symm (Φ (e w, -β w)) ∈ S,
        β w ≤ ε' → C.map (⟨e.symm (Φ (e w, -β w)), hb⟩, β w) = w := by
    intro w hwV
    set s : ℝ := β w with hs
    set y : EuclideanSpace ℝ (Fin (n + 1)) := e w with hy
    have hws : w ∈ e.source := hwV.1.1
    have hyδ : y ∈ ball (e z) δ := hVδ w hwV
    have hsδ : s < δ := mem_Iio.1 hwV.2
    have hs0 : 0 ≤ s := D.height_nonneg w
    rcases hs0.eq_or_lt with h0 | hspos
    · have hwb : w ∈ S := (D.height_eq_zero_iff w).1 h0.symm
      have hneg : -s = 0 := by linarith
      have h1 : Φ (y, -s) = y := by rw [hneg]; exact hΦ0 _ hyδ
      have h2 : e.symm (Φ (y, -s)) = w := by rw [h1]; exact e.left_inv hws
      have ht : Φ (y, -s) ∈ e.target := by rw [h1]; exact e.map_source hws
      have hb : e.symm (Φ (y, -s)) ∈ S := by rw [h2]; exact hwb
      refine ⟨ht, hb, fun _ => ?_⟩
      have hx : (⟨e.symm (Φ (y, -s)), hb⟩ : ↥S) = ⟨w, hwb⟩ := Subtype.ext h2
      rw [hx, ← h0]
      exact C.map_mk_zero ⟨w, hwb⟩
    have hwint : w ∈ (𝓡∂ (n + 1)).interior W := by
      rw [← ModelWithCorners.compl_boundary, mem_compl_iff]
      intro hb
      have hya : y ∈ closedBall (e z) (aL : ℝ) :=
        ball_subset_closedBall (hbU (ball_subset_closedBall (ball_subset_ball hab hwV.1.2)))
      have hwS : w ∈ S := by
        have := hSa y hya (by rw [e.left_inv hws]; exact hb)
        rwa [e.left_inv hws] at this
      exact (D.height_pos_iff_not_mem w).1 hspos hwS
    set u : ℝ → ℝ := fun t => Φ (y, t) 0 with hu
    have hIoo : Icc (-s) 0 ⊆ Ioo (-δ) δ := fun t ht =>
      ⟨by linarith [ht.1], by linarith [ht.2, hεs, hεδ]⟩
    have hΦcy : ContinuousOn (fun t => Φ (y, t)) (Icc (-s) 0) :=
      hΦs.continuousOn.comp ((continuousOn_const (c := y)).prodMk continuousOn_id)
        fun t ht => ⟨hyδ, hIoo ht⟩
    have huc : ContinuousOn u (Icc (-s) 0) := (PiLp.continuous_apply 2 _ 0).comp_continuousOn hΦcy
    have hu0 : 0 < u 0 := by
      show 0 < Φ (y, 0) 0
      rw [hΦ0 _ hyδ]
      exact (extChartAt_apply_zero_pos_iff (p := z)
        (by rwa [← extChartAt_source (I := 𝓡∂ (n + 1))])).2 hwint
    have hmemL : ∀ t ∈ Icc (-s) 0, Φ (y, t) ∈ ball (e z) aL := fun t ht =>
      (hΦode y hyδ t (hIoo ht)).1
    have htgt : ∀ t ∈ Icc (-s) 0, 0 ≤ u t → Φ (y, t) ∈ e.target := fun t ht hut =>
      htarget ⟨ball_subset_closedBall (hmemL t ht), mem_halfSpace.2 hut⟩
    have hseg : ∀ τ ∈ Ico (-s) 0, (∀ t ∈ Ioc τ 0, 0 < u t) →
        β w = β (e.symm (Φ (y, τ))) - τ := by
      intro τ hτ hpos
      have hIτ : Icc τ 0 ⊆ Icc (-s) 0 := Icc_subset_Icc_left hτ.1
      have huτ0 : 0 ≤ u τ := by
        haveI := left_nhdsWithin_Ioc_neBot hτ.2
        exact ge_of_tendsto ((huc τ (hIτ (left_mem_Icc.2 hτ.2.le))).mono_left
          (nhdsWithin_mono τ fun r hr => hIτ ⟨hr.1.le, hr.2⟩))
          (eventually_mem_nhdsWithin.mono fun r hr => (hpos r hr).le)
      have hunn : ∀ t ∈ Icc τ 0, 0 ≤ u t := fun t ht => by
        rcases eq_or_lt_of_le ht.1 with h | h
        · rw [← h]; exact huτ0
        · exact (hpos t ⟨h, ht.2⟩).le
      have hγc : ContinuousOn (fun t => e.symm (Φ (y, t))) (Icc τ 0) :=
        (continuousOn_extChartAt_symm z).comp (hΦcy.mono hIτ) fun t ht =>
          htgt t (hIτ ht) (hunn t ht)
      have hγd : ∀ t ∈ Ioo τ 0, HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡∂ (n + 1)) (fun t => e.symm (Φ (y, t))) t
          ((1 : ℝ →L[ℝ] ℝ).smulRight (Y (e.symm (Φ (y, t))))) := by
        intro t ht
        have ht' : t ∈ Icc (-s) 0 := hIτ (Ioo_subset_Icc_self ht)
        have hut : 0 < u t := hpos t ⟨ht.1, ht.2.le⟩
        have hH : Φ (y, t) ∈ halfSpace (n + 1) := mem_halfSpace.2 hut.le
        have hderiv : HasDerivAt (fun s => Φ (y, s)) (F (Φ (y, t))) t :=
          (hΦode y hyδ t (hIoo ht')).2 hH
        exact ClassicalDifferentialTopology.ClassicalTopology.VectorFieldFlow.hasMFDerivAt_extChartAt_symm_comp (X := Y) (x₀ := z) hderiv
          (mem_interior_extChartAt_target (htgt t ht' hut.le) hut)
      have h0' : e.symm (Φ (y, 0)) = w := by rw [hΦ0 _ hyδ]; exact e.left_inv hws
      have := height_eq_add_of_integral_curve D (γ := fun t => e.symm (Φ (y, t))) hτ.2.le hγc hγd fun t ht =>
        hNa _ (ball_subset_closedBall (hmemL t (hIτ (Ioo_subset_Icc_self ht))))
      simp only [zero_sub] at this
      rw [h0'] at this
      linarith
    have hzero : ∃ t ∈ Icc (-s) 0, u t ≤ 0 := by
      by_contra hne
      push Not at hne
      have h1 := hseg (-s) ⟨le_rfl, by linarith⟩ fun t ht => hne t ⟨ht.1.le, ht.2⟩
      have hβ0 : β (e.symm (Φ (y, -s))) = 0 := by rw [hs] at h1 ⊢; linarith
      have hbd : e.symm (Φ (y, -s)) ∈ (𝓡∂ (n + 1)).boundary W :=
        D.subset_boundary ((D.height_eq_zero_iff _).1 hβ0)
      have hm : Φ (y, -s) ∈ e.target :=
        htgt (-s) ⟨le_rfl, by linarith⟩ (hne (-s) ⟨le_rfl, by linarith⟩).le
      exact absurd ((extChartAt_symm_mem_boundary_iff hm).1 hbd) (hne (-s) ⟨le_rfl, by linarith⟩).ne'
    obtain ⟨τ, hτ, huτ, hpos⟩ := exists_last_zero huc hu0 hzero
    have h1 := hseg τ hτ hpos
    have hτm : Φ (y, τ) ∈ e.target := htgt τ ⟨hτ.1, hτ.2.le⟩ huτ.ge
    have hbd' : e.symm (Φ (y, τ)) ∈ (𝓡∂ (n + 1)).boundary W := (extChartAt_symm_mem_boundary_iff hτm).2 huτ
    have hbd : e.symm (Φ (y, τ)) ∈ S :=
      hSa _ (ball_subset_closedBall (hmemL τ ⟨hτ.1, hτ.2.le⟩)) hbd'
    have hβ0 : β (e.symm (Φ (y, τ))) = 0 := (D.height_eq_zero_iff _).2 hbd
    have hτs : τ = -s := by rw [hβ0] at h1; linarith [hs]
    subst hτs
    refine ⟨hτm, hbd, fun hsε => ?_⟩
    have hunn : ∀ t ∈ Icc (-s) 0, 0 ≤ u t := fun t ht => by
      rcases eq_or_lt_of_le ht.1 with h | h
      · rw [← h]; exact huτ.ge
      · exact (hpos t ⟨h, ht.2⟩).le
    have key := C.eq_map_of_forward_integral_curve (x := ⟨e.symm (Φ (y, -s)), hbd⟩)
      (γ := fun t => e.symm (Φ (y, t + -s))) (δ := s) (hsε.trans hε'C) ?_ ?_ ?_ ?_
    · have := key s (right_mem_Icc.2 hs0)
      rw [show s + -s = 0 by ring, hΦ0 _ hyδ, e.left_inv hws] at this
      exact this.symm
    · refine (continuousOn_extChartAt_symm z).comp
        (hΦcy.comp (continuousOn_id.add continuousOn_const) fun t ht =>
          ⟨by linarith [ht.1], by linarith [ht.2]⟩) fun t ht => ?_
      exact htgt (t + -s) ⟨by linarith [ht.1], by linarith [ht.2]⟩
        (hunn (t + -s) ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    · simp only [zero_add]
    · intro t ht
      have ht' : t + -s ∈ Icc (-s) 0 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hut : 0 < u (t + -s) := hpos (t + -s) ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hH : Φ (y, t + -s) ∈ halfSpace (n + 1) := mem_halfSpace.2 hut.le
      have h1 : HasDerivAt (fun r => Φ (y, r)) (F (Φ (y, t + -s))) (t + -s) :=
        (hΦode y hyδ (t + -s) (hIoo ht')).2 hH
      exact ClassicalDifferentialTopology.ClassicalTopology.VectorFieldFlow.hasMFDerivAt_extChartAt_symm_comp (X := Y) (x₀ := z)
        (f := fun r => Φ (y, r + -s)) (h1.comp_add_const t (-s))
        (mem_interior_extChartAt_target (htgt _ ht' hut.le) hut)
    · intro t ht
      have ht' : t + -s ∈ Icc (-s) 0 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hut : 0 < u (t + -s) := hpos (t + -s) ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hyt : Φ (y, t + -s) ∈ e.target := htgt _ ht' hut.le
      have hsrc : e.symm (Φ (y, t + -s)) ∈ (chartAt (EuclideanHalfSpace (n + 1)) z).source := by
        rw [← extChartAt_source (I := 𝓡∂ (n + 1))]; exact e.map_target hyt
      have := (extChartAt_apply_zero_pos_iff (p := z) hsrc).1
      rw [e.right_inv hyt] at this
      exact this hut
  set g : W → W := fun w => e.symm (Φ (e w, -β w)) with hg
  have hgs : ContMDiffOn (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) ∞ g V := by
    have h1 : ContMDiffOn (𝓡∂ (n + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)) × ℝ) ∞
        (fun w : W => ((e w, -β w) : EuclideanSpace ℝ (Fin (n + 1)) × ℝ)) V :=
      ((contMDiffOn_extChartAt (I := 𝓡∂ (n + 1)) (x := z) (n := ∞)).mono fun w hw => by
        rw [← extChartAt_source (I := 𝓡∂ (n + 1))]; exact hw.1.1).prodMk_space
        (D.contMDiff_height.neg.contMDiffOn)
    have h2 : ContMDiffOn (𝓡∂ (n + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) ∞
        (fun w : W => Φ (e w, -β w)) V :=
      hΦs.comp_contMDiffOn_of_mapsTo h1 fun w hw => ⟨hVδ w hw,
        ⟨by have : β w < δ := hw.2; linarith,
          by linarith [D.height_nonneg w, hεs, hεδ]⟩⟩
    exact (contMDiffOn_extChartAt_symm (I := 𝓡∂ (n + 1)) z).comp h2 fun w hw => (hback w hw).1
  refine ⟨V, hVo, hzV, ε', hε'pos, hε'C, hsmooth, g, hgs, fun w hw hle => ?_⟩
  obtain ⟨-, hb, h⟩ := hback w hw
  exact ⟨hb, h hle⟩

structure SmoothFlowEmbedding (D : CollarFieldData n S β Y) extends FlowEmbedding D where
  contMDiffOn_extendedMap : ContMDiffOn ((𝓡∂ (n + 1)).prod 𝓘(ℝ, ℝ)) (𝓡∂ (n + 1)) ∞ toFlowEmbedding.extendedMap
    (S ×ˢ Icc 0 width)
  footPoint : W → W
  footPoint_mem : ∀ w ∈ (β ⁻¹' Icc 0 width : Set W), footPoint w ∈ S
  map_footPoint : ∀ w (hw : w ∈ (β ⁻¹' Icc 0 width : Set W)), map (⟨footPoint w, footPoint_mem w hw⟩, β w) = w
  footPoint_map : ∀ x : ↥S, ∀ t ∈ Icc 0 width, footPoint (map (x, t)) = x
  contMDiffOn_footPoint : ContMDiffOn (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) ∞ footPoint (β ⁻¹' Icc 0 width)

private theorem exists_pos_lower_bound_finset {ι : Type*} (T : Finset ι) (ε : ι → ℝ)
    (hε : ∀ i, 0 < ε i) : ∃ ε₁ > (0 : ℝ), ∀ i ∈ T, ε₁ ≤ ε i := by
  rcases T.eq_empty_or_nonempty with h | h
  · exact ⟨1, one_pos, by simp [h]⟩
  · obtain ⟨i, hi, hi'⟩ := T.exists_mem_eq_inf' h ε
    exact ⟨T.inf' h ε, hi' ▸ hε i, fun i hi => T.inf'_le ε hi⟩

theorem exists_smoothCollar (D : CollarFieldData n S β Y) : Nonempty (SmoothFlowEmbedding D) := by
  classical
  obtain ⟨C₀⟩ := exists_collar D
  have hloc := fun x : ↥S => C₀.exists_local_contMDiffOn_extendedMap x.2
  choose V hVo hxV ε' hε' hε'C hsm g hgs hgfoot using hloc
  obtain ⟨T, hT⟩ := D.isCompact.elim_finite_subcover V hVo fun z hz =>
    mem_iUnion.2 ⟨⟨z, hz⟩, hxV ⟨z, hz⟩⟩
  obtain ⟨s₀, hs₀, hs₀U⟩ : ∃ s₀ > (0 : ℝ), ∀ w : W, β w < s₀ → w ∈ ⋃ i ∈ T, V i := by
    set K : Set W := (⋃ i ∈ T, V i)ᶜ with hK
    have hKc : IsCompact K := (isOpen_biUnion fun i _ => hVo i).isClosed_compl.isCompact
    rcases K.eq_empty_or_nonempty with hKe | hKne
    · refine ⟨1, one_pos, fun w _ => ?_⟩
      by_contra h
      have : w ∈ K := h
      rw [hKe] at this
      exact this
    · obtain ⟨w₀, hw₀K, hmin⟩ :=
        hKc.exists_isMinOn hKne D.contMDiff_height.continuous.continuousOn
      have hpos : 0 < β w₀ := (D.height_pos_iff_not_mem w₀).2 fun hb => hw₀K (hT hb)
      refine ⟨β w₀, hpos, fun w hw => ?_⟩
      by_contra h
      exact absurd (hmin (show w ∈ K from h)) (not_le.2 hw)
  obtain ⟨ε₁, hε₁, hε₁le⟩ := exists_pos_lower_bound_finset T ε' hε'
  set ε : ℝ := min (min ε₁ C₀.width) s₀ / 2 with hε
  have hεpos : 0 < ε := by have := C₀.width_pos; positivity
  have hεC : ε ≤ C₀.width := by
    rw [hε]; have := C₀.width_pos
    linarith [min_le_right ε₁ C₀.width, min_le_left (min ε₁ C₀.width) s₀]
  have hεi : ∀ i ∈ T, ε ≤ ε' i := fun i hi => by
    rw [hε]; have := hε' i
    linarith [hε₁le i hi, min_le_left ε₁ C₀.width, min_le_left (min ε₁ C₀.width) s₀]
  have hεs₀ : ε < s₀ := by
    rw [hε]; linarith [min_le_right (min ε₁ C₀.width) s₀]
  set C := C₀.restrictWidth ε hεpos hεC with hCdef
  have hsmooth : ContMDiffOn ((𝓡∂ (n + 1)).prod 𝓘(ℝ, ℝ)) (𝓡∂ (n + 1)) ∞ C.extendedMap
      (S ×ˢ Icc 0 ε) := by
    rintro ⟨w, t⟩ ⟨hwS, ht⟩
    obtain ⟨i, hi, hwi⟩ : ∃ i ∈ T, w ∈ V i := by
      simpa only [mem_iUnion, exists_prop] using hT hwS
    have hA : (V i ×ˢ univ : Set (W × ℝ)) ∈ 𝓝 (w, t) :=
      prod_mem_nhds ((hVo i).mem_nhds hwi) univ_mem
    refine ((hsm i (w, t) ⟨⟨hwi, hwS⟩, ⟨ht.1, ht.2.trans (hεi i hi)⟩⟩).mono_of_mem_nhdsWithin ?_ :
      ContMDiffWithinAt ((𝓡∂ (n + 1)).prod 𝓘(ℝ, ℝ)) (𝓡∂ (n + 1)) ∞ C₀.extendedMap
        (S ×ˢ Icc 0 ε) (w, t))
    filter_upwards [mem_nhdsWithin_of_mem_nhds hA, self_mem_nhdsWithin] with p hp hp'
    exact ⟨⟨hp.1, hp'.1⟩, ⟨hp'.2.1, hp'.2.2.trans (hεi i hi)⟩⟩
  have himg : ∀ w : W, w ∈ (β ⁻¹' Icc 0 ε : Set W) → ∃ p ∈ (univ : Set (↥S)) ×ˢ Icc (0 : ℝ) ε,
      C.map p = w := fun w hw => (C.image_prod_Icc.symm.subset hw : w ∈ C.map '' (univ ×ˢ Icc 0 ε))
  set foot : W → W := fun w =>
    if hw : w ∈ (β ⁻¹' Icc 0 ε : Set W) then ((himg w hw).choose.1 : W) else w with hfoot
  have hfoot_spec : ∀ w (hw : w ∈ (β ⁻¹' Icc 0 ε : Set W)), ∃ hb : foot w ∈ S,
      C.map (⟨foot w, hb⟩, β w) = w := by
    intro w hw
    have h1 : foot w = ((himg w hw).choose.1 : W) := by simp only [hfoot, dif_pos hw]
    obtain ⟨hpS, hpw⟩ := (himg w hw).choose_spec
    refine ⟨by rw [h1]; exact (himg w hw).choose.1.2, ?_⟩
    have h2 : (⟨foot w, by rw [h1]; exact (himg w hw).choose.1.2⟩ : ↥S) = (himg w hw).choose.1 :=
      Subtype.ext h1
    have h3 : β w = (himg w hw).choose.2 := by
      have := C.height_map (himg w hw).choose.1 (himg w hw).choose.2 hpS.2
      rw [Prod.mk.eta, hpw] at this
      exact this
    rw [h2, h3]
    exact hpw
  have hfoot_mem : ∀ w ∈ (β ⁻¹' Icc 0 ε : Set W), foot w ∈ S := fun w hw =>
    (hfoot_spec w hw).1
  have hc_foot : ∀ w (hw : w ∈ (β ⁻¹' Icc 0 ε : Set W)),
      C.map (⟨foot w, hfoot_mem w hw⟩, β w) = w :=
    fun w hw => (hfoot_spec w hw).2
  have huniq : ∀ w (hw : w ∈ (β ⁻¹' Icc 0 ε : Set W)) (x : ↥S), C.map (x, β w) = w →
      (x : W) = foot w := by
    intro w hw x hx
    have := C.injOn_map (⟨mem_univ _, hw⟩ : (x, β w) ∈ (univ : Set (↥S)) ×ˢ Icc (0 : ℝ) ε)
      (⟨mem_univ _, hw⟩ : ((⟨foot w, hfoot_mem w hw⟩ : ↥S), β w) ∈
        (univ : Set (↥S)) ×ˢ Icc (0 : ℝ) ε)
      (by rw [hx, hc_foot w hw])
    exact congrArg (fun p : ↥S × ℝ => (p.1 : W)) this
  have hfoot_c : ∀ x : ↥S, ∀ t ∈ Icc 0 ε, foot (C.map (x, t)) = x := by
    intro x t ht
    have hw : C.map (x, t) ∈ (β ⁻¹' Icc 0 ε : Set W) := by
      rw [mem_preimage, C.height_map x t ht]; exact ht
    refine (huniq _ hw x ?_).symm
    rw [C.height_map x t ht]
  have hfoot_smooth : ContMDiffOn (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) ∞ foot (β ⁻¹' Icc 0 ε) := by
    intro w₀ hw₀
    obtain ⟨i, hi, hwi⟩ : ∃ i ∈ T, w₀ ∈ V i := by
      simpa only [mem_iUnion, exists_prop] using hs₀U w₀ (hw₀.2.trans_lt hεs₀)
    have hVn : V i ∈ 𝓝[β ⁻¹' Icc 0 ε] w₀ := mem_nhdsWithin_of_mem_nhds ((hVo i).mem_nhds hwi)
    have heq : ∀ w ∈ V i ∩ β ⁻¹' Icc 0 ε, foot w = g i w := by
      rintro w ⟨hwV, hw⟩
      obtain ⟨hb, hcw⟩ := hgfoot i w hwV (hw.2.trans (hεi i hi))
      exact (huniq w hw ⟨g i w, hb⟩ hcw).symm
    refine (((hgs i) w₀ hwi).mono_of_mem_nhdsWithin hVn).congr_of_eventuallyEq ?_
      (heq w₀ ⟨hwi, hw₀⟩)
    filter_upwards [hVn, self_mem_nhdsWithin] with w hw hw'
    exact heq w ⟨hw, hw'⟩
  exact ⟨⟨C, hsmooth, foot, hfoot_mem, hc_foot, hfoot_c, hfoot_smooth⟩⟩

end CollarFieldData

end ClassicalDifferentialTopology.ClassicalTopology.ManifoldBoundaryCollar

end
