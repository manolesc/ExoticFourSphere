import ClassicalDifferentialTopology.ClassicalTopology.ManifoldCobordisms.VectorFieldInChart
import ClassicalDifferentialTopology.ClassicalTopology.VectorFieldFlow.GlobalFlow
import Mathlib.Geometry.Manifold.IntegralCurve.ExistUnique

open scoped Topology Manifold ContDiff NNReal
open Set Function Filter Metric
open ClassicalDifferentialTopology.ClassicalTopology.ManifoldTriad

noncomputable section

namespace ClassicalDifferentialTopology.ClassicalTopology.ManifoldBoundaryCollar

variable {n : ℕ} {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace (n + 1)) W]
  [IsManifold (𝓡∂ (n + 1)) ∞ W] [T2Space W] [CompactSpace W]

omit [IsManifold (𝓡∂ (n + 1)) ∞ W] [T2Space W] [CompactSpace W] in
lemma extChartAt_mem_halfSpace (p : W) {w : W}
    (hw : w ∈ (extChartAt (modelWithCornersEuclideanHalfSpace (n + 1)) p).source) :
    extChartAt (modelWithCornersEuclideanHalfSpace (n + 1)) p w ∈ halfSpace (n + 1) := by
  rw [halfSpace_eq_range]
  exact extChartAt_target_subset_range p
    ((extChartAt (modelWithCornersEuclideanHalfSpace (n + 1)) p).map_source hw)

theorem eqOn_of_forward_integralCurves {γ₁ γ₂ : ℝ → W} {δ : ℝ}
    (h₁c : ContinuousOn γ₁ (Icc 0 δ)) (h₂c : ContinuousOn γ₂ (Icc 0 δ)) (h0 : γ₁ 0 = γ₂ 0)
    (h₁d : ∀ t ∈ Ioo 0 δ, HasMFDerivAt 𝓘(ℝ, ℝ) (modelWithCornersEuclideanHalfSpace (n + 1)) γ₁ t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (normalizedInwardField n (γ₁ t))))
    (h₂d : ∀ t ∈ Ioo 0 δ, HasMFDerivAt 𝓘(ℝ, ℝ) (modelWithCornersEuclideanHalfSpace (n + 1)) γ₂ t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (normalizedInwardField n (γ₂ t))))
    (h₁i : ∀ t ∈ Ioo 0 δ, γ₁ t ∈ (modelWithCornersEuclideanHalfSpace (n + 1)).interior W)
    (h₂i : ∀ t ∈ Ioo 0 δ, γ₂ t ∈ (modelWithCornersEuclideanHalfSpace (n + 1)).interior W) :
    EqOn γ₁ γ₂ (Icc 0 δ) := by
  rcases lt_trichotomy δ 0 with hδ | rfl | hδ
  · intro t ht; exact absurd (ht.1.trans ht.2) (not_le.2 hδ)
  · intro t ht
    have : t = 0 := le_antisymm ht.2 ht.1
    subst this; exact h0
  have hY := contMDiff_normalizedInwardField (n := n) (W := W)
  obtain ⟨U, hUo, hxU, hUH, hcd⟩ := exists_isOpen_contDiffOn_vectorFieldInChart hY (γ₁ 0)
  obtain ⟨a, ha, haU, K, hK⟩ :=
    exists_dist_le_mul_dist_of_contDiffOn hUo hxU (extChartAt_self_mem_halfSpace (γ₁ 0)) hcd
  set V : Set W := (extChartAt (modelWithCornersEuclideanHalfSpace (n + 1)) (γ₁ 0)).source ∩
    extChartAt (modelWithCornersEuclideanHalfSpace (n + 1)) (γ₁ 0) ⁻¹'
      ball (extChartAt (modelWithCornersEuclideanHalfSpace (n + 1)) (γ₁ 0) (γ₁ 0)) a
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
  have key : EqOn (extChartAt (modelWithCornersEuclideanHalfSpace (n + 1)) (γ₁ 0) ∘ γ₁)
      (extChartAt (modelWithCornersEuclideanHalfSpace (n + 1)) (γ₁ 0) ∘ γ₂) (Icc 0 δ₁) := by
    refine eqOn_of_forall_Ioo_hasDerivAt hK ?_ ?_
      (congrArg (extChartAt (modelWithCornersEuclideanHalfSpace (n + 1)) (γ₁ 0)) h0) ?_ ?_ ?_ ?_
    · exact (continuousOn_extChartAt _).comp (h₁c.mono hsub) fun t ht => (hmemV t ht).1.1
    · exact (continuousOn_extChartAt _).comp (h₂c.mono hsub) fun t ht => (hmemV t ht).2.1
    · intro t ht
      exact hasDerivAt_extChartAt_comp_of_hasMFDerivAt (h₁d t ⟨ht.1, ht.2.trans hδ₁δ⟩)
        (by rw [← extChartAt_source (I := modelWithCornersEuclideanHalfSpace (n + 1))]
            exact (hmemV t (Ioo_subset_Icc_self ht)).1.1)
    · intro t ht
      exact hasDerivAt_extChartAt_comp_of_hasMFDerivAt (h₂d t ⟨ht.1, ht.2.trans hδ₁δ⟩)
        (by rw [← extChartAt_source (I := modelWithCornersEuclideanHalfSpace (n + 1))]
            exact (hmemV t (Ioo_subset_Icc_self ht)).2.1)
    · intro t ht
      obtain ⟨hs, hb⟩ := (hmemV t (Ioo_subset_Icc_self ht)).1
      exact ⟨ball_subset_closedBall hb, extChartAt_mem_halfSpace _ hs⟩
    · intro t ht
      obtain ⟨hs, hb⟩ := (hmemV t (Ioo_subset_Icc_self ht)).2
      exact ⟨ball_subset_closedBall hb, extChartAt_mem_halfSpace _ hs⟩
  have key' : EqOn γ₁ γ₂ (Icc 0 δ₁) := fun t ht =>
    (extChartAt (modelWithCornersEuclideanHalfSpace (n + 1)) (γ₁ 0)).injOn
      (hmemV t ht).1.1 (hmemV t ht).2.1 (key ht)
  have ht₀ : δ₁ / 2 ∈ Ioo 0 δ := ⟨by linarith, by linarith⟩
  have hIoo : EqOn γ₁ γ₂ (Ioo 0 δ) :=
    isMIntegralCurveOn_Ioo_eqOn_of_contMDiff ht₀ (fun t ht => h₁i t ht)
      (hY.of_le (by exact_mod_cast le_top)) (fun t ht => (h₁d t ht).hasMFDerivWithinAt)
      (fun t ht => (h₂d t ht).hasMFDerivWithinAt) (key' ⟨by linarith, by linarith⟩)
  exact hIoo.of_subset_closure h₁c h₂c Ioo_subset_Icc_self (by rw [closure_Ioo hδ.ne])

variable (n) in
structure LocalCollar (z : W) where
  domain : Set W
  sweptNeighborhood : Set W
  time : ℝ
  flow : W → ℝ → W
  isOpen_domain : IsOpen domain
  isOpen_sweptNeighborhood : IsOpen sweptNeighborhood
  mem_sweptNeighborhood : z ∈ sweptNeighborhood
  sweptNeighborhood_subset_domain : sweptNeighborhood ⊆ domain
  time_pos : 0 < time
  flow_zero : ∀ w ∈ domain, flow w 0 = w
  continuousOn_flow : ContinuousOn (fun p : W × ℝ => flow p.1 p.2) (domain ×ˢ Icc 0 time)
  flow_mem_interior : ∀ w ∈ domain, ∀ t ∈ Ioc 0 time,
    flow w t ∈ (modelWithCornersEuclideanHalfSpace (n + 1)).interior W
  hasMFDerivAt_flow : ∀ w ∈ domain, ∀ t ∈ Ioo 0 time,
    HasMFDerivAt 𝓘(ℝ, ℝ) (modelWithCornersEuclideanHalfSpace (n + 1)) (flow w) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (normalizedInwardField n (flow w t)))
  boundaryDefiningFunction_flow : ∀ w ∈ domain, ∀ t ∈ Icc 0 time, boundaryDefiningFunction n (flow w t) = boundaryDefiningFunction n w + t
  exists_mem_boundary_flow_eq : ∀ w ∈ sweptNeighborhood, 0 < boundaryDefiningFunction n w → boundaryDefiningFunction n w ≤ time →
    ∃ x ∈ domain, x ∈ (modelWithCornersEuclideanHalfSpace (n + 1)).boundary W ∧
      flow x (boundaryDefiningFunction n w) = w

lemma boundaryDefiningFunction_eq_add_of_integralCurve {γ : ℝ → W} {a b : ℝ} (hab : a ≤ b) (hγc : ContinuousOn γ (Icc a b))
    (hγd : ∀ t ∈ Ioo a b, HasMFDerivAt 𝓘(ℝ, ℝ) (modelWithCornersEuclideanHalfSpace (n + 1)) γ t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (normalizedInwardField n (γ t))))
    (hN : ∀ t ∈ Ioo a b, directionalDeriv (boundaryDefiningFunction n) (γ t) (normalizedInwardField n (γ t)) = 1) :
    boundaryDefiningFunction n (γ b) = boundaryDefiningFunction n (γ a) + (b - a) := by
  refine eq_add_sub_of_hasDerivAt_one (g := boundaryDefiningFunction n ∘ γ) hab
    (contMDiff_boundaryDefiningFunction.continuous.comp_continuousOn hγc) fun t ht => ?_
  have := hasDerivAt_comp_directionalDeriv_of_hasMFDerivAt
    ((contMDiff_boundaryDefiningFunction (n := n) (W := W)).mdifferentiableAt (by simp))
    (hγd t ht)
  rwa [hN t ht] at this

theorem nonempty_localCollar {z : W}
    (hz : z ∈ (modelWithCornersEuclideanHalfSpace (n + 1)).boundary W) :
    Nonempty (LocalCollar n z) := by
  have hY := contMDiff_normalizedInwardField (n := n) (W := W)
  set e := extChartAt (modelWithCornersEuclideanHalfSpace (n + 1)) z with he
  set F := vectorFieldInChart z (normalizedInwardField n) with hF
  have hx₀ : e z ∈ halfSpace (n + 1) := extChartAt_self_mem_halfSpace z
  obtain ⟨U₁, hU₁o, hzU₁, hU₁H, hcd⟩ := exists_isOpen_contDiffOn_vectorFieldInChart hY z
  obtain ⟨U₂, hU₂o, hzU₂, hU₂t, c, hc, hcF⟩ :=
    exists_isOpen_vectorFieldInChart_apply_zero_ge hY (normalCoord_normalizedInwardField_pos hz)
  have hN : {x : W | directionalDeriv (boundaryDefiningFunction n) x (normalizedInwardField n x) = 1} ∈ 𝓝 z :=
    mem_nhdsSet_iff_forall.1 (eventually_directionalDeriv_normalizedInwardField_eq_one (n := n) (W := W)) z hz
  have hN' : e.symm ⁻¹' {x : W | directionalDeriv (boundaryDefiningFunction n) x (normalizedInwardField n x) = 1}
      ∈ 𝓝 (e z) := by
    refine (continuousAt_extChartAt_symm z).preimage_mem_nhds ?_
    rwa [extChartAt_to_inv]
  obtain ⟨ρ, hρ, hρN⟩ := Metric.mem_nhds_iff.1 hN'
  set U : Set (EuclideanSpace ℝ (Fin (n + 1))) := U₁ ∩ U₂ ∩ ball (e z) ρ with hU
  have hUo : IsOpen U := (hU₁o.inter hU₂o).inter isOpen_ball
  have hzU : e z ∈ U := ⟨⟨hzU₁, hzU₂⟩, mem_ball_self hρ⟩
  obtain ⟨a, ha, haU, K, hK⟩ := exists_dist_le_mul_dist_of_contDiffOn hUo hzU hx₀
    (hcd.mono (inter_subset_inter_left _ fun y hy => hy.1.1))
  have htarget : closedBall (e z) a ∩ halfSpace (n + 1) ⊆ e.target := fun y hy =>
    hU₁H ▸ ⟨(haU hy.1).1.1, hy.2⟩
  have hcF' : ∀ y ∈ closedBall (e z) (a : ℝ) ∩ halfSpace (n + 1), c ≤ F y 0 := fun y hy =>
    hcF y ⟨(haU hy.1).1.2, hy.2⟩
  have hNa : ∀ y ∈ closedBall (e z) (a : ℝ),
      directionalDeriv (boundaryDefiningFunction n) (e.symm y) (normalizedInwardField n (e.symm y)) = 1 :=
    fun y hy => hρN (haU hy).2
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
  have hφint : ∀ w ∈ V, ∀ t ∈ Ioc 0 ε,
      φ w t ∈ (modelWithCornersEuclideanHalfSpace (n + 1)).interior W := by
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
      rw [← extChartAt_source (I := modelWithCornersEuclideanHalfSpace (n + 1))]
      exact e.map_target hyt
    have := (extChartAt_apply_zero_pos_iff (p := z) hsrc).1
    rw [e.right_inv hyt] at this
    exact this hpos
  have hφd : ∀ w ∈ V, ∀ t ∈ Ioo 0 ε,
      HasMFDerivAt 𝓘(ℝ, ℝ) (modelWithCornersEuclideanHalfSpace (n + 1)) (φ w) t
        ((1 : ℝ →L[ℝ] ℝ).smulRight (normalizedInwardField n (φ w t))) := by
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
    exact ClassicalDifferentialTopology.ClassicalTopology.VectorFieldFlow.hasMFDerivAt_extChartAt_symm_comp
      (X := normalizedInwardField n) (x₀ := z) hderiv hmem
  have hφc : ContinuousOn (fun p : W × ℝ => φ p.1 p.2) (V ×ˢ Icc 0 ε) := by
    have h1 : ContinuousOn (fun p : W × ℝ => ((e p.1, p.2) : EuclideanSpace ℝ (Fin (n + 1)) × ℝ))
        (V ×ˢ Icc 0 ε) :=
      ((continuousOn_extChartAt z).comp continuousOn_fst fun p hp => hp.1.1).prodMk continuousOn_snd
    refine (continuousOn_extChartAt_symm z).comp (hΦc.comp h1 fun p hp => ?_) fun p hp => ?_
    · exact ⟨hVin p.1 hp.1, ⟨hp.2.1, hp.2.2.trans hεf'⟩⟩
    · exact htarget ((hΦV p.1 hp.1).2.1 p.2 ⟨hp.2.1, hp.2.2.trans hεf'⟩)
  have hφ0 : ∀ w ∈ V, φ w 0 = w := fun w hw => by
    simp only [hφ, (hΦV w hw).1]; exact e.left_inv hw.1
  have hφβ : ∀ w ∈ V, ∀ t ∈ Icc 0 ε,
      boundaryDefiningFunction n (φ w t) = boundaryDefiningFunction n w + t := by
    intro w hw t ht
    have hcw : ContinuousOn (φ w) (Icc 0 t) :=
      (continuousOn_extChartAt_symm z).comp
        (hΦc.comp ((continuousOn_const (c := e w)).prodMk continuousOn_id) fun s hs =>
          ⟨hVin w hw, ⟨hs.1, (hs.2.trans ht.2).trans hεf'⟩⟩)
        fun s hs => htarget ((hΦV w hw).2.1 s ⟨hs.1, (hs.2.trans ht.2).trans hεf'⟩)
    have := boundaryDefiningFunction_eq_add_of_integralCurve ht.1 hcw (fun s hs => hφd w hw s ⟨hs.1, hs.2.trans_le ht.2⟩)
      fun s hs => hNa _ ((hΦV w hw).2.1 s ⟨hs.1.le, (hs.2.le.trans ht.2).trans hεf'⟩).1
    rwa [hφ0 w hw, sub_zero] at this
  have hreach : ∀ w ∈ O, 0 < boundaryDefiningFunction n w → boundaryDefiningFunction n w ≤ ε →
      ∃ x ∈ V, x ∈ (modelWithCornersEuclideanHalfSpace (n + 1)).boundary W ∧
        φ x (boundaryDefiningFunction n w) = w := by
    intro w hw hβpos hβle
    set s : ℝ := boundaryDefiningFunction n w with hs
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
    have hwint : w ∈ (modelWithCornersEuclideanHalfSpace (n + 1)).interior W := by
      rw [← ModelWithCorners.compl_boundary, mem_compl_iff]
      exact (boundaryDefiningFunction_pos_iff w).1 hβpos
    have hu0 : 0 < u 0 := by
      show 0 < α (y, 0) 0
      rw [hα0]
      exact (extChartAt_apply_zero_pos_iff (p := z)
        (by rwa [← extChartAt_source (I := modelWithCornersEuclideanHalfSpace (n + 1))])).2 hwint
    have hseg : ∀ τ ∈ Ico (-s) 0, (∀ t ∈ Ioc τ 0, 0 < u t) →
        boundaryDefiningFunction n w = boundaryDefiningFunction n (e.symm (α (y, τ))) - τ := by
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
      have hγd : ∀ t ∈ Ioo τ 0, HasMFDerivAt 𝓘(ℝ, ℝ) (modelWithCornersEuclideanHalfSpace (n + 1))
          (fun t => e.symm (α (y, t))) t
          ((1 : ℝ →L[ℝ] ℝ).smulRight (normalizedInwardField n (e.symm (α (y, t))))) := by
        intro t ht
        have ht' : t ∈ Icc (-εb) εb := hIcc (hIτ (Ioo_subset_Icc_self ht))
        have hut : 0 < u t := hpos t ⟨ht.1, ht.2.le⟩
        have hH : α (y, t) ∈ halfSpace (n + 1) := mem_halfSpace.2 hut.le
        have hderiv : HasDerivAt (fun s => α (y, s)) (F (α (y, t))) t := by
          have h1 : -εb < t := by linarith [ht.1, hτ.1, hsεb, hεb]
          have h2 : t < εb := by linarith [ht.2, hεb]
          have := (hαd t ht').hasDerivAt (Icc_mem_nhds h1 h2)
          simpa only [comp_apply, halfSpaceRetraction_of_mem hH] using this
        exact ClassicalDifferentialTopology.ClassicalTopology.VectorFieldFlow.hasMFDerivAt_extChartAt_symm_comp
          (X := normalizedInwardField n) (x₀ := z) hderiv
          (mem_interior_extChartAt_target (htarget ⟨hαm t ht', hH⟩) hut)
      have h0' : e.symm (α (y, 0)) = w := by rw [hα0]; exact e.left_inv hws
      have := boundaryDefiningFunction_eq_add_of_integralCurve (γ := fun t => e.symm (α (y, t))) hτ.2.le hγc hγd fun t ht =>
        hNa _ (hαm t (hIcc (hIτ (Ioo_subset_Icc_self ht))))
      simp only [zero_sub] at this
      rw [h0'] at this
      linarith
    have hzero : ∃ t ∈ Icc (-s) 0, u t ≤ 0 := by
      by_contra hne
      push Not at hne
      have h1 := hseg (-s) ⟨le_rfl, by linarith⟩ fun t ht => hne t ⟨ht.1.le, ht.2⟩
      have hβ0 : boundaryDefiningFunction n (e.symm (α (y, -s))) = 0 := by rw [hs] at h1 ⊢; linarith
      have hbd : e.symm (α (y, -s)) ∈ (modelWithCornersEuclideanHalfSpace (n + 1)).boundary W :=
        (boundaryDefiningFunction_eq_zero_iff _).1 hβ0
      have hm : α (y, -s) ∈ e.target :=
        htarget ⟨hαm (-s) (hIcc ⟨le_rfl, by linarith⟩),
          mem_halfSpace.2 (hne (-s) ⟨le_rfl, by linarith⟩).le⟩
      have := (extChartAt_symm_mem_boundary_iff hm).1 hbd
      exact absurd this (hne (-s) ⟨le_rfl, by linarith⟩).ne'
    obtain ⟨τ, hτ, huτ, hpos⟩ := exists_last_zero huc hu0 hzero
    have h1 := hseg τ hτ hpos
    have hτm : α (y, τ) ∈ e.target :=
      htarget ⟨hαm τ (hIcc ⟨hτ.1, hτ.2.le⟩), mem_halfSpace.2 huτ.ge⟩
    have hbd : e.symm (α (y, τ)) ∈ (modelWithCornersEuclideanHalfSpace (n + 1)).boundary W :=
      (extChartAt_symm_mem_boundary_iff hτm).2 huτ
    have hβ0 : boundaryDefiningFunction n (e.symm (α (y, τ))) = 0 :=
      (boundaryDefiningFunction_eq_zero_iff _).2 hbd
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
    show e.symm (Φ (e x, boundaryDefiningFunction n w)) = w
    rw [hex, ← hs, hend, hy, e.left_inv hws]
  have hzO : z ∈ O := ⟨mem_extChartAt_source z, mem_ball_self (by positivity)⟩
  have hOV : O ⊆ V := fun w hw => ⟨hw.1, mem_ball.2 ((mem_ball.1 hw.2).trans_le (by
    have : (0 : ℝ) ≤ a := a.2
    linarith))⟩
  exact ⟨⟨V, O, ε, φ, hVo, hOo, hzO, hOV, hεpos, hφ0, hφc, hφint, hφd, hφβ, hreach⟩⟩

private theorem exists_pos_le_forall_mem_finset {ι : Type*} (T : Finset ι) (ε : ι → ℝ)
    (hε : ∀ i, 0 < ε i) : ∃ ε₁ > (0 : ℝ), ∀ i ∈ T, ε₁ ≤ ε i := by
  rcases T.eq_empty_or_nonempty with h | h
  · exact ⟨1, one_pos, by simp [h]⟩
  · obtain ⟨i, hi, hi'⟩ := T.exists_mem_eq_inf' h ε
    exact ⟨T.inf' h ε, hi' ▸ hε i, fun i hi => T.inf'_le ε hi⟩

variable (n W) in
structure BoundaryFlowEmbedding where
  width : ℝ
  map : ManifoldBoundary n W × ℝ → W
  width_pos : 0 < width
  map_apply_zero : ∀ x, map (x, 0) = x
  continuousOn_map : ContinuousOn map (univ ×ˢ Icc 0 width)
  map_mem_interior : ∀ x, ∀ t ∈ Ioc 0 width,
    map (x, t) ∈ (modelWithCornersEuclideanHalfSpace (n + 1)).interior W
  hasMFDerivAt_map : ∀ x, ∀ t ∈ Ioo 0 width,
    HasMFDerivAt 𝓘(ℝ, ℝ) (modelWithCornersEuclideanHalfSpace (n + 1)) (fun s => map (x, s)) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (normalizedInwardField n (map (x, t))))
  boundaryDefiningFunction_map : ∀ x, ∀ t ∈ Icc 0 width, boundaryDefiningFunction n (map (x, t)) = t
  injOn_map : InjOn map (univ ×ˢ Icc 0 width)
  image_Icc_eq_preimage : map '' (univ ×ˢ Icc 0 width) = boundaryDefiningFunction n ⁻¹' Icc 0 width
  image_map_prod_Ico : map '' (univ ×ˢ Ico 0 width) = boundaryDefiningFunction n ⁻¹' Ico 0 width

theorem nonempty_collar : Nonempty (BoundaryFlowEmbedding n W) := by
  classical
  let L : (x : ManifoldBoundary n W) → LocalCollar n (x : W) := fun x => (nonempty_localCollar (n := n) x.2).some
  have hcov : (modelWithCornersEuclideanHalfSpace (n + 1)).boundary W ⊆
      ⋃ x : ManifoldBoundary n W, (L x).sweptNeighborhood := fun z hz =>
    mem_iUnion.2 ⟨⟨z, hz⟩, (L ⟨z, hz⟩).mem_sweptNeighborhood⟩
  obtain ⟨T, hT⟩ := isClosed_boundary.isCompact.elim_finite_subcover (fun x => (L x).sweptNeighborhood)
    (fun x => (L x).isOpen_sweptNeighborhood) hcov
  obtain ⟨s₀, hs₀, hs₀U⟩ : ∃ s₀ > (0 : ℝ), ∀ w : W, boundaryDefiningFunction n w < s₀ →
      w ∈ ⋃ i ∈ T, (L i).sweptNeighborhood := by
    set C : Set W := (⋃ i ∈ T, (L i).sweptNeighborhood)ᶜ with hC
    have hCc : IsCompact C :=
      (isOpen_biUnion fun i _ => (L i).isOpen_sweptNeighborhood).isClosed_compl.isCompact
    rcases C.eq_empty_or_nonempty with hCe | hCne
    · refine ⟨1, one_pos, fun w _ => ?_⟩
      by_contra h
      have : w ∈ C := h
      rw [hCe] at this
      exact this
    · obtain ⟨w₀, hw₀C, hmin⟩ :=
        hCc.exists_isMinOn hCne
          (contMDiff_boundaryDefiningFunction (n := n) (W := W)).continuous.continuousOn
      have hpos : 0 < boundaryDefiningFunction n w₀ :=
        (boundaryDefiningFunction_pos_iff w₀).2 fun hb => hw₀C (hT hb)
      refine ⟨boundaryDefiningFunction n w₀, hpos, fun w hw => ?_⟩
      by_contra h
      exact absurd (hmin (show w ∈ C from h)) (not_le.2 hw)
  obtain ⟨ε₁, hε₁, hε₁le⟩ := exists_pos_le_forall_mem_finset T (fun i => (L i).time) fun i => (L i).time_pos
  set ε : ℝ := min ε₁ s₀ / 2 with hε
  have hεpos : 0 < ε := by positivity
  have hεL : ∀ i ∈ T, 2 * ε ≤ (L i).time := fun i hi => by
    rw [hε]; linarith [hε₁le i hi, min_le_left ε₁ s₀]
  have hεs₀ : 2 * ε ≤ s₀ := by rw [hε]; linarith [min_le_right ε₁ s₀]
  have hidx : ∀ x : ManifoldBoundary n W, ∃ i ∈ T, (x : W) ∈ (L i).sweptNeighborhood := fun x => by
    simpa only [mem_iUnion, exists_prop] using hT x.2
  choose idx hidxT hidxO using hidx
  set c : ManifoldBoundary n W × ℝ → W := fun p => (L (idx p.1)).flow p.1 p.2 with hc
  have hβx : ∀ x : ManifoldBoundary n W, boundaryDefiningFunction n (x : W) = 0 := fun x =>
    (boundaryDefiningFunction_eq_zero_iff _).2 x.2
  have hcontφ : ∀ (i : ManifoldBoundary n W) (w : W), w ∈ (L i).domain →
      ContinuousOn ((L i).flow w) (Icc 0 (L i).time) :=
    fun i w hw => (L i).continuousOn_flow.comp ((continuousOn_const (c := w)).prodMk continuousOn_id)
      fun t ht => ⟨hw, ht⟩
  have hagree : ∀ (x : ManifoldBoundary n W) (i : ManifoldBoundary n W), (x : W) ∈ (L i).domain →
      ∀ t ∈ Icc 0 (min (L i).time (L (idx x)).time), (L i).flow x t = c (x, t) := by
    intro x i hxi t ht
    have hxj : (x : W) ∈ (L (idx x)).domain := (L (idx x)).sweptNeighborhood_subset_domain (hidxO x)
    refine eqOn_of_forward_integralCurves (δ := min (L i).time (L (idx x)).time)
      ((hcontφ i x hxi).mono (Icc_subset_Icc_right (min_le_left _ _)))
      ((hcontφ (idx x) x hxj).mono (Icc_subset_Icc_right (min_le_right _ _)))
      (by rw [(L i).flow_zero x hxi, (L (idx x)).flow_zero x hxj])
      (fun s hs => (L i).hasMFDerivAt_flow x hxi s ⟨hs.1, hs.2.trans_le (min_le_left _ _)⟩)
      (fun s hs => (L (idx x)).hasMFDerivAt_flow x hxj s ⟨hs.1, hs.2.trans_le (min_le_right _ _)⟩)
      (fun s hs => (L i).flow_mem_interior x hxi s ⟨hs.1, hs.2.le.trans (min_le_left _ _)⟩)
      (fun s hs => (L (idx x)).flow_mem_interior x hxj s ⟨hs.1, hs.2.le.trans (min_le_right _ _)⟩) ht
  have hεidx : ∀ x : ManifoldBoundary n W, ε ≤ (L (idx x)).time := fun x => by linarith [hεL (idx x) (hidxT x)]
  have hc0 : ∀ x : ManifoldBoundary n W, c (x, 0) = x := fun x =>
    (L (idx x)).flow_zero x ((L (idx x)).sweptNeighborhood_subset_domain (hidxO x))
  have hcβ : ∀ x : ManifoldBoundary n W, ∀ t ∈ Icc 0 ε, boundaryDefiningFunction n (c (x, t)) = t := fun x t ht => by
    have := (L (idx x)).boundaryDefiningFunction_flow x ((L (idx x)).sweptNeighborhood_subset_domain (hidxO x)) t ⟨ht.1, ht.2.trans (hεidx x)⟩
    rw [hβx x, zero_add] at this
    exact this
  have hcint : ∀ x : ManifoldBoundary n W, ∀ t ∈ Ioc 0 ε,
      c (x, t) ∈ (modelWithCornersEuclideanHalfSpace (n + 1)).interior W := fun x t ht =>
    (L (idx x)).flow_mem_interior x ((L (idx x)).sweptNeighborhood_subset_domain (hidxO x)) t ⟨ht.1, ht.2.trans (hεidx x)⟩
  have hcd : ∀ x : ManifoldBoundary n W, ∀ t ∈ Ioo 0 ε,
      HasMFDerivAt 𝓘(ℝ, ℝ) (modelWithCornersEuclideanHalfSpace (n + 1)) (fun s => c (x, s)) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (normalizedInwardField n (c (x, t)))) := fun x t ht =>
    (L (idx x)).hasMFDerivAt_flow x ((L (idx x)).sweptNeighborhood_subset_domain (hidxO x)) t ⟨ht.1, ht.2.trans_le (hεidx x)⟩
  have hccont : ContinuousOn c (univ ×ˢ Icc 0 ε) := by
    rintro ⟨x₀, t₀⟩ ⟨-, ht₀⟩
    set i₀ := idx x₀
    have hA : {p : ManifoldBoundary n W × ℝ | (p.1 : W) ∈ (L i₀).domain} ∈ 𝓝 (x₀, t₀) :=
      ((L i₀).isOpen_domain.preimage (continuous_subtype_val.comp continuous_fst)).mem_nhds
        ((L i₀).sweptNeighborhood_subset_domain (hidxO x₀))
    have heq : c =ᶠ[𝓝[univ ×ˢ Icc 0 ε] (x₀, t₀)] fun p => (L i₀).flow p.1 p.2 := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds hA, self_mem_nhdsWithin] with p hp hp'
      exact (hagree p.1 i₀ hp p.2 ⟨hp'.2.1, le_min (hp'.2.2.trans (by linarith [hεL i₀ (hidxT x₀)]))
        (hp'.2.2.trans (hεidx p.1))⟩).symm
    have hφc : ContinuousWithinAt (fun p : ManifoldBoundary n W × ℝ => (L i₀).flow p.1 p.2) (univ ×ˢ Icc 0 ε)
        (x₀, t₀) := by
      have h1 : ContinuousWithinAt (fun p : ManifoldBoundary n W × ℝ => ((p.1 : W), p.2))
          ({p : ManifoldBoundary n W × ℝ | (p.1 : W) ∈ (L i₀).domain} ∩ univ ×ˢ Icc 0 ε) (x₀, t₀) :=
        ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd).continuousWithinAt
      have hg : ContinuousWithinAt (fun q : W × ℝ => (L i₀).flow q.1 q.2)
          ((L i₀).domain ×ˢ Icc 0 (L i₀).time) ((x₀ : W), t₀) :=
        (L i₀).continuousOn_flow ((x₀ : W), t₀) ⟨(L i₀).sweptNeighborhood_subset_domain (hidxO x₀),
          ⟨ht₀.1, ht₀.2.trans (by linarith [hεL i₀ (hidxT x₀)])⟩⟩
      have h2 := ContinuousWithinAt.comp (f := fun p : ManifoldBoundary n W × ℝ => ((p.1 : W), p.2))
        (x := (x₀, t₀)) hg h1
        (fun p hp => ⟨hp.1, ⟨hp.2.2.1, hp.2.2.2.trans (by linarith [hεL i₀ (hidxT x₀)])⟩⟩)
      exact (h2.mono_of_mem_nhdsWithin (inter_mem (mem_nhdsWithin_of_mem_nhds hA)
        self_mem_nhdsWithin))
    exact hφc.congr_of_eventuallyEq heq (by simp only [hc, i₀])
  have hcinj : InjOn c (univ ×ˢ Icc 0 ε) := by
    rintro ⟨x, t⟩ ⟨-, ht⟩ ⟨x', t'⟩ ⟨-, ht'⟩ h
    dsimp only at ht ht' h
    have htt : t = t' := by
      rw [← hcβ x t ht, ← hcβ x' t' ht']; exact congrArg (boundaryDefiningFunction n) h
    subst htt
    suffices hx : (x : W) = x' by rw [Subtype.ext hx]
    rcases ht.1.eq_or_lt with h0 | h0
    · rw [← h0] at h; rwa [hc0, hc0] at h
    · have hcc : ∀ y : ManifoldBoundary n W, ContinuousOn (fun s => c (y, s)) (Icc 0 (2 * ε)) := fun y =>
        (hcontφ (idx y) y ((L (idx y)).sweptNeighborhood_subset_domain (hidxO y))).mono
          (Icc_subset_Icc_right (hεL (idx y) (hidxT y)))
      have hIoo : EqOn (fun s => c (x, s)) (fun s => c (x', s)) (Ioo 0 (2 * ε)) := by
        refine isMIntegralCurveOn_Ioo_eqOn_of_contMDiff (t₀ := t) ⟨h0, by linarith [ht.2]⟩
          (fun s hs => (L (idx x)).flow_mem_interior x ((L (idx x)).sweptNeighborhood_subset_domain (hidxO x)) s
            ⟨hs.1, hs.2.le.trans (hεL _ (hidxT x))⟩)
          (contMDiff_normalizedInwardField.of_le (by exact_mod_cast le_top)) ?_ ?_ h
        · exact fun s hs => ((L (idx x)).hasMFDerivAt_flow x ((L (idx x)).sweptNeighborhood_subset_domain (hidxO x)) s
            ⟨hs.1, hs.2.trans_le (hεL _ (hidxT x))⟩).hasMFDerivWithinAt
        · exact fun s hs => ((L (idx x')).hasMFDerivAt_flow x' ((L (idx x')).sweptNeighborhood_subset_domain (hidxO x')) s
            ⟨hs.1, hs.2.trans_le (hεL _ (hidxT x'))⟩).hasMFDerivWithinAt
      have hIcc := hIoo.of_subset_closure (hcc x) (hcc x') Ioo_subset_Icc_self
        (by rw [closure_Ioo (by linarith : (0 : ℝ) ≠ 2 * ε)])
      have := hIcc (left_mem_Icc.2 (by linarith))
      simp only at this
      rwa [hc0, hc0] at this
  have hreach : ∀ w : W, boundaryDefiningFunction n w ≤ ε →
      ∃ x : ManifoldBoundary n W, c (x, boundaryDefiningFunction n w) = w := by
    intro w hw
    obtain ⟨i, hi, hwO⟩ : ∃ i ∈ T, w ∈ (L i).sweptNeighborhood := by
      simpa only [mem_iUnion, exists_prop] using hs₀U w (by linarith)
    rcases (boundaryDefiningFunction_nonneg (n := n) w).eq_or_lt with h0 | hpos
    · have hwb : w ∈ (modelWithCornersEuclideanHalfSpace (n + 1)).boundary W :=
        (boundaryDefiningFunction_eq_zero_iff w).1 h0.symm
      exact ⟨⟨w, hwb⟩, by rw [← h0]; exact hc0 ⟨w, hwb⟩⟩
    · obtain ⟨x₀, hx₀V, hx₀b, hx₀⟩ := (L i).exists_mem_boundary_flow_eq w hwO hpos (by linarith [hεL i hi])
      refine ⟨⟨x₀, hx₀b⟩, ?_⟩
      rw [← hagree ⟨x₀, hx₀b⟩ i hx₀V (boundaryDefiningFunction n w) ⟨hpos.le,
        le_min (by linarith [hεL i hi]) (hw.trans (hεidx _))⟩]
      exact hx₀
  have himIcc : c '' (univ ×ˢ Icc 0 ε) = boundaryDefiningFunction n ⁻¹' Icc 0 ε := by
    refine Subset.antisymm ?_ fun w hw => ?_
    · rintro _ ⟨⟨x, t⟩, ⟨-, ht⟩, rfl⟩
      rw [mem_preimage, hcβ x t ht]; exact ht
    · obtain ⟨x, hx⟩ := hreach w hw.2
      exact ⟨(x, boundaryDefiningFunction n w), ⟨mem_univ _, hw⟩, hx⟩
  have himIco : c '' (univ ×ˢ Ico 0 ε) = boundaryDefiningFunction n ⁻¹' Ico 0 ε := by
    refine Subset.antisymm ?_ fun w hw => ?_
    · rintro _ ⟨⟨x, t⟩, ⟨-, ht⟩, rfl⟩
      rw [mem_preimage, hcβ x t (Ico_subset_Icc_self ht)]; exact ht
    · obtain ⟨x, hx⟩ := hreach w hw.2.le
      exact ⟨(x, boundaryDefiningFunction n w), ⟨mem_univ _, hw⟩, hx⟩
  exact ⟨⟨ε, c, hεpos, hc0, hccont, hcint, hcd, hcβ, hcinj, himIcc, himIco⟩⟩

namespace BoundaryFlowEmbedding

variable (C : BoundaryFlowEmbedding n W)

lemma isOpen_preimage_Ico : IsOpen (boundaryDefiningFunction n ⁻¹' Ico 0 C.width : Set W) := by
  have : (boundaryDefiningFunction n ⁻¹' Ico 0 C.width : Set W) = boundaryDefiningFunction n ⁻¹' Iio C.width := by
    ext w; simp [boundaryDefiningFunction_nonneg w]
  rw [this]
  exact isOpen_Iio.preimage (contMDiff_boundaryDefiningFunction (n := n) (W := W)).continuous

theorem isClosedEmbedding_map_Icc :
    Topology.IsClosedEmbedding (fun p : ManifoldBoundary n W × Icc (0 : ℝ) C.width => C.map (p.1, p.2)) :=
  Continuous.isClosedEmbedding
    (C.continuousOn_map.comp_continuous
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
      fun p => ⟨mem_univ _, p.2.2⟩)
    fun p q h => by
      obtain ⟨h1, h2⟩ := Prod.mk.inj (C.injOn_map ⟨mem_univ _, p.2.2⟩ ⟨mem_univ _, q.2.2⟩ h)
      exact Prod.ext h1 (Subtype.ext h2)

def homeomorph : ManifoldBoundary n W × Ico (0 : ℝ) C.width ≃ₜ ↥(boundaryDefiningFunction n ⁻¹' Ico 0 C.width : Set W) :=
  have hι : Topology.IsEmbedding
      (Prod.map id (inclusion Ico_subset_Icc_self) :
        ManifoldBoundary n W × Ico (0 : ℝ) C.width → ManifoldBoundary n W × Icc (0 : ℝ) C.width) :=
    Topology.IsEmbedding.id.prodMap (Topology.IsEmbedding.inclusion Ico_subset_Icc_self)
  have hG := C.isClosedEmbedding_map_Icc.isEmbedding.comp hι
  have hrange : range ((fun p : ManifoldBoundary n W × Icc (0 : ℝ) C.width => C.map (p.1, p.2)) ∘
      Prod.map id (inclusion Ico_subset_Icc_self)) =
      (boundaryDefiningFunction n ⁻¹' Ico 0 C.width : Set W) := by
    rw [← C.image_map_prod_Ico]
    ext w
    constructor
    · rintro ⟨⟨x, t⟩, rfl⟩
      exact ⟨(x, (t : ℝ)), ⟨mem_univ _, t.2⟩, rfl⟩
    · rintro ⟨⟨x, t⟩, ⟨-, ht⟩, rfl⟩
      exact ⟨(x, ⟨t, ht⟩), rfl⟩
  hG.toHomeomorph.trans (Homeomorph.setCongr hrange)

@[simp] lemma homeomorph_apply_coe (p : ManifoldBoundary n W × Ico (0 : ℝ) C.width) :
    (C.homeomorph p : W) = C.map (p.1, p.2) := rfl

end BoundaryFlowEmbedding

end ClassicalDifferentialTopology.ClassicalTopology.ManifoldBoundaryCollar

end
