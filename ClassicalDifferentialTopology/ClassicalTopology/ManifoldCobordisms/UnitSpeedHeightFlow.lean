import ClassicalDifferentialTopology.ClassicalTopology.ManifoldCobordisms.ProductStructureOfFlow

open scoped Topology Manifold ContDiff NNReal
open Set Function Filter Metric
open ClassicalDifferentialTopology.ClassicalTopology.ManifoldTriad

noncomputable section

namespace ClassicalDifferentialTopology.ClassicalTopology.ManifoldBoundaryCollar

variable {n : ℕ} {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace (n + 1)) W]
  [IsManifold (𝓡∂ (n + 1)) ∞ W] [T2Space W] [CompactSpace W]

namespace LocalChartFlow

variable {Y : (x : W) → TangentSpace (𝓡∂ (n + 1)) x} {z : W}

omit [IsManifold (𝓡∂ (n + 1)) ∞ W] [T2Space W] [CompactSpace W] in
def neg (B : LocalChartFlow Y z) : LocalChartFlow (fun w => -Y w) z where
  radius := B.radius
  solution := fun p => B.solution (p.1, -p.2)
  radius_pos := B.radius_pos
  contDiffOn := by
    have h : ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin (n + 1)) × ℝ =>
        ((p.1, -p.2) : EuclideanSpace ℝ (Fin (n + 1)) × ℝ)) :=
      contDiff_fst.prodMk contDiff_snd.neg
    refine B.contDiffOn.comp h.contDiffOn fun p hp => ⟨hp.1, ?_⟩
    simp only [mem_Ioo] at hp ⊢
    exact ⟨by linarith [hp.2.2], by linarith [hp.2.1]⟩
  apply_zero x hx := by simp only [neg_zero]; exact B.apply_zero x hx
  mem_target_of_mem_halfSpace x hx t ht hH := B.mem_target_of_mem_halfSpace x hx (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩ hH
  hasDerivAt x hx t ht hH := by
    have h := B.hasDerivAt x hx (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩ hH
    have := h.scomp t (hasDerivAt_neg t)
    rw [neg_one_smul ℝ] at this
    rw [vectorFieldInChart_neg]
    exact this

end LocalChartFlow

omit [T2Space W] [CompactSpace W] in
theorem exists_flowBox_image_subset_of_mem_interior {Y : (x : W) → TangentSpace (𝓡∂ (n + 1)) x}
    (hY : ContMDiff (modelWithCornersEuclideanHalfSpace (n + 1))
      (modelWithCornersEuclideanHalfSpace (n + 1)).tangent ∞
      (fun x => (⟨x, Y x⟩ : TangentBundle (modelWithCornersEuclideanHalfSpace (n + 1)) W))) {z : W}
    (hz : z ∈ (modelWithCornersEuclideanHalfSpace (n + 1)).interior W) {O : Set W} (hO : O ∈ 𝓝 z) :
    ∃ B : LocalChartFlow Y z, ∃ U : Set (EuclideanSpace ℝ (Fin (n + 1))), (∀ y ∈ U, 0 < y 0) ∧
      (∀ y ∈ U, (extChartAt (modelWithCornersEuclideanHalfSpace (n + 1)) z).symm y ∈ O) ∧
      ∀ x ∈ ball (extChartAt (modelWithCornersEuclideanHalfSpace (n + 1)) z z) B.radius,
        ∀ t ∈ Ioo (-B.radius) B.radius, B.solution (x, t) ∈ U := by
  set e := extChartAt (modelWithCornersEuclideanHalfSpace (n + 1)) z with he
  have hx₀ : e z ∈ halfSpace (n + 1) := extChartAt_self_mem_halfSpace z
  have hz0 : 0 < (e z) 0 := (extChartAt_apply_zero_pos_iff (p := z) (mem_chart_source _ z)).2 hz
  obtain ⟨U₁, hU₁o, hzU₁, hU₁H, -⟩ := exists_isOpen_contDiffOn_vectorFieldInChart hY z
  have hO' : e.symm ⁻¹' O ∈ 𝓝 (e z) := by
    refine (continuousAt_extChartAt_symm z).preimage_mem_nhds ?_
    rwa [extChartAt_to_inv]
  obtain ⟨ρ, hρ, hρO⟩ := Metric.mem_nhds_iff.1 hO'
  set U : Set (EuclideanSpace ℝ (Fin (n + 1))) := U₁ ∩ (ball (e z) ((e z) 0) ∩ ball (e z) ρ) with hU
  have hUo : IsOpen U := hU₁o.inter (isOpen_ball.inter isOpen_ball)
  have hzU : e z ∈ U := ⟨hzU₁, ⟨mem_ball_self hz0, mem_ball_self hρ⟩⟩
  have hUpos : ∀ y ∈ U, 0 < y 0 := by
    intro y hy
    have h1 : dist y (e z) < (e z) 0 := mem_ball.1 hy.2.1
    have h2 : dist (y 0) ((e z) 0) ≤ dist y (e z) := PiLp.dist_apply_le y (e z) 0
    rw [Real.dist_eq] at h2
    have h3 := (abs_lt.1 (h2.trans_lt h1)).1
    linarith
  have hUt : U ∩ halfSpace (n + 1) ⊆ e.target := fun y hy => hU₁H ▸ ⟨hy.1.1, hy.2⟩
  have hF : ContDiffOn ℝ ∞ (vectorFieldInChart z Y) (U ∩ halfSpace (n + 1)) :=
    (contDiffOn_vectorFieldInChart hY z).mono hUt
  have hinU : ∀ y ∈ U, y 0 = 0 → 0 ≤ vectorFieldInChart z Y y 0 := fun y hy hy0 =>
    absurd hy0 (hUpos y hy).ne'
  obtain ⟨a, b, ε, δ, ha, hε, haδ, hεδ, hab, hbU, Φ, hΦs, hΦ0, hΦode, -⟩ :=
    exists_oneSidedLocalFlow_contDiffOn hUo hzU hx₀ hF hinU
  exact ⟨⟨δ, Φ, ha.trans haδ, hΦs, hΦ0, fun x hx t ht hH => hUt ⟨(hΦode x hx t ht).1, hH⟩,
    fun x hx t ht hH => (hΦode x hx t ht).2 hH⟩, U, hUpos, fun y hy => hρO hy.2.2,
    fun x hx t ht => (hΦode x hx t ht).1⟩

variable (n) in
structure IsUnitSpeedHeightFlow (Z : (x : W) → TangentSpace (modelWithCornersEuclideanHalfSpace (n + 1)) x)
    (h : W → ℝ) (R : Set W) (L : ℝ) : Prop where
  contMDiff_field : ContMDiff (modelWithCornersEuclideanHalfSpace (n + 1))
    (modelWithCornersEuclideanHalfSpace (n + 1)).tangent ∞
    (fun x => (⟨x, Z x⟩ : TangentBundle (modelWithCornersEuclideanHalfSpace (n + 1)) W))
  contMDiff_height : ContMDiff (modelWithCornersEuclideanHalfSpace (n + 1)) 𝓘(ℝ, ℝ) ∞ h
  isOpen_region : IsOpen R
  directionalDeriv_eq_one : ∀ x ∈ R, directionalDeriv (n := n) h x (Z x) = 1
  heightBound_nonneg : 0 ≤ L
  exists_local_forwardCurve : ∃ η > (0 : ℝ), ∀ w : W, 0 ≤ h w → h w ≤ L →
    ∃ γ : ℝ → W, ProductFieldData.IsForwardCurve Z w (min η (L - h w)) γ ∧ ∀ t ∈ Icc 0 (min η (L - h w)), γ t ∈ R

namespace IsUnitSpeedHeightFlow

variable {Z : (x : W) → TangentSpace (𝓡∂ (n + 1)) x} {h : W → ℝ} {R : Set W} {L : ℝ}

structure IsForwardCurveIn (Z : (x : W) → TangentSpace (𝓡∂ (n + 1)) x) (R : Set W) (w : W) (T : ℝ) (γ : ℝ → W) :
    Prop extends ProductFieldData.IsForwardCurve Z w T γ where
  mem_region : ∀ t ∈ Icc 0 T, γ t ∈ R

omit [CompactSpace W] in
theorem IsForwardIntegralCurve.eqOn_of_contMDiff (hZ : ContMDiff (modelWithCornersEuclideanHalfSpace (n + 1))
      (modelWithCornersEuclideanHalfSpace (n + 1)).tangent ∞
      (fun x => (⟨x, Z x⟩ : TangentBundle (modelWithCornersEuclideanHalfSpace (n + 1)) W)))
    {w : W} {T : ℝ} {γ₁ γ₂ : ℝ → W} (h₁ : ProductFieldData.IsForwardCurve Z w T γ₁) (h₂ : ProductFieldData.IsForwardCurve Z w T γ₂) :
    EqOn γ₁ γ₂ (Icc 0 T) := by
  rcases lt_trichotomy T 0 with hT | rfl | hT
  · intro t ht; exact absurd (ht.1.trans ht.2) (not_le.2 hT)
  · intro t ht
    have : t = 0 := le_antisymm ht.2 ht.1
    subst this; rw [h₁.apply_zero, h₂.apply_zero]
  obtain ⟨U, hUo, hxU, hUH, hcd⟩ := exists_isOpen_contDiffOn_vectorFieldInChart hZ (γ₁ 0)
  obtain ⟨a, ha, haU, K, hK⟩ :=
    exists_dist_le_mul_dist_of_contDiffOn hUo hxU (extChartAt_self_mem_halfSpace (γ₁ 0)) hcd
  set V : Set W := (extChartAt (modelWithCornersEuclideanHalfSpace (n + 1)) (γ₁ 0)).source ∩
    extChartAt (modelWithCornersEuclideanHalfSpace (n + 1)) (γ₁ 0) ⁻¹'
      ball (extChartAt (modelWithCornersEuclideanHalfSpace (n + 1)) (γ₁ 0) (γ₁ 0)) a
  have hVo : IsOpen V := isOpen_extChartAt_preimage' (γ₁ 0) isOpen_ball
  have hxV : γ₁ 0 ∈ V := ⟨mem_extChartAt_source (γ₁ 0), mem_ball_self ha⟩
  have h0 : γ₁ 0 = γ₂ 0 := by rw [h₁.apply_zero, h₂.apply_zero]
  have hV₁ : γ₁ ⁻¹' V ∈ 𝓝[Icc 0 T] 0 := h₁.continuousOn 0 ⟨le_rfl, hT.le⟩ (hVo.mem_nhds hxV)
  have hV₂ : γ₂ ⁻¹' V ∈ 𝓝[Icc 0 T] 0 :=
    h₂.continuousOn 0 ⟨le_rfl, hT.le⟩ (hVo.mem_nhds (show γ₂ 0 ∈ V by rw [← h0]; exact hxV))
  have hpre : γ₁ ⁻¹' V ∩ γ₂ ⁻¹' V ∈ 𝓝[≥] (0 : ℝ) := by
    rw [← nhdsWithin_Icc_eq_nhdsGE hT]; exact inter_mem hV₁ hV₂
  obtain ⟨u, hu, huV⟩ := mem_nhdsGE_iff_exists_Ico_subset.1 hpre
  set δ₁ : ℝ := min (u / 2) (T / 2) with hδ₁
  have hδ₁pos : 0 < δ₁ := lt_min (by linarith [mem_Ioi.1 hu]) (by linarith)
  have hδ₁T : δ₁ < T := (min_le_right _ _).trans_lt (by linarith)
  have hmemV : ∀ t ∈ Icc 0 δ₁, γ₁ t ∈ V ∧ γ₂ t ∈ V := fun t ht =>
    huV ⟨ht.1, (ht.2.trans (min_le_left _ _)).trans_lt (by linarith [mem_Ioi.1 hu])⟩
  have hsub : Icc 0 δ₁ ⊆ Icc 0 T := Icc_subset_Icc_right hδ₁T.le
  have key : EqOn (extChartAt (modelWithCornersEuclideanHalfSpace (n + 1)) (γ₁ 0) ∘ γ₁)
      (extChartAt (modelWithCornersEuclideanHalfSpace (n + 1)) (γ₁ 0) ∘ γ₂) (Icc 0 δ₁) := by
    refine eqOn_of_forall_Ioo_hasDerivAt hK ?_ ?_
      (congrArg (extChartAt (modelWithCornersEuclideanHalfSpace (n + 1)) (γ₁ 0)) h0) ?_ ?_ ?_ ?_
    · exact (continuousOn_extChartAt _).comp (h₁.continuousOn.mono hsub) fun t ht => (hmemV t ht).1.1
    · exact (continuousOn_extChartAt _).comp (h₂.continuousOn.mono hsub) fun t ht => (hmemV t ht).2.1
    · intro t ht
      exact hasDerivAt_extChartAt_comp_of_hasMFDerivAt (h₁.hasMFDerivAt t ⟨ht.1, ht.2.trans hδ₁T⟩)
        (by rw [← extChartAt_source (I := modelWithCornersEuclideanHalfSpace (n + 1))]
            exact (hmemV t (Ioo_subset_Icc_self ht)).1.1)
    · intro t ht
      exact hasDerivAt_extChartAt_comp_of_hasMFDerivAt (h₂.hasMFDerivAt t ⟨ht.1, ht.2.trans hδ₁T⟩)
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
  have ht₀ : δ₁ / 2 ∈ Ioo 0 T := ⟨by linarith, by linarith⟩
  have hIoo : EqOn γ₁ γ₂ (Ioo 0 T) :=
    isMIntegralCurveOn_Ioo_eqOn_of_contMDiff ht₀ (fun t ht => h₁.mem_interior t ht)
      (hZ.of_le (by exact_mod_cast le_top)) (fun t ht => (h₁.hasMFDerivAt t ht).hasMFDerivWithinAt)
      (fun t ht => (h₂.hasMFDerivAt t ht).hasMFDerivWithinAt) (key' ⟨by linarith, by linarith⟩)
  exact hIoo.of_subset_closure h₁.continuousOn h₂.continuousOn Ioo_subset_Icc_self
    (by rw [closure_Ioo hT.ne])

omit [T2Space W] [CompactSpace W] in
theorem IsForwardCurveIn.height_apply_eq_add (E : IsUnitSpeedHeightFlow n Z h R L) {w : W} {T : ℝ} {γ : ℝ → W} (hγ : IsForwardCurveIn Z R w T γ)
    {t : ℝ} (ht : t ∈ Icc 0 T) : h (γ t) = h w + t := by
  have hcont : ContinuousOn (h ∘ γ) (Icc 0 t) :=
    E.contMDiff_height.continuous.comp_continuousOn (hγ.continuousOn.mono (Icc_subset_Icc_right ht.2))
  have := eq_add_sub_of_hasDerivAt_one (g := h ∘ γ) ht.1 hcont fun s hs => by
    have hd := hasDerivAt_comp_directionalDeriv_of_hasMFDerivAt (E.contMDiff_height.mdifferentiableAt (by simp))
      (hγ.hasMFDerivAt s ⟨hs.1, hs.2.trans_le ht.2⟩)
    rwa [E.directionalDeriv_eq_one _ (hγ.mem_region s ⟨hs.1.le, hs.2.le.trans ht.2⟩)] at hd
  simp only [comp_apply, hγ.apply_zero, sub_zero] at this
  exact this

omit [IsManifold (𝓡∂ (n + 1)) ∞ W] [T2Space W] [CompactSpace W] in
theorem IsForwardCurveIn.mono {w : W} {T T' : ℝ} {γ : ℝ → W} (hγ : IsForwardCurveIn Z R w T γ) (hT : T' ≤ T) :
    IsForwardCurveIn Z R w T' γ :=
  ⟨hγ.toIsForwardCurve.mono hT, fun t ht => hγ.mem_region t ⟨ht.1, ht.2.trans hT⟩⟩

omit [IsManifold (𝓡∂ (n + 1)) ∞ W] [T2Space W] [CompactSpace W] in
theorem IsForwardCurveIn.shift {w : W} {T : ℝ} {γ : ℝ → W} (hγ : IsForwardCurveIn Z R w T γ) {s : ℝ} (hs : s ∈ Icc 0 T) :
    IsForwardCurveIn Z R (γ s) (T - s) fun r => γ (r + s) :=
  ⟨hγ.toIsForwardCurve.shift hs, fun r hr => hγ.mem_region _ ⟨by linarith [hr.1, hs.1], by linarith [hr.2]⟩⟩

omit [CompactSpace W] in
theorem IsForwardCurveIn.piecewise_comp_sub (E : IsUnitSpeedHeightFlow n Z h R L) {w : W} {T : ℝ} {γ : ℝ → W} (hγ : IsForwardCurveIn Z R w T γ)
    {s T' : ℝ} (hs0 : 0 ≤ s) (hsT : s < T) {γ' : ℝ → W} (hγ' : IsForwardCurveIn Z R (γ s) T' γ')
    (hT' : T ≤ s + T') : IsForwardCurveIn Z R w (s + T') fun t => if t ≤ T then γ t else γ' (t - s) := by
  have hag : ∀ t ∈ Icc s T, γ t = γ' (t - s) := by
    intro t ht
    have h1 := IsForwardIntegralCurve.eqOn_of_contMDiff E.contMDiff_field (hγ.toIsForwardCurve.shift ⟨hs0, hsT.le⟩) (hγ'.toIsForwardCurve.mono (by linarith))
      (x := t - s) ⟨by linarith [ht.1], by linarith [ht.2]⟩
    simpa using h1
  set f : ℝ → W := fun t => if t ≤ T then γ t else γ' (t - s) with hf
  have hf₁ : ∀ t, t ≤ T → f t = γ t := fun t ht => if_pos ht
  have hf₂ : ∀ t, s ≤ t → f t = γ' (t - s) := fun t ht => by
    by_cases htT : t ≤ T
    · rw [hf₁ t htT]; exact hag t ⟨ht, htT⟩
    · exact if_neg htT
  refine ⟨⟨?_, by rw [hf₁ 0 (hs0.trans hsT.le)]; exact hγ.apply_zero, fun t ht => ?_, fun t ht => ?_⟩,
    fun t ht => ?_⟩
  · have h1 : ContinuousOn f (Icc 0 T) := hγ.continuousOn.congr fun t ht => hf₁ t ht.2
    have h2 : ContinuousOn f (Icc T (s + T')) :=
      (hγ'.continuousOn.comp (continuous_sub_right s).continuousOn fun t ht =>
        ⟨by linarith [ht.1], by linarith [ht.2]⟩).congr fun t ht => hf₂ t (hsT.le.trans ht.1)
    have := h1.union_of_isClosed h2 isClosed_Icc isClosed_Icc
    rwa [Icc_union_Icc_eq_Icc (hs0.trans hsT.le) hT'] at this
  · rcases lt_or_ge t T with htT | hTt
    · have hev : f =ᶠ[𝓝 t] γ := by
        filter_upwards [Iio_mem_nhds htT] with r hr using hf₁ r (le_of_lt hr)
      have := (hγ.hasMFDerivAt t ⟨ht.1, htT⟩).congr_of_eventuallyEq hev
      exact this.congr_mfderiv (by rw [hf₁ t htT.le])
    · have hst : s < t := hsT.trans_le hTt
      have hev : f =ᶠ[𝓝 t] fun r => γ' (r - s) := by
        filter_upwards [Ioi_mem_nhds hst] with r hr using hf₂ r (le_of_lt hr)
      have hφ : HasDerivAt (fun r : ℝ => r - s) 1 t := (hasDerivAt_id t).sub_const s
      have hd := (ProductFieldData.hasMFDerivAt_comp_of_hasDerivAt (γ := γ') hφ
        (hγ'.hasMFDerivAt (t - s) ⟨by linarith, by linarith [ht.2]⟩)).congr_of_eventuallyEq hev
      exact hd.congr_mfderiv (by rw [one_smul, hf₂ t hst.le])
  · rcases lt_or_ge t T with htT | hTt
    · rw [hf₁ t htT.le]; exact hγ.mem_interior t ⟨ht.1, htT⟩
    · rw [hf₂ t (hsT.le.trans hTt)]
      exact hγ'.mem_interior (t - s) ⟨by linarith, by linarith [ht.2]⟩
  · rcases le_or_gt t T with htT | hTt
    · rw [hf₁ t htT]; exact hγ.mem_region t ⟨ht.1, htT⟩
    · rw [hf₂ t (hsT.le.trans hTt.le)]
      exact hγ'.mem_region (t - s) ⟨by linarith, by linarith [ht.2]⟩

omit [CompactSpace W] in
theorem exists_pos_isForwardCurveIn_min_nat_mul (E : IsUnitSpeedHeightFlow n Z h R L) :
    ∃ η > (0 : ℝ), ∀ k : ℕ, ∀ w : W, 0 ≤ h w → h w ≤ L →
      ∃ γ, IsForwardCurveIn Z R w (min ((k + 1) * η) (L - h w)) γ := by
  obtain ⟨η₀, hη₀, hloc⟩ := E.exists_local_forwardCurve
  have hloc' : ∀ w : W, 0 ≤ h w → h w ≤ L → ∃ γ, IsForwardCurveIn Z R w (min η₀ (L - h w)) γ := fun w h0 hL => by
    obtain ⟨γ, hγ, hR⟩ := hloc w h0 hL; exact ⟨γ, ⟨hγ, hR⟩⟩
  refine ⟨η₀ / 2, by linarith, fun k => ?_⟩
  induction k with
  | zero =>
    intro w h0 hL
    obtain ⟨γ, hγ⟩ := hloc' w h0 hL
    refine ⟨γ, hγ.mono ?_⟩
    simp only [CharP.cast_eq_zero, zero_add, one_mul]
    exact min_le_min (by linarith) le_rfl
  | succ k ih =>
    intro w h0 hL
    obtain ⟨γ, hγ⟩ := ih w h0 hL
    set T : ℝ := min ((k + 1) * (η₀ / 2)) (L - h w) with hT
    by_cases hcap : L - h w ≤ ((k : ℝ) + 1) * (η₀ / 2)
    · refine ⟨γ, ?_⟩
      have h1 : min (((k : ℝ) + 1) * (η₀ / 2)) (L - h w) = L - h w := min_eq_right hcap
      have h2 : min (((↑(k + 1) : ℝ) + 1) * (η₀ / 2)) (L - h w) = L - h w := by
        push_cast; exact min_eq_right (by nlinarith)
      rw [h2]; rw [hT, h1] at hγ; exact hγ
    · push Not at hcap
      have hTk : T = ((k : ℝ) + 1) * (η₀ / 2) := min_eq_left hcap.le
      set s : ℝ := (k : ℝ) * (η₀ / 2) with hs
      have hs0 : 0 ≤ s := by positivity
      have hsT : s < T := by rw [hTk, hs]; linarith
      have hsT' : s ∈ Icc 0 T := ⟨hs0, hsT.le⟩
      have hhs : h (γ s) = h w + s := hγ.height_apply_eq_add E hsT'
      obtain ⟨γ', hγ'⟩ := hloc' (γ s) (by rw [hhs]; linarith) (by
        rw [hhs]; have : T ≤ L - h w := min_le_right _ _; linarith)
      rw [hhs] at hγ'
      have hle : T ≤ s + min η₀ (L - (h w + s)) := by
        rw [hTk, hs]
        rcases le_total η₀ (L - (h w + (k : ℝ) * (η₀ / 2))) with h' | h'
        · rw [min_eq_left h']; linarith
        · rw [min_eq_right h']; linarith
      refine ⟨_, (hγ.piecewise_comp_sub E hs0 hsT hγ' hle).mono (le_of_eq ?_)⟩
      push_cast
      rw [hs]
      rcases le_total η₀ (L - (h w + (k : ℝ) * (η₀ / 2))) with h' | h'
      · rw [min_eq_left h', min_eq_left (by linarith)]; ring
      · rw [min_eq_right h', min_eq_right (by linarith)]; ring

omit [CompactSpace W] in
theorem exists_isForwardCurveIn (E : IsUnitSpeedHeightFlow n Z h R L) (w : W) (h0 : 0 ≤ h w) (hL : h w ≤ L) :
    ∃ γ, IsForwardCurveIn Z R w (L - h w) γ := by
  obtain ⟨η, hη, H⟩ := E.exists_pos_isForwardCurveIn_min_nat_mul
  obtain ⟨k, hk⟩ := exists_nat_ge (L / η)
  obtain ⟨γ, hγ⟩ := H k w h0 hL
  refine ⟨γ, ?_⟩
  have h1 : L ≤ ((k : ℝ) + 1) * η := by
    have := (div_le_iff₀ hη).1 hk
    nlinarith
  rwa [min_eq_right (by linarith : L - h w ≤ (k + 1) * η)] at hγ

open ClassicalTopology in
def flow (E : IsUnitSpeedHeightFlow n Z h R L) (w : W) : ℝ → W :=
  if hw : 0 ≤ h w ∧ h w ≤ L then (E.exists_isForwardCurveIn w hw.1 hw.2).choose else fun _ => w

omit [CompactSpace W] in
theorem isForwardCurveIn_flow (E : IsUnitSpeedHeightFlow n Z h R L) {w : W} (h0 : 0 ≤ h w) (hL : h w ≤ L) :
    IsForwardCurveIn Z R w (L - h w) (E.flow w) := by
  rw [flow, dif_pos ⟨h0, hL⟩]
  exact (E.exists_isForwardCurveIn w h0 hL).choose_spec

omit [CompactSpace W] in
theorem flow_zero (E : IsUnitSpeedHeightFlow n Z h R L) {w : W} (h0 : 0 ≤ h w) (hL : h w ≤ L) : E.flow w 0 = w :=
  (E.isForwardCurveIn_flow h0 hL).apply_zero

omit [CompactSpace W] in
theorem height_flow (E : IsUnitSpeedHeightFlow n Z h R L) {w : W} (h0 : 0 ≤ h w) (hL : h w ≤ L) {t : ℝ}
    (ht : t ∈ Icc 0 (L - h w)) : h (E.flow w t) = h w + t :=
  (E.isForwardCurveIn_flow h0 hL).height_apply_eq_add E ht

omit [CompactSpace W] in
theorem flow_mem_interior (E : IsUnitSpeedHeightFlow n Z h R L) {w : W} (h0 : 0 ≤ h w) (hL : h w ≤ L) {t : ℝ}
    (ht : t ∈ Ioo 0 (L - h w)) :
    E.flow w t ∈ (modelWithCornersEuclideanHalfSpace (n + 1)).interior W :=
  (E.isForwardCurveIn_flow h0 hL).mem_interior t ht

omit [CompactSpace W] in
theorem hasMFDerivAt_flow (E : IsUnitSpeedHeightFlow n Z h R L) {w : W} (h0 : 0 ≤ h w) (hL : h w ≤ L) {t : ℝ}
    (ht : t ∈ Ioo 0 (L - h w)) :
    HasMFDerivAt 𝓘(ℝ, ℝ) (modelWithCornersEuclideanHalfSpace (n + 1)) (E.flow w) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (Z (E.flow w t))) :=
  (E.isForwardCurveIn_flow h0 hL).hasMFDerivAt t ht

omit [CompactSpace W] in
theorem continuousOn_flow (E : IsUnitSpeedHeightFlow n Z h R L) {w : W} (h0 : 0 ≤ h w) (hL : h w ≤ L) :
    ContinuousOn (E.flow w) (Icc 0 (L - h w)) :=
  (E.isForwardCurveIn_flow h0 hL).continuousOn

omit [CompactSpace W] in
theorem IsForwardIntegralCurve.eq_flow (E : IsUnitSpeedHeightFlow n Z h R L) {w : W} (h0 : 0 ≤ h w) (hL : h w ≤ L) {T : ℝ} {γ : ℝ → W}
    (hγ : ProductFieldData.IsForwardCurve Z w T γ) (hT : T ≤ L - h w) {t : ℝ} (ht : t ∈ Icc 0 T) : γ t = E.flow w t :=
  IsForwardIntegralCurve.eqOn_of_contMDiff E.contMDiff_field hγ ((E.isForwardCurveIn_flow h0 hL).toIsForwardCurve.mono hT) ht

omit [CompactSpace W] in
theorem flow_flow (E : IsUnitSpeedHeightFlow n Z h R L) {w : W} (h0 : 0 ≤ h w) (hL : h w ≤ L) {s : ℝ}
    (hs : s ∈ Icc 0 (L - h w)) {t : ℝ} (ht : t ∈ Icc 0 (L - h w - s)) :
    E.flow (E.flow w s) t = E.flow w (s + t) := by
  have h1 := (E.isForwardCurveIn_flow h0 hL).shift hs
  have hws : h (E.flow w s) = h w + s := E.height_flow h0 hL hs
  have := IsForwardIntegralCurve.eq_flow E (w := E.flow w s) (by rw [hws]; linarith [hs.1]) (by rw [hws]; linarith [hs.2])
    h1.toIsForwardCurve (by rw [hws]; linarith) ht
  rw [← this, add_comm]

def flowMap (E : IsUnitSpeedHeightFlow n Z h R L) : W × ℝ → W := fun p => E.flow p.1 p.2

def flowDomain (_E : IsUnitSpeedHeightFlow n Z h R L) : Set (W × ℝ) := {p | 0 ≤ h p.1 ∧ 0 ≤ p.2 ∧ p.2 ≤ L - h p.1}

omit [T2Space W] [CompactSpace W] in
@[simp] lemma mem_flowDomain (E : IsUnitSpeedHeightFlow n Z h R L) {p : W × ℝ} :
    p ∈ E.flowDomain ↔ 0 ≤ h p.1 ∧ 0 ≤ p.2 ∧ p.2 ≤ L - h p.1 := Iff.rfl

omit [CompactSpace W] in
@[simp] lemma flowMap_apply (E : IsUnitSpeedHeightFlow n Z h R L) (w : W) (t : ℝ) : E.flowMap (w, t) = E.flow w t := rfl

omit [CompactSpace W] in
lemma contMDiffWithinAt_flowMap_of_eqOn_nhds (E : IsUnitSpeedHeightFlow n Z h R L) {s N : Set (W × ℝ)} {p : W × ℝ}
    (hN : N ∈ 𝓝 p) (hp : p ∈ s) {g : W × ℝ → W}
    (hg : ContMDiffOn ((modelWithCornersEuclideanHalfSpace (n + 1)).prod 𝓘(ℝ, ℝ))
      (modelWithCornersEuclideanHalfSpace (n + 1)) ∞ g (s ∩ N))
    (heq : ∀ q ∈ s ∩ N, E.flowMap q = g q) :
    ContMDiffWithinAt ((modelWithCornersEuclideanHalfSpace (n + 1)).prod 𝓘(ℝ, ℝ))
      (modelWithCornersEuclideanHalfSpace (n + 1)) ∞ E.flowMap s p := by
  have h1 : ContMDiffWithinAt ((modelWithCornersEuclideanHalfSpace (n + 1)).prod 𝓘(ℝ, ℝ))
      (modelWithCornersEuclideanHalfSpace (n + 1)) ∞ E.flowMap (s ∩ N) p :=
    (hg.congr heq) p ⟨hp, mem_of_mem_nhds hN⟩
  exact h1.mono_of_mem_nhdsWithin (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds hN))

omit [CompactSpace W] in
theorem contMDiffOn_flowMap_of_contMDiffOn_short_time (E : IsUnitSpeedHeightFlow n Z h R L) {η : ℝ} (hη : 0 < η)
    (hbase : ContMDiffOn ((modelWithCornersEuclideanHalfSpace (n + 1)).prod 𝓘(ℝ, ℝ))
      (modelWithCornersEuclideanHalfSpace (n + 1)) ∞ E.flowMap (E.flowDomain ∩ {p | p.2 ≤ η})) :
    ContMDiffOn ((modelWithCornersEuclideanHalfSpace (n + 1)).prod 𝓘(ℝ, ℝ))
      (modelWithCornersEuclideanHalfSpace (n + 1)) ∞ E.flowMap E.flowDomain := by
  have hstep : ContMDiffOn (modelWithCornersEuclideanHalfSpace (n + 1))
      (modelWithCornersEuclideanHalfSpace (n + 1)) ∞ (fun w => E.flow w (η / 2))
      {w | 0 ≤ h w ∧ η / 2 ≤ L - h w} := by
    refine hbase.comp (contMDiffOn_id.prodMk contMDiffOn_const) fun w hw => ?_
    have hw' : 0 ≤ h w ∧ η / 2 ≤ L - h w := hw
    refine ⟨⟨hw'.1, ?_, hw'.2⟩, ?_⟩
    · change (0 : ℝ) ≤ η / 2; linarith
    · change η / 2 ≤ η; linarith
  have key : ∀ k : ℕ, ContMDiffOn ((modelWithCornersEuclideanHalfSpace (n + 1)).prod 𝓘(ℝ, ℝ))
      (modelWithCornersEuclideanHalfSpace (n + 1)) ∞ E.flowMap
      (E.flowDomain ∩ {p | p.2 ≤ η + k * (η / 2)}) := by
    intro k
    induction k with
    | zero => simpa using hbase
    | succ k ih =>
      have hcomp : ContMDiffOn ((modelWithCornersEuclideanHalfSpace (n + 1)).prod 𝓘(ℝ, ℝ))
          (modelWithCornersEuclideanHalfSpace (n + 1)) ∞
          (fun p : W × ℝ => E.flow (E.flowMap (p.1, p.2 - η / 2)) (η / 2))
          (E.flowDomain ∩ {p | p.2 ≤ η + (k + 1 : ℕ) * (η / 2)} ∩ {p | η / 2 ≤ p.2}) := by
        have hin : ContMDiffOn ((modelWithCornersEuclideanHalfSpace (n + 1)).prod 𝓘(ℝ, ℝ))
            (modelWithCornersEuclideanHalfSpace (n + 1)) ∞
            (fun p : W × ℝ => E.flowMap (p.1, p.2 - η / 2))
            (E.flowDomain ∩ {p | p.2 ≤ η + (k + 1 : ℕ) * (η / 2)} ∩ {p | η / 2 ≤ p.2}) := by
          refine ih.comp (contMDiffOn_fst.prodMk (contMDiffOn_snd.sub contMDiffOn_const)) ?_
          intro p hp
          obtain ⟨⟨⟨hp0, hp1, hp2⟩, hpk⟩, hpη⟩ := hp
          have hpk' : p.2 ≤ η + ((k : ℝ) + 1) * (η / 2) := by exact_mod_cast hpk
          have hpη' : η / 2 ≤ p.2 := hpη
          have hring : ((k : ℝ) + 1) * (η / 2) = (k : ℝ) * (η / 2) + η / 2 := by ring
          refine ⟨⟨hp0, ?_, ?_⟩, ?_⟩
          · change (0 : ℝ) ≤ p.2 - η / 2; linarith
          · change p.2 - η / 2 ≤ L - h p.1; linarith
          · change p.2 - η / 2 ≤ η + (k : ℝ) * (η / 2); linarith
        refine hstep.comp hin ?_
        intro p hp
        obtain ⟨⟨⟨hp0, hp1, hp2⟩, -⟩, hpη⟩ := hp
        have hpη' : η / 2 ≤ p.2 := hpη
        refine ⟨?_, ?_⟩
        · change 0 ≤ h (E.flowMap (p.1, p.2 - η / 2))
          rw [flowMap_apply, E.height_flow hp0 (by linarith) ⟨by linarith, by linarith⟩]; linarith
        · change η / 2 ≤ L - h (E.flowMap (p.1, p.2 - η / 2))
          rw [flowMap_apply, E.height_flow hp0 (by linarith) ⟨by linarith, by linarith⟩]; linarith
      rintro ⟨w₀, t₀⟩ ⟨⟨h₀, ht₀, ht₀'⟩, ht₀k⟩
      simp only [mem_setOf_eq] at ht₀k
      by_cases hlt : t₀ < η + k * (η / 2)
      · have hN : {p : W × ℝ | p.2 < η + k * (η / 2)} ∈ 𝓝 (w₀, t₀) :=
          (isOpen_Iio.preimage continuous_snd).mem_nhds hlt
        refine ((ih (w₀, t₀) ⟨⟨h₀, ht₀, ht₀'⟩, hlt.le⟩).mono_of_mem_nhdsWithin ?_)
        filter_upwards [mem_nhdsWithin_of_mem_nhds hN, self_mem_nhdsWithin] with p hp hp'
        exact ⟨hp'.1, le_of_lt hp⟩
      · push Not at hlt
        have hpos : η / 2 < t₀ := by
          have : (0 : ℝ) ≤ k * (η / 2) := by positivity
          linarith
        have hN : {p : W × ℝ | η / 2 < p.2} ∈ 𝓝 (w₀, t₀) :=
          (isOpen_Ioi.preimage continuous_snd).mem_nhds hpos
        refine E.contMDiffWithinAt_flowMap_of_eqOn_nhds hN ⟨⟨h₀, ht₀, ht₀'⟩, ht₀k⟩ (hcomp.mono fun p hp =>
          ⟨hp.1, show η / 2 ≤ p.2 from le_of_lt hp.2⟩) ?_
        rintro ⟨w, t⟩ ⟨⟨⟨hw0, ht, ht'⟩, -⟩, htη⟩
        have htη' : η / 2 < t := htη
        have ht'' : t ≤ L - h w := ht'
        simp only [flowMap_apply]
        rw [E.flow_flow hw0 (by linarith) ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩]
        congr 1; ring
  obtain ⟨k, hk⟩ := exists_nat_ge (2 * L / η + 1)
  refine (key k).mono fun p hp => ⟨hp, ?_⟩
  have h1 : p.2 ≤ L := hp.2.2.trans (by linarith [hp.1])
  have h2 : 2 * L / η ≤ k := by linarith
  have h3 : 2 * L ≤ k * η := by rwa [div_le_iff₀ hη] at h2
  show p.2 ≤ η + k * (η / 2)
  nlinarith

end IsUnitSpeedHeightFlow

variable (n) in
structure SublevelData (S₀ : Set W) (β : W → ℝ)
    (Y : (x : W) → TangentSpace (modelWithCornersEuclideanHalfSpace (n + 1)) x) (a a' : ℝ) : Prop where
  bottom : CollarFieldData n S₀ β Y
  level_pos : 0 < a
  level_lt_margin : a < a'
  directionalDeriv_eq_one : ∀ x, β x < a' → directionalDeriv (n := n) β x (Y x) = 1
  mem_interior_of_pos_of_lt_margin : ∀ x, 0 < β x → β x < a' → x ∈ (modelWithCornersEuclideanHalfSpace (n + 1)).interior W

namespace SublevelData

variable {S₀ : Set W} {β : W → ℝ} {Y : (x : W) → TangentSpace (𝓡∂ (n + 1)) x} {a a' : ℝ}

omit [T2Space W] [CompactSpace W] in
theorem isForwardCurve_collarMap (D : CollarFieldData n S₀ β Y) (C : CollarFieldData.SmoothFlowEmbedding D) {w : W} (hw : β w ≤ C.width) :
    ProductFieldData.IsForwardCurve Y w (C.width - β w)
      fun t => C.map (⟨C.footPoint w, C.footPoint_mem w ⟨D.height_nonneg w, hw⟩⟩, β w + t) := by
  have hw' : w ∈ (β ⁻¹' Icc 0 C.width : Set W) := ⟨D.height_nonneg w, hw⟩
  set x : ↥S₀ := ⟨C.footPoint w, C.footPoint_mem w hw'⟩ with hx
  refine ⟨?_, ?_, fun t ht => ?_, fun t ht => ?_⟩
  · exact (C.continuousOn_curve x).comp (continuousOn_const.add continuousOn_id) fun t ht =>
      ⟨by linarith [ht.1, D.height_nonneg w], by linarith [ht.2]⟩
  · simp only [add_zero]; exact C.map_footPoint w hw'
  · have hφ : HasDerivAt (fun t : ℝ => β w + t) 1 t := by
      simpa using (hasDerivAt_id t).const_add (β w)
    exact (ProductFieldData.hasMFDerivAt_comp_of_hasDerivAt (γ := fun s => C.map (x, s)) hφ
      (C.hasMFDerivAt_map x (β w + t) ⟨by linarith [ht.1, D.height_nonneg w], by linarith [ht.2]⟩)).congr_mfderiv
      (by rw [one_smul])
  · exact C.map_mem_interior x (β w + t) ⟨by linarith [ht.1, D.height_nonneg w], by linarith [ht.2]⟩

omit [T2Space W] [CompactSpace W] in
theorem isForwardCurve_neg_collarMap_reverse (D : CollarFieldData n S₀ β Y) (C : CollarFieldData.SmoothFlowEmbedding D) {w : W} (hw : β w ≤ C.width) :
    ProductFieldData.IsForwardCurve (fun x => -Y x) w (β w)
      fun t => C.map (⟨C.footPoint w, C.footPoint_mem w ⟨D.height_nonneg w, hw⟩⟩, β w - t) := by
  have hw' : w ∈ (β ⁻¹' Icc 0 C.width : Set W) := ⟨D.height_nonneg w, hw⟩
  set x : ↥S₀ := ⟨C.footPoint w, C.footPoint_mem w hw'⟩ with hx
  refine ⟨?_, ?_, fun t ht => ?_, fun t ht => ?_⟩
  · exact (C.continuousOn_curve x).comp (continuousOn_const.sub continuousOn_id) fun t ht =>
      ⟨by linarith [ht.2], by linarith [ht.1]⟩
  · simp only [sub_zero]; exact C.map_footPoint w hw'
  · have hφ : HasDerivAt (fun t : ℝ => β w - t) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub (β w)
    exact (ProductFieldData.hasMFDerivAt_comp_of_hasDerivAt (γ := fun s => C.map (x, s)) hφ
      (C.hasMFDerivAt_map x (β w - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩)).congr_mfderiv
      (by rw [neg_one_smul])
  · exact C.map_mem_interior x (β w - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩

structure LocalFlowBoxCover (L : SublevelData n S₀ β Y a a') where
  collar : CollarFieldData.SmoothFlowEmbedding L.bottom
  innerWidth : ℝ
  innerWidth_pos : 0 < innerWidth
  innerWidth_le_width : innerWidth ≤ collar.width
  innerWidth_lt_level : innerWidth < a
  centers : Set W
  finiteCenters : Finset ↥centers
  flowBox : (i : ↥centers) → LocalChartFlow Y (i : W)
  chartRegion : ↥centers → Set (EuclideanSpace ℝ (Fin (n + 1)))
  pos_of_mem_chartRegion : ∀ i : ↥centers, ∀ y ∈ chartRegion i, 0 < y 0
  lt_margin_of_mem_chartRegion : ∀ i : ↥centers, ∀ y ∈ chartRegion i,
    β ((extChartAt (modelWithCornersEuclideanHalfSpace (n + 1)) (i : W)).symm y) < a'
  solution_mem_chartRegion : ∀ i : ↥centers, ∀ x ∈ ball (extChartAt (modelWithCornersEuclideanHalfSpace (n + 1)) (i : W) i)
    (flowBox i).radius, ∀ t ∈ Ioo (-(flowBox i).radius) (flowBox i).radius, (flowBox i).solution (x, t) ∈ chartRegion i
  exists_finiteCenter_mem_ball : ∀ w : W, innerWidth / 2 ≤ β w → β w ≤ a → ∃ i ∈ finiteCenters,
    w ∈ (extChartAt (modelWithCornersEuclideanHalfSpace (n + 1)) (i : W)).source ∧
      extChartAt (modelWithCornersEuclideanHalfSpace (n + 1)) (i : W) w ∈
        ball (extChartAt (modelWithCornersEuclideanHalfSpace (n + 1)) (i : W) i) (flowBox i).radius
  uniformTime : ℝ
  uniformTime_pos : 0 < uniformTime
  uniformTime_le_half_radius : ∀ i ∈ finiteCenters, uniformTime ≤ (flowBox i).radius / 2

theorem nonempty_localFlowBoxCover (L : SublevelData n S₀ β Y a a') : Nonempty (LocalFlowBoxCover L) := by
  classical
  obtain ⟨C⟩ := CollarFieldData.exists_smoothCollar L.bottom
  set ε₀ : ℝ := min C.width (a / 2) with hε₀
  have hε₀pos : 0 < ε₀ := lt_min C.width_pos (by linarith [L.level_pos])
  have hε₀a : ε₀ < a := (min_le_right _ _).trans_lt (by linarith [L.level_pos])
  set K : Set W := {w | ε₀ / 2 ≤ β w ∧ β w ≤ a} with hK
  have hKc : IsCompact K :=
    (IsClosed.inter (isClosed_le continuous_const L.bottom.contMDiff_height.continuous)
      (isClosed_le L.bottom.contMDiff_height.continuous continuous_const)).isCompact
  have hKint : ∀ w ∈ K, w ∈ (modelWithCornersEuclideanHalfSpace (n + 1)).interior W := fun w hw =>
    L.mem_interior_of_pos_of_lt_margin w (by linarith [hw.1]) (by linarith [hw.2, L.level_lt_margin])
  have hO : ∀ w ∈ K, {x | β x < a'} ∈ 𝓝 w := fun w hw =>
    (isOpen_Iio.preimage L.bottom.contMDiff_height.continuous).mem_nhds (by
      show β w < a'; linarith [hw.2, L.level_lt_margin])
  have hbox := fun z : ↥K => exists_flowBox_image_subset_of_mem_interior L.bottom.contMDiff_vectorField (hKint z z.2) (hO z z.2)
  choose B U hU hUO hBU using hbox
  set V : ↥K → Set W := fun z =>
    (extChartAt (modelWithCornersEuclideanHalfSpace (n + 1)) (z : W)).source ∩
      extChartAt (modelWithCornersEuclideanHalfSpace (n + 1)) (z : W) ⁻¹'
        ball (extChartAt (modelWithCornersEuclideanHalfSpace (n + 1)) (z : W) z) (B z).radius
  have hVo : ∀ z, IsOpen (V z) := fun z => isOpen_extChartAt_preimage' (z : W) isOpen_ball
  obtain ⟨T, hT⟩ := hKc.elim_finite_subcover V hVo fun w hw =>
    mem_iUnion.2 ⟨⟨w, hw⟩, ⟨mem_extChartAt_source w, mem_ball_self (B ⟨w, hw⟩).radius_pos⟩⟩
  obtain ⟨η₁, hη₁, hη₁le⟩ : ∃ η₁ > (0 : ℝ), ∀ i ∈ T, η₁ ≤ (B i).radius / 2 := by
    rcases T.eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, by simp [h]⟩
    · obtain ⟨i, hi, hi'⟩ := T.exists_mem_eq_inf' h fun i => (B i).radius / 2
      exact ⟨T.inf' h fun i => (B i).radius / 2, hi' ▸ by have := (B i).radius_pos; positivity,
        fun i hi => T.inf'_le _ hi⟩
  refine ⟨⟨C, ε₀, hε₀pos, min_le_left _ _, hε₀a, K, T, B, U, hU, fun i y hy => hUO i y hy,
    hBU, fun w h1 h2 => ?_, η₁, hη₁, hη₁le⟩⟩
  obtain ⟨i, hi, hwi⟩ : ∃ i ∈ T, w ∈ V i := by
    simpa only [mem_iUnion, exists_prop] using hT ⟨h1, h2⟩
  exact ⟨i, hi, hwi.1, hwi.2⟩

theorem isUnitSpeedHeightFlow (L : SublevelData n S₀ β Y a a') : IsUnitSpeedHeightFlow n Y β {x | β x < a'} a where
  contMDiff_field := L.bottom.contMDiff_vectorField
  contMDiff_height := L.bottom.contMDiff_height
  isOpen_region := isOpen_Iio.preimage L.bottom.contMDiff_height.continuous
  directionalDeriv_eq_one x hx := L.directionalDeriv_eq_one x hx
  heightBound_nonneg := L.level_pos.le
  exists_local_forwardCurve := by
    obtain ⟨k⟩ := L.nonempty_localFlowBoxCover
    set η : ℝ := min k.uniformTime (k.innerWidth / 2) with hη
    have hηpos : 0 < η := lt_min k.uniformTime_pos (by linarith [k.innerWidth_pos])
    refine ⟨η, hηpos, fun w h0 hL => ?_⟩
    by_cases hw : β w ≤ k.innerWidth / 2
    · have hwC : β w ≤ k.collar.width := by linarith [k.innerWidth_le_width, k.innerWidth_pos]
      have hdur : min η (a - β w) ≤ k.innerWidth - β w := by
        have := min_le_left η (a - β w); rw [hη] at this ⊢
        linarith [min_le_right k.uniformTime (k.innerWidth / 2)]
      refine ⟨_, (isForwardCurve_collarMap L.bottom k.collar hwC).mono (hdur.trans (by linarith [k.innerWidth_le_width])), fun t ht => ?_⟩
      show β (k.collar.map (_, β w + t)) < a'
      rw [k.collar.height_map _ _ ⟨by linarith [ht.1], by linarith [ht.2, k.innerWidth_le_width]⟩]
      linarith [ht.2, k.innerWidth_lt_level, L.level_lt_margin]
    · push Not at hw
      obtain ⟨i, hi, hws, hwb⟩ := k.exists_finiteCenter_mem_ball w hw.le hL
      have hηδ : η < (k.flowBox i).radius := by
        have := k.uniformTime_le_half_radius i hi; have := (k.flowBox i).radius_pos
        exact (min_le_left _ _).trans_lt (by linarith)
      refine ⟨_, (ProductFieldData.IsForwardCurve.of_flowBox (k.flowBox i) (k.pos_of_mem_chartRegion i) (k.solution_mem_chartRegion i) hws hwb hηδ).mono
        (min_le_left _ _), fun t ht => ?_⟩
      exact k.lt_margin_of_mem_chartRegion i _ (k.solution_mem_chartRegion i _ hwb t ⟨by linarith [ht.1, (k.flowBox i).radius_pos],
        (ht.2.trans (min_le_left _ _)).trans_lt hηδ⟩)

theorem isUnitSpeedHeightFlow_neg (L : SublevelData n S₀ β Y a a') :
    IsUnitSpeedHeightFlow n (fun x => -Y x) (fun x => a - β x) {x | β x < a'} a where
  contMDiff_field := L.bottom.contMDiff_vectorField.neg_section
  contMDiff_height := contMDiff_const.sub L.bottom.contMDiff_height
  isOpen_region := isOpen_Iio.preimage L.bottom.contMDiff_height.continuous
  directionalDeriv_eq_one x hx := by
    rw [directionalDeriv_const_sub (L.bottom.contMDiff_height.mdifferentiableAt (by simp)) a, directionalDeriv_neg, neg_neg,
      L.directionalDeriv_eq_one x hx]
  heightBound_nonneg := L.level_pos.le
  exists_local_forwardCurve := by
    obtain ⟨k⟩ := L.nonempty_localFlowBoxCover
    set η : ℝ := min k.uniformTime (k.innerWidth / 2) with hη
    have hηpos : 0 < η := lt_min k.uniformTime_pos (by linarith [k.innerWidth_pos])
    refine ⟨η, hηpos, fun w h0 hL => ?_⟩
    have hβ0 : 0 ≤ β w := by linarith
    have hβa : β w ≤ a := by linarith
    have hsimp : a - (a - β w) = β w := by ring
    rw [hsimp]
    by_cases hw : β w ≤ k.innerWidth / 2
    · have hwC : β w ≤ k.collar.width := by linarith [k.innerWidth_le_width, k.innerWidth_pos]
      refine ⟨_, (isForwardCurve_neg_collarMap_reverse L.bottom k.collar hwC).mono (min_le_right _ _), fun t ht => ?_⟩
      show β (k.collar.map (_, β w - t)) < a'
      rw [k.collar.height_map _ _ ⟨by linarith [ht.2, min_le_right η (β w)], by linarith [ht.1]⟩]
      linarith [ht.1, k.innerWidth_lt_level, L.level_lt_margin, k.innerWidth_le_width]
    · push Not at hw
      obtain ⟨i, hi, hws, hwb⟩ := k.exists_finiteCenter_mem_ball w hw.le hβa
      have hηδ : η < (k.flowBox i).radius := by
        have := k.uniformTime_le_half_radius i hi; have := (k.flowBox i).radius_pos
        exact (min_le_left _ _).trans_lt (by linarith)
      have hδ : (k.flowBox i).neg.radius = (k.flowBox i).radius := rfl
      have hΦ' : ∀ x ∈ ball (extChartAt (modelWithCornersEuclideanHalfSpace (n + 1)) ((i : ↥k.centers) : W)
            ((i : ↥k.centers) : W)) (k.flowBox i).neg.radius,
          ∀ t ∈ Ioo (-(k.flowBox i).neg.radius) (k.flowBox i).neg.radius, (k.flowBox i).neg.solution (x, t) ∈ k.chartRegion i := fun x hx t ht => by
        rw [hδ] at ht
        exact k.solution_mem_chartRegion i x hx (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
      refine ⟨_, (ProductFieldData.IsForwardCurve.of_flowBox (k.flowBox i).neg (k.pos_of_mem_chartRegion i) hΦ' hws hwb hηδ).mono
        (min_le_left _ _), fun t ht => ?_⟩
      exact k.lt_margin_of_mem_chartRegion i _ (hΦ' _ hwb t ⟨by rw [hδ]; linarith [ht.1, (k.flowBox i).radius_pos],
        (ht.2.trans (min_le_left _ _)).trans_lt hηδ⟩)

end SublevelData

namespace SublevelData

variable {S₀ : Set W} {β : W → ℝ} {Y : (x : W) → TangentSpace (𝓡∂ (n + 1)) x} {a a' : ℝ}

theorem exists_contMDiffOn_flowMap_short_time (L : SublevelData n S₀ β Y a a') :
    ∃ η > (0 : ℝ), ContMDiffOn ((modelWithCornersEuclideanHalfSpace (n + 1)).prod 𝓘(ℝ, ℝ))
      (modelWithCornersEuclideanHalfSpace (n + 1)) ∞ L.isUnitSpeedHeightFlow.flowMap (L.isUnitSpeedHeightFlow.flowDomain ∩ {p | p.2 ≤ η}) := by
  obtain ⟨k⟩ := L.nonempty_localFlowBoxCover
  set η : ℝ := min k.uniformTime (k.innerWidth / 2) with hη
  have hηpos : 0 < η := lt_min k.uniformTime_pos (by linarith [k.innerWidth_pos])
  have hηε : η ≤ k.innerWidth / 2 := min_le_right _ _
  refine ⟨η, hηpos, ?_⟩
  rintro ⟨w₀, t₀⟩ ⟨⟨h₀, ht₀, ht₀'⟩, ht₀η⟩
  have ht₀η' : t₀ ≤ η := ht₀η
  by_cases hw : β w₀ < k.innerWidth / 2
  · set N : Set (W × ℝ) := {p | β p.1 < k.innerWidth / 2} with hN
    have hNo : N ∈ 𝓝 (w₀, t₀) :=
      ((isOpen_Iio.preimage L.bottom.contMDiff_height.continuous).preimage continuous_fst).mem_nhds hw
    set g : W × ℝ → W := fun p => k.collar.extendedMap (k.collar.footPoint p.1, β p.1 + p.2) with hg
    refine L.isUnitSpeedHeightFlow.contMDiffWithinAt_flowMap_of_eqOn_nhds hNo ⟨⟨h₀, ht₀, ht₀'⟩, ht₀η⟩ (g := g) ?_ ?_
    · have hin : ContMDiffOn ((modelWithCornersEuclideanHalfSpace (n + 1)).prod 𝓘(ℝ, ℝ))
          ((modelWithCornersEuclideanHalfSpace (n + 1)).prod 𝓘(ℝ, ℝ)) ∞
          (fun p : W × ℝ => ((k.collar.footPoint p.1, β p.1 + p.2) : W × ℝ)) (L.isUnitSpeedHeightFlow.flowDomain ∩ {p | p.2 ≤ η} ∩ N) := by
        refine ContMDiffOn.prodMk ?_ ?_
        · exact k.collar.contMDiffOn_footPoint.comp contMDiffOn_fst fun p hp =>
            ⟨hp.1.1.1, by have : β p.1 < k.innerWidth / 2 := hp.2; linarith [k.innerWidth_le_width]⟩
        · exact ((L.bottom.contMDiff_height.comp contMDiff_fst).add contMDiff_snd).contMDiffOn
      refine k.collar.contMDiffOn_extendedMap.comp hin fun p hp => ⟨k.collar.footPoint_mem _ ⟨hp.1.1.1, ?_⟩, ⟨?_, ?_⟩⟩
      · have : β p.1 < k.innerWidth / 2 := hp.2; linarith [k.innerWidth_le_width]
      · exact add_nonneg hp.1.1.1 hp.1.1.2.1
      · have h1 : β p.1 < k.innerWidth / 2 := hp.2; have h2 : p.2 ≤ η := hp.1.2
        show β p.1 + p.2 ≤ k.collar.width; linarith [k.innerWidth_le_width]
    · rintro ⟨w, t⟩ ⟨⟨⟨hw0, ht, ht'⟩, htη⟩, hwN⟩
      have hwN' : β w < k.innerWidth / 2 := hwN
      have htη' : t ≤ η := htη
      have hwC : β w ≤ k.collar.width := by linarith [k.innerWidth_le_width]
      have := IsUnitSpeedHeightFlow.IsForwardIntegralCurve.eq_flow L.isUnitSpeedHeightFlow hw0 (by linarith [k.innerWidth_lt_level]) ((isForwardCurve_collarMap L.bottom k.collar hwC).mono
        (T' := t) (by linarith [k.innerWidth_le_width])) ht' (t := t) ⟨ht, le_rfl⟩
      simp only [IsUnitSpeedHeightFlow.flowMap_apply, hg]
      rw [k.collar.extendedMap_apply (k.collar.footPoint_mem w ⟨hw0, hwC⟩)]
      exact this.symm
  · push Not at hw
    obtain ⟨i, hi, hws, hwb⟩ := k.exists_finiteCenter_mem_ball w₀ hw (by linarith)
    set e := extChartAt (modelWithCornersEuclideanHalfSpace (n + 1)) ((i : ↥k.centers) : W) with he
    set V : Set W := e.source ∩ e ⁻¹' ball (e (i : W)) (k.flowBox i).radius with hV
    have hVo : IsOpen V := isOpen_extChartAt_preimage' _ isOpen_ball
    set N : Set (W × ℝ) := V ×ˢ univ with hN
    have hNo : N ∈ 𝓝 (w₀, t₀) := prod_mem_nhds (hVo.mem_nhds ⟨hws, hwb⟩) univ_mem
    set g : W × ℝ → W := fun p => e.symm ((k.flowBox i).solution (e p.1, p.2)) with hg
    have hηδ : η < (k.flowBox i).radius := by
      have := k.uniformTime_le_half_radius i hi; have := (k.flowBox i).radius_pos
      exact (min_le_left _ _).trans_lt (by linarith)
    refine L.isUnitSpeedHeightFlow.contMDiffWithinAt_flowMap_of_eqOn_nhds hNo ⟨⟨h₀, ht₀, ht₀'⟩, ht₀η⟩ (g := g) ?_ ?_
    · have hsub : L.isUnitSpeedHeightFlow.flowDomain ∩ {p | p.2 ≤ η} ∩ N ⊆ V ×ˢ Ioo (-(k.flowBox i).radius) (k.flowBox i).radius := fun p hp =>
        ⟨hp.2.1, ⟨by linarith [hp.1.1.2.1, (k.flowBox i).radius_pos], lt_of_le_of_lt hp.1.2 hηδ⟩⟩
      refine ContMDiffOn.mono ?_ hsub
      have h1 : ContMDiffOn ((modelWithCornersEuclideanHalfSpace (n + 1)).prod 𝓘(ℝ, ℝ))
          𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)) × ℝ) ∞
          (fun p : W × ℝ => ((e p.1, p.2) : EuclideanSpace ℝ (Fin (n + 1)) × ℝ))
          (V ×ˢ Ioo (-(k.flowBox i).radius) (k.flowBox i).radius) :=
        ((contMDiffOn_extChartAt (I := modelWithCornersEuclideanHalfSpace (n + 1))
          (x := ((i : ↥k.centers) : W)) (n := ∞)).comp contMDiffOn_fst
          fun p hp => by
            rw [← extChartAt_source (I := modelWithCornersEuclideanHalfSpace (n + 1))]
            exact hp.1.1).prodMk_space contMDiffOn_snd
      have h2 : ContMDiffOn ((modelWithCornersEuclideanHalfSpace (n + 1)).prod 𝓘(ℝ, ℝ))
          𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) ∞
          (fun p : W × ℝ => (k.flowBox i).solution (e p.1, p.2)) (V ×ˢ Ioo (-(k.flowBox i).radius) (k.flowBox i).radius) :=
        (k.flowBox i).contDiffOn.comp_contMDiffOn_of_mapsTo h1 fun p hp => ⟨hp.1.2, hp.2⟩
      refine (contMDiffOn_extChartAt_symm (I := modelWithCornersEuclideanHalfSpace (n + 1)) _).comp
        h2 fun p hp => ?_
      exact (k.flowBox i).mem_target_of_mem_halfSpace _ hp.1.2 _ hp.2 (mem_halfSpace.2 (k.pos_of_mem_chartRegion i _ (k.solution_mem_chartRegion i _ hp.1.2 _ hp.2)).le)
    · rintro ⟨w, t⟩ ⟨⟨⟨hw0, ht, ht'⟩, htη⟩, hw', -⟩
      have htη' : t ≤ η := htη
      have := IsUnitSpeedHeightFlow.IsForwardIntegralCurve.eq_flow L.isUnitSpeedHeightFlow hw0 (by linarith) (ProductFieldData.IsForwardCurve.of_flowBox (k.flowBox i) (k.pos_of_mem_chartRegion i)
        (k.solution_mem_chartRegion i) hw'.1 hw'.2 (lt_of_le_of_lt htη' hηδ)) ht' (t := t) ⟨ht, le_rfl⟩
      exact this.symm

theorem exists_contMDiffOn_neg_flowMap_short_time (L : SublevelData n S₀ β Y a a') :
    ∃ η > (0 : ℝ), ContMDiffOn ((modelWithCornersEuclideanHalfSpace (n + 1)).prod 𝓘(ℝ, ℝ))
      (modelWithCornersEuclideanHalfSpace (n + 1)) ∞ L.isUnitSpeedHeightFlow_neg.flowMap (L.isUnitSpeedHeightFlow_neg.flowDomain ∩ {p | p.2 ≤ η}) := by
  obtain ⟨k⟩ := L.nonempty_localFlowBoxCover
  set η : ℝ := min k.uniformTime (k.innerWidth / 2) with hη
  have hηpos : 0 < η := lt_min k.uniformTime_pos (by linarith [k.innerWidth_pos])
  refine ⟨η, hηpos, ?_⟩
  rintro ⟨w₀, t₀⟩ ⟨⟨h₀, ht₀, ht₀'⟩, ht₀η⟩
  have h₀' : β w₀ ≤ a := by have : 0 ≤ a - β w₀ := h₀; linarith
  have ht₀'' : t₀ ≤ β w₀ := by have : t₀ ≤ a - (a - β w₀) := ht₀'; linarith
  by_cases hw : β w₀ < k.innerWidth
  · set N : Set (W × ℝ) := {p | β p.1 < k.innerWidth} with hN
    have hNo : N ∈ 𝓝 (w₀, t₀) :=
      ((isOpen_Iio.preimage L.bottom.contMDiff_height.continuous).preimage continuous_fst).mem_nhds hw
    set g : W × ℝ → W := fun p => k.collar.extendedMap (k.collar.footPoint p.1, β p.1 - p.2) with hg
    refine L.isUnitSpeedHeightFlow_neg.contMDiffWithinAt_flowMap_of_eqOn_nhds hNo ⟨⟨h₀, ht₀, ht₀'⟩, ht₀η⟩ (g := g) ?_ ?_
    · have hin : ContMDiffOn ((modelWithCornersEuclideanHalfSpace (n + 1)).prod 𝓘(ℝ, ℝ))
          ((modelWithCornersEuclideanHalfSpace (n + 1)).prod 𝓘(ℝ, ℝ)) ∞
          (fun p : W × ℝ => ((k.collar.footPoint p.1, β p.1 - p.2) : W × ℝ)) (L.isUnitSpeedHeightFlow_neg.flowDomain ∩ {p | p.2 ≤ η} ∩ N) := by
        refine ContMDiffOn.prodMk ?_ ?_
        · refine k.collar.contMDiffOn_footPoint.comp contMDiffOn_fst fun p hp => ⟨?_, ?_⟩
          · have h1 : p.2 ≤ a - (a - β p.1) := hp.1.1.2.2; have h2 : 0 ≤ p.2 := hp.1.1.2.1; linarith
          · have : β p.1 < k.innerWidth := hp.2; linarith [k.innerWidth_le_width]
        · exact ((L.bottom.contMDiff_height.comp contMDiff_fst).sub contMDiff_snd).contMDiffOn
      refine k.collar.contMDiffOn_extendedMap.comp hin fun p hp => ⟨k.collar.footPoint_mem _ ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      · have h1 : p.2 ≤ a - (a - β p.1) := hp.1.1.2.2; have h2 : 0 ≤ p.2 := hp.1.1.2.1; linarith
      · have : β p.1 < k.innerWidth := hp.2; linarith [k.innerWidth_le_width]
      · have h1 : p.2 ≤ a - (a - β p.1) := hp.1.1.2.2
        show 0 ≤ β p.1 - p.2; linarith
      · have h1 : β p.1 < k.innerWidth := hp.2; have h2 : 0 ≤ p.2 := hp.1.1.2.1
        show β p.1 - p.2 ≤ k.collar.width; linarith [k.innerWidth_le_width]
    · rintro ⟨w, t⟩ ⟨⟨⟨hw0, ht, ht'⟩, -⟩, hwN⟩
      have hwN' : β w < k.innerWidth := hwN
      have ht'' : t ≤ β w := by have : t ≤ a - (a - β w) := ht'; linarith
      have hwC : β w ≤ k.collar.width := by linarith [k.innerWidth_le_width]
      have := IsUnitSpeedHeightFlow.IsForwardIntegralCurve.eq_flow L.isUnitSpeedHeightFlow_neg hw0 (by have : 0 ≤ a - β w := hw0; linarith [k.innerWidth_lt_level])
        ((isForwardCurve_neg_collarMap_reverse L.bottom k.collar hwC).mono (T' := t) ht'') (by linarith) (t := t) ⟨ht, le_rfl⟩
      simp only [IsUnitSpeedHeightFlow.flowMap_apply, hg]
      rw [k.collar.extendedMap_apply (k.collar.footPoint_mem w ⟨by linarith, hwC⟩)]
      exact this.symm
  · push Not at hw
    obtain ⟨i, hi, hws, hwb⟩ := k.exists_finiteCenter_mem_ball w₀ (by linarith [k.innerWidth_pos]) h₀'
    set e := extChartAt (modelWithCornersEuclideanHalfSpace (n + 1)) ((i : ↥k.centers) : W) with he
    set V : Set W := e.source ∩ e ⁻¹' ball (e (i : W)) (k.flowBox i).radius with hV
    have hVo : IsOpen V := isOpen_extChartAt_preimage' _ isOpen_ball
    set N : Set (W × ℝ) := V ×ˢ univ with hN
    have hNo : N ∈ 𝓝 (w₀, t₀) := prod_mem_nhds (hVo.mem_nhds ⟨hws, hwb⟩) univ_mem
    set g : W × ℝ → W := fun p => e.symm ((k.flowBox i).solution (e p.1, -p.2)) with hg
    have hηδ : η < (k.flowBox i).radius := by
      have := k.uniformTime_le_half_radius i hi; have := (k.flowBox i).radius_pos
      exact (min_le_left _ _).trans_lt (by linarith)
    have hδ : (k.flowBox i).neg.radius = (k.flowBox i).radius := rfl
    have hΦ' : ∀ x ∈ ball (e (i : W)) (k.flowBox i).neg.radius,
        ∀ t ∈ Ioo (-(k.flowBox i).neg.radius) (k.flowBox i).neg.radius, (k.flowBox i).neg.solution (x, t) ∈ k.chartRegion i := fun x hx t ht => by
      rw [hδ] at ht
      exact k.solution_mem_chartRegion i x hx (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
    refine L.isUnitSpeedHeightFlow_neg.contMDiffWithinAt_flowMap_of_eqOn_nhds hNo ⟨⟨h₀, ht₀, ht₀'⟩, ht₀η⟩ (g := g) ?_ ?_
    · have hsub : L.isUnitSpeedHeightFlow_neg.flowDomain ∩ {p | p.2 ≤ η} ∩ N ⊆ V ×ˢ Ioo (-(k.flowBox i).radius) (k.flowBox i).radius := fun p hp =>
        ⟨hp.2.1, ⟨by linarith [hp.1.1.2.1, (k.flowBox i).radius_pos], lt_of_le_of_lt hp.1.2 hηδ⟩⟩
      refine ContMDiffOn.mono ?_ hsub
      have h1 : ContMDiffOn ((modelWithCornersEuclideanHalfSpace (n + 1)).prod 𝓘(ℝ, ℝ))
          𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)) × ℝ) ∞
          (fun p : W × ℝ => ((e p.1, p.2) : EuclideanSpace ℝ (Fin (n + 1)) × ℝ))
          (V ×ˢ Ioo (-(k.flowBox i).radius) (k.flowBox i).radius) :=
        ((contMDiffOn_extChartAt (I := modelWithCornersEuclideanHalfSpace (n + 1))
          (x := ((i : ↥k.centers) : W)) (n := ∞)).comp contMDiffOn_fst
          fun p hp => by
            rw [← extChartAt_source (I := modelWithCornersEuclideanHalfSpace (n + 1))]
            exact hp.1.1).prodMk_space contMDiffOn_snd
      have h2 : ContMDiffOn ((modelWithCornersEuclideanHalfSpace (n + 1)).prod 𝓘(ℝ, ℝ))
          𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) ∞
          (fun p : W × ℝ => (k.flowBox i).neg.solution (e p.1, p.2)) (V ×ˢ Ioo (-(k.flowBox i).radius) (k.flowBox i).radius) :=
        (k.flowBox i).neg.contDiffOn.comp_contMDiffOn_of_mapsTo h1 fun p hp => ⟨hp.1.2, hp.2⟩
      refine (contMDiffOn_extChartAt_symm (I := modelWithCornersEuclideanHalfSpace (n + 1)) _).comp
        h2 fun p hp => ?_
      exact (k.flowBox i).neg.mem_target_of_mem_halfSpace _ hp.1.2 _ hp.2 (mem_halfSpace.2 (k.pos_of_mem_chartRegion i _ (hΦ' _ hp.1.2 _ hp.2)).le)
    · rintro ⟨w, t⟩ ⟨⟨⟨hw0, ht, ht'⟩, htη⟩, hw', -⟩
      have htη' : t ≤ η := htη
      have := IsUnitSpeedHeightFlow.IsForwardIntegralCurve.eq_flow L.isUnitSpeedHeightFlow_neg hw0 (by have : 0 ≤ a - β w := hw0; linarith [hw'.1])
        (ProductFieldData.IsForwardCurve.of_flowBox (k.flowBox i).neg (k.pos_of_mem_chartRegion i) hΦ' hw'.1 hw'.2 (lt_of_le_of_lt htη' hηδ))
        ht' (t := t) ⟨ht, le_rfl⟩
      exact this.symm

theorem contMDiffOn_flowMap (L : SublevelData n S₀ β Y a a') :
    ContMDiffOn ((modelWithCornersEuclideanHalfSpace (n + 1)).prod 𝓘(ℝ, ℝ))
      (modelWithCornersEuclideanHalfSpace (n + 1)) ∞ L.isUnitSpeedHeightFlow.flowMap L.isUnitSpeedHeightFlow.flowDomain := by
  obtain ⟨η, hη, hbase⟩ := L.exists_contMDiffOn_flowMap_short_time
  exact L.isUnitSpeedHeightFlow.contMDiffOn_flowMap_of_contMDiffOn_short_time hη hbase

def foot (L : SublevelData n S₀ β Y a a') (w : W) : W := L.isUnitSpeedHeightFlow_neg.flow w (β w)

theorem foot_mem (L : SublevelData n S₀ β Y a a') {w : W} (hw : β w ≤ a) : L.foot w ∈ S₀ := by
  have h0 : 0 ≤ a - β w := by linarith
  have hL : a - β w ≤ a := by linarith [L.bottom.height_nonneg w]
  have := L.isUnitSpeedHeightFlow_neg.height_flow h0 hL (t := β w) ⟨L.bottom.height_nonneg w, by linarith⟩
  refine (L.bottom.height_eq_zero_iff _).1 ?_
  have h : a - β (L.isUnitSpeedHeightFlow_neg.flow w (β w)) = a - β w + β w := this
  show β (L.isUnitSpeedHeightFlow_neg.flow w (β w)) = 0
  linarith

theorem flow_foot (L : SublevelData n S₀ β Y a a') {w : W} (hw : β w ≤ a) :
    L.isUnitSpeedHeightFlow.flow (L.foot w) (β w) = w := by
  have h0 : 0 ≤ a - β w := by linarith
  have hL : a - β w ≤ a := by linarith [L.bottom.height_nonneg w]
  have hf0 : β (L.foot w) = 0 := (L.bottom.height_eq_zero_iff _).2 (L.foot_mem hw)
  have h : ProductFieldData.IsForwardCurve Y (L.foot w) (β w) fun s => L.isUnitSpeedHeightFlow_neg.flow w (β w - s) := by
    refine ⟨(L.isUnitSpeedHeightFlow_neg.continuousOn_flow h0 hL).comp (continuous_sub_left (β w)).continuousOn fun r hr =>
        ⟨by linarith [hr.2], by linarith [hr.1]⟩, by simp [foot], fun r hr => ?_, fun r hr =>
        L.isUnitSpeedHeightFlow_neg.flow_mem_interior h0 hL ⟨by linarith [hr.2], by linarith [hr.1]⟩⟩
    have hφ : HasDerivAt (fun r : ℝ => β w - r) (-1) r := by
      simpa using (hasDerivAt_id r).const_sub (β w)
    exact (ProductFieldData.hasMFDerivAt_comp_of_hasDerivAt (γ := L.isUnitSpeedHeightFlow_neg.flow w) hφ
      (L.isUnitSpeedHeightFlow_neg.hasMFDerivAt_flow h0 hL ⟨by linarith [hr.2], by linarith [hr.1]⟩)).congr_mfderiv
      (by rw [neg_one_smul, neg_neg])
  have := IsUnitSpeedHeightFlow.IsForwardIntegralCurve.eq_flow L.isUnitSpeedHeightFlow (w := L.foot w) (by rw [hf0]) (by rw [hf0]; exact L.level_pos.le) h
    (by rw [hf0]; linarith) (t := β w) ⟨L.bottom.height_nonneg w, le_rfl⟩
  simp only [sub_self] at this
  rw [← this]
  exact L.isUnitSpeedHeightFlow_neg.flow_zero h0 hL

theorem foot_flow (L : SublevelData n S₀ β Y a a') {x : W} (hx : x ∈ S₀) {t : ℝ} (ht : t ∈ Icc 0 a) :
    L.foot (L.isUnitSpeedHeightFlow.flow x t) = x := by
  have hβx : β x = 0 := (L.bottom.height_eq_zero_iff x).2 hx
  have h0 : 0 ≤ β x := by rw [hβx]
  have hL : β x ≤ a := by rw [hβx]; exact L.level_pos.le
  have ht' : t ∈ Icc 0 (a - β x) := by rw [hβx, sub_zero]; exact ht
  have hβt : β (L.isUnitSpeedHeightFlow.flow x t) = t := by rw [L.isUnitSpeedHeightFlow.height_flow h0 hL ht', hβx, zero_add]
  have h : ProductFieldData.IsForwardCurve (fun y => -Y y) (L.isUnitSpeedHeightFlow.flow x t) t fun s => L.isUnitSpeedHeightFlow.flow x (t - s) := by
    refine ⟨(L.isUnitSpeedHeightFlow.continuousOn_flow h0 hL).comp (continuous_sub_left t).continuousOn fun r hr =>
        ⟨by linarith [hr.2], by linarith [hr.1, ht'.2]⟩, by simp, fun r hr => ?_, fun r hr =>
        L.isUnitSpeedHeightFlow.flow_mem_interior h0 hL ⟨by linarith [hr.2], by linarith [hr.1, ht'.2]⟩⟩
    have hφ : HasDerivAt (fun r : ℝ => t - r) (-1) r := by simpa using (hasDerivAt_id r).const_sub t
    exact (ProductFieldData.hasMFDerivAt_comp_of_hasDerivAt (γ := L.isUnitSpeedHeightFlow.flow x) hφ
      (L.isUnitSpeedHeightFlow.hasMFDerivAt_flow h0 hL ⟨by linarith [hr.2], by linarith [hr.1, ht'.2]⟩)).congr_mfderiv
      (by rw [neg_one_smul])
  have := IsUnitSpeedHeightFlow.IsForwardIntegralCurve.eq_flow L.isUnitSpeedHeightFlow_neg (w := L.isUnitSpeedHeightFlow.flow x t) (by rw [hβt]; linarith [ht.2])
    (by rw [hβt]; linarith [ht.1]) h (by rw [hβt]; linarith) (t := t) ⟨ht.1, le_rfl⟩
  simp only [sub_self] at this
  unfold foot
  rw [hβt, ← this, L.isUnitSpeedHeightFlow.flow_zero h0 hL]

theorem contMDiffOn_foot (L : SublevelData n S₀ β Y a a') :
    ContMDiffOn (modelWithCornersEuclideanHalfSpace (n + 1))
      (modelWithCornersEuclideanHalfSpace (n + 1)) ∞ L.foot (β ⁻¹' Iic a) := by
  obtain ⟨η, hη, hbase⟩ := L.exists_contMDiffOn_neg_flowMap_short_time
  refine (L.isUnitSpeedHeightFlow_neg.contMDiffOn_flowMap_of_contMDiffOn_short_time hη hbase).comp (s := β ⁻¹' Iic a)
    (f := fun w : W => ((w, β w) : W × ℝ)) (contMDiff_id.prodMk L.bottom.contMDiff_height).contMDiffOn
    fun w hw => ?_
  have hw' : β w ≤ a := hw
  refine ⟨?_, L.bottom.height_nonneg w, ?_⟩
  · show 0 ≤ a - β w; linarith
  · show β w ≤ a - (a - β w); linarith

theorem injOn_flowMap (L : SublevelData n S₀ β Y a a') : InjOn L.isUnitSpeedHeightFlow.flowMap (S₀ ×ˢ Icc 0 a) := by
  rintro ⟨x, t⟩ ⟨hx, ht⟩ ⟨x', t'⟩ ⟨hx', ht'⟩ h
  simp only [IsUnitSpeedHeightFlow.flowMap_apply] at h
  have hβx : β x = 0 := (L.bottom.height_eq_zero_iff x).2 hx
  have hβx' : β x' = 0 := (L.bottom.height_eq_zero_iff x').2 hx'
  have htt : t = t' := by
    have h1 := L.isUnitSpeedHeightFlow.height_flow (w := x) (by rw [hβx]) (by rw [hβx]; exact L.level_pos.le) (t := t)
      ⟨ht.1, by rw [hβx]; linarith [ht.2]⟩
    have h2 := L.isUnitSpeedHeightFlow.height_flow (w := x') (by rw [hβx']) (by rw [hβx']; exact L.level_pos.le) (t := t')
      ⟨ht'.1, by rw [hβx']; linarith [ht'.2]⟩
    rw [h, h2, hβx, hβx'] at h1; linarith
  subst htt
  have := congrArg L.foot h
  rw [L.foot_flow hx ht, L.foot_flow hx' ht'] at this
  exact Prod.ext this rfl

theorem image_flowMap (L : SublevelData n S₀ β Y a a') : L.isUnitSpeedHeightFlow.flowMap '' (S₀ ×ˢ Icc 0 a) = β ⁻¹' Icc 0 a := by
  refine Subset.antisymm ?_ fun w hw => ?_
  · rintro _ ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩
    have hβx : β x = 0 := (L.bottom.height_eq_zero_iff x).2 hx
    rw [mem_preimage, IsUnitSpeedHeightFlow.flowMap_apply, L.isUnitSpeedHeightFlow.height_flow (by rw [hβx]) (by rw [hβx]; exact L.level_pos.le)
      ⟨ht.1, by rw [hβx]; linarith [ht.2]⟩, hβx, zero_add]
    exact ht
  · exact ⟨(L.foot w, β w), ⟨L.foot_mem hw.2, hw⟩, L.flow_foot hw.2⟩

end SublevelData

end ClassicalDifferentialTopology.ClassicalTopology.ManifoldBoundaryCollar

namespace ClassicalDifferentialTopology.ClassicalTopology.ManifoldTriad

open ClassicalDifferentialTopology.ClassicalTopology.ManifoldBoundaryCollar

variable {n : ℕ} (C : ManifoldTriad n)

structure SublevelProductFlow (f : C.total → ℝ) (a : ℝ) where
  flow : C.total × ℝ → C.total
  foot : C.total → C.total
  contMDiffOn_flow : ContMDiffOn ((𝓡∂ (n + 1)).prod 𝓘(ℝ, ℝ)) (𝓡∂ (n + 1)) ∞ flow (range C.incomingInclusion ×ˢ Icc 0 a)
  contMDiffOn_foot : ContMDiffOn (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) ∞ foot (f ⁻¹' Iic a)
  flow_zero : ∀ w ∈ range C.incomingInclusion, flow (w, 0) = w
  apply_flow_eq : ∀ w ∈ range C.incomingInclusion, ∀ t ∈ Icc (0 : ℝ) a, f (flow (w, t)) = t
  flow_mem_interior : ∀ w ∈ range C.incomingInclusion, ∀ t ∈ Ioc (0 : ℝ) a, flow (w, t) ∈ (𝓡∂ (n + 1)).interior C.total
  foot_mem_range : ∀ w, f w ≤ a → foot w ∈ range C.incomingInclusion
  flow_foot : ∀ w, f w ≤ a → flow (foot w, f w) = w
  foot_flow : ∀ w ∈ range C.incomingInclusion, ∀ t ∈ Icc (0 : ℝ) a, foot (flow (w, t)) = w
  injOn_flow : InjOn flow (range C.incomingInclusion ×ˢ Icc 0 a)
  flow_image_eq_preimage_Icc : flow '' (range C.incomingInclusion ×ˢ Icc 0 a) = f ⁻¹' Icc 0 a

theorem sublevelData_of_directionalDeriv_eq_one {f : C.total → ℝ} (hf : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ, ℝ) ∞ f)
    (h0 : f ⁻¹' {0} = range C.incomingInclusion) (h1 : f ⁻¹' {1} = range C.outgoingInclusion) (h01 : ∀ x, f x ∈ Icc (0 : ℝ) 1)
    {a a' : ℝ} (ha : 0 < a) (haa' : a < a') (ha' : a' ≤ 1)
    {X : (x : C.total) → TangentSpace (𝓡∂ (n + 1)) x}
    (hX : ContMDiff (𝓡∂ (n + 1)) (𝓡∂ (n + 1)).tangent ∞ (fun x => (⟨x, X x⟩ : TangentBundle (𝓡∂ (n + 1)) C.total)))
    (hddir : ∀ x, f x < a' → directionalDeriv f x (X x) = 1) : SublevelData n (range C.incomingInclusion) f X a a' where
  bottom :=
    { subset_boundary := C.range_incomingInclusion_subset_boundary
      isOpen_in_boundary := fun z hz =>
        ⟨(range C.outgoingInclusion)ᶜ, (isCompact_range C.continuous_outgoingInclusion).isClosed.isOpen_compl.mem_nhds
          (fun h => Set.disjoint_left.1 C.disjoint_range hz h), fun w hw => by
          have := C.range_union_range_eq_boundary.symm ▸ hw.2
          exact this.resolve_right hw.1⟩
      contMDiff_height := hf
      contMDiff_vectorField := hX
      height_eq_zero_iff := fun x => by rw [← h0]; simp
      height_nonneg := fun x => (h01 x).1
      normalCoord_pos := fun z hz => by
        have hz0 : f z = 0 := by
          have : z ∈ f ⁻¹' {0} := h0.symm ▸ hz
          simpa using this
        exact normalCoord_pos_of_directionalDeriv_pos (hf.mdifferentiableAt (by simp)) (fun w => by rw [hz0]; exact (h01 w).1)
          (by rw [hddir z (by rw [hz0]; linarith)]; exact one_pos)
      directionalDeriv_eq_one := by
        have hS : range C.incomingInclusion ⊆ f ⁻¹' Iio a' := fun z hz => by
          have : z ∈ f ⁻¹' {0} := h0.symm ▸ hz
          have hz0 : f z = 0 := by simpa using this
          show f z < a'; rw [hz0]; linarith
        exact Filter.eventually_of_mem (((isOpen_Iio.preimage hf.continuous)).mem_nhdsSet.2 hS)
          fun x hx => hddir x hx }
  level_pos := ha
  level_lt_margin := haa'
  directionalDeriv_eq_one := hddir
  mem_interior_of_pos_of_lt_margin := fun x hx0 hx1 => by
    rw [← ModelWithCorners.compl_boundary, mem_compl_iff, ← C.range_union_range_eq_boundary]
    rintro (h | h)
    · have : x ∈ f ⁻¹' {0} := h0.symm ▸ h
      have : f x = 0 := by simpa using this
      linarith
    · have : x ∈ f ⁻¹' {1} := h1.symm ▸ h
      have : f x = 1 := by simpa using this
      linarith

theorem nonempty_sublevelProductFlow {f : C.total → ℝ} (hf : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ, ℝ) ∞ f)
    (h0 : f ⁻¹' {0} = range C.incomingInclusion) (h1 : f ⁻¹' {1} = range C.outgoingInclusion) (h01 : ∀ x, f x ∈ Icc (0 : ℝ) 1)
    {a a' : ℝ} (ha : 0 < a) (haa' : a < a') (ha' : a' ≤ 1)
    (hcrit : ∀ x, f x ≤ a' → mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, ℝ) f x ≠ 0) : Nonempty (C.SublevelProductFlow f a) := by
  set a'' : ℝ := (a + a') / 2 with ha''
  obtain ⟨X, hX, hddir⟩ := exists_vectorField_directionalDeriv_eq_one_on hf (show a'' < a' by rw [ha'']; linarith) hcrit
  set L := C.sublevelData_of_directionalDeriv_eq_one hf h0 h1 h01 ha (show a < a'' by rw [ha'']; linarith) (by rw [ha'']; linarith) hX
    (fun x hx => hddir x hx.le) with hL
  have hβ0 : ∀ w ∈ range C.incomingInclusion, f w = 0 := fun w hw => (L.bottom.height_eq_zero_iff w).2 hw
  refine ⟨⟨L.isUnitSpeedHeightFlow.flowMap, L.foot, ?_, L.contMDiffOn_foot, fun w hw => ?_, fun w hw t ht => ?_,
    fun w hw t ht => ?_, fun w hw => L.foot_mem hw, fun w hw => L.flow_foot hw,
    fun w hw t ht => L.foot_flow hw ht, L.injOn_flowMap, L.image_flowMap⟩⟩
  · refine L.contMDiffOn_flowMap.mono fun p hp => ⟨by rw [hβ0 p.1 hp.1], hp.2.1, ?_⟩
    rw [hβ0 p.1 hp.1]; linarith [hp.2.2]
  · exact L.isUnitSpeedHeightFlow.flow_zero (by rw [hβ0 w hw]) (by rw [hβ0 w hw]; exact ha.le)
  · rw [IsUnitSpeedHeightFlow.flowMap_apply, L.isUnitSpeedHeightFlow.height_flow (by rw [hβ0 w hw]) (by rw [hβ0 w hw]; exact ha.le)
      ⟨ht.1, by rw [hβ0 w hw]; linarith [ht.2]⟩, hβ0 w hw, zero_add]
  · have hft : f (L.isUnitSpeedHeightFlow.flow w t) = t := by
      rw [L.isUnitSpeedHeightFlow.height_flow (by rw [hβ0 w hw]) (by rw [hβ0 w hw]; exact ha.le)
        ⟨ht.1.le, by rw [hβ0 w hw]; linarith [ht.2]⟩, hβ0 w hw, zero_add]
    rw [IsUnitSpeedHeightFlow.flowMap_apply]
    exact L.mem_interior_of_pos_of_lt_margin _ (by rw [hft]; exact ht.1) (by rw [hft, ha'']; linarith [ht.2])

end ClassicalDifferentialTopology.ClassicalTopology.ManifoldTriad

end
