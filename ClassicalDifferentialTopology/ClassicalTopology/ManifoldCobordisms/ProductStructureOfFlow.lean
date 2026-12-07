import ClassicalDifferentialTopology.ClassicalTopology.ManifoldCobordisms.CollarFromVectorField
import ClassicalDifferentialTopology.ClassicalTopology.ManifoldCobordisms.GradientLikeVectorField

open scoped Topology Manifold ContDiff NNReal
open Set Function Filter Metric
open ClassicalDifferentialTopology.ClassicalTopology.ManifoldTriad

noncomputable section

namespace ClassicalDifferentialTopology.ClassicalTopology.ManifoldBoundaryCollar

variable {n : ℕ} {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace (n + 1)) W]
  [IsManifold (𝓡∂ (n + 1)) ∞ W] [T2Space W] [CompactSpace W]

variable (n) in
structure ProductFieldData (S₀ S₁ : Set W) (β : W → ℝ)
    (Y : (x : W) → TangentSpace (modelWithCornersEuclideanHalfSpace (n + 1)) x) : Prop where
  bottom : CollarFieldData n S₀ β Y
  top : CollarFieldData n S₁ (fun w => 1 - β w) (fun w => -Y w)
  union_eq_boundary : S₀ ∪ S₁ = (modelWithCornersEuclideanHalfSpace (n + 1)).boundary W
  directionalDeriv_eq_one : ∀ x, directionalDeriv (n := n) β x (Y x) = 1

namespace ProductFieldData

variable {S₀ S₁ : Set W} {β : W → ℝ} {Y : (x : W) → TangentSpace (𝓡∂ (n + 1)) x}

omit [T2Space W] [CompactSpace W] in
lemma height_le_one (P : ProductFieldData n S₀ S₁ β Y) (x : W) : β x ≤ 1 := by
  have : 0 ≤ 1 - β x := P.top.height_nonneg x
  linarith

omit [T2Space W] [CompactSpace W] in
lemma height_eq_one_iff (P : ProductFieldData n S₀ S₁ β Y) (x : W) : β x = 1 ↔ x ∈ S₁ := by
  have h := P.top.height_eq_zero_iff x
  simp only [sub_eq_zero] at h
  rw [← h]
  exact eq_comm

omit [T2Space W] [CompactSpace W] in
lemma mem_interior_of_pos_of_lt_one (P : ProductFieldData n S₀ S₁ β Y) {x : W} (h0 : 0 < β x) (h1 : β x < 1) :
    x ∈ (modelWithCornersEuclideanHalfSpace (n + 1)).interior W := by
  rw [← ModelWithCorners.compl_boundary, mem_compl_iff, ← P.union_eq_boundary]
  rintro (hx | hx)
  · exact h0.ne' ((P.bottom.height_eq_zero_iff x).2 hx)
  · exact h1.ne ((P.height_eq_one_iff x).2 hx)

omit [T2Space W] [CompactSpace W] in
theorem swap_ends (P : ProductFieldData n S₀ S₁ β Y) :
    ProductFieldData n S₁ S₀ (fun w => 1 - β w) (fun w => -Y w) where
  bottom := P.top
  top := by
    have h1 : (fun w => 1 - (1 - β w)) = β := funext fun w => by ring
    have h2 : (fun w => -(-Y w)) = Y := funext fun w => neg_neg _
    rw [h1, h2]; exact P.bottom
  union_eq_boundary := by rw [union_comm, P.union_eq_boundary]
  directionalDeriv_eq_one x := by
    rw [directionalDeriv_const_sub ((P.bottom.contMDiff_height.mdifferentiableAt (by simp))) 1, directionalDeriv_neg, neg_neg,
      P.directionalDeriv_eq_one]

end ProductFieldData

omit [T2Space W] [CompactSpace W] in
lemma vectorFieldInChart_neg (Y : (x : W) → TangentSpace (𝓡∂ (n + 1)) x) (p : W)
    (y : EuclideanSpace ℝ (Fin (n + 1))) :
    vectorFieldInChart p (fun w => -Y w) y = -vectorFieldInChart p Y y := by
  rw [vectorFieldInChart_eq_tangentCoordChange, vectorFieldInChart_eq_tangentCoordChange]
  exact ContinuousLinearMap.map_neg _ _

structure LocalChartFlow (Y : (x : W) → TangentSpace (𝓡∂ (n + 1)) x) (z : W) where
  radius : ℝ
  solution : EuclideanSpace ℝ (Fin (n + 1)) × ℝ → EuclideanSpace ℝ (Fin (n + 1))
  radius_pos : 0 < radius
  contDiffOn : ContDiffOn ℝ ∞ solution
    (ball (extChartAt (modelWithCornersEuclideanHalfSpace (n + 1)) z z) radius ×ˢ Ioo (-radius) radius)
  apply_zero : ∀ x ∈ ball (extChartAt (modelWithCornersEuclideanHalfSpace (n + 1)) z z) radius, solution (x, 0) = x
  mem_target_of_mem_halfSpace : ∀ x ∈ ball (extChartAt (modelWithCornersEuclideanHalfSpace (n + 1)) z z) radius,
    ∀ t ∈ Ioo (-radius) radius,
    solution (x, t) ∈ halfSpace (n + 1) →
      solution (x, t) ∈ (extChartAt (modelWithCornersEuclideanHalfSpace (n + 1)) z).target
  hasDerivAt : ∀ x ∈ ball (extChartAt (modelWithCornersEuclideanHalfSpace (n + 1)) z z) radius,
    ∀ t ∈ Ioo (-radius) radius, solution (x, t) ∈ halfSpace (n + 1) →
    HasDerivAt (fun s => solution (x, s)) (vectorFieldInChart z Y (solution (x, t))) t

namespace LocalChartFlow

variable {Y : (x : W) → TangentSpace (𝓡∂ (n + 1)) x} {z : W}

omit [IsManifold (𝓡∂ (n + 1)) ∞ W] [T2Space W] [CompactSpace W] in
def timeReverse (B : LocalChartFlow (fun w => -Y w) z) : LocalChartFlow Y z where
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
    rw [vectorFieldInChart_neg, smul_neg, neg_one_smul, neg_neg] at this
    exact this

end LocalChartFlow

namespace ProductFieldData

variable {S₀ S₁ : Set W} {β : W → ℝ} {Y : (x : W) → TangentSpace (𝓡∂ (n + 1)) x}

structure IsForwardCurve (Y : (x : W) → TangentSpace (𝓡∂ (n + 1)) x) (w : W) (T : ℝ) (γ : ℝ → W) : Prop where
  continuousOn : ContinuousOn γ (Icc 0 T)
  apply_zero : γ 0 = w
  hasMFDerivAt : ∀ t ∈ Ioo 0 T, HasMFDerivAt 𝓘(ℝ, ℝ) (modelWithCornersEuclideanHalfSpace (n + 1))
    γ t ((1 : ℝ →L[ℝ] ℝ).smulRight (Y (γ t)))
  mem_interior : ∀ t ∈ Ioo 0 T, γ t ∈ (modelWithCornersEuclideanHalfSpace (n + 1)).interior W

omit [CompactSpace W] in
theorem IsForwardCurve.eqOn (P : ProductFieldData n S₀ S₁ β Y) {w : W} {T : ℝ} {γ₁ γ₂ : ℝ → W}
    (h₁ : IsForwardCurve Y w T γ₁) (h₂ : IsForwardCurve Y w T γ₂) : EqOn γ₁ γ₂ (Icc 0 T) :=
  CollarFieldData.eqOn_of_forward_integral_curves P.bottom h₁.continuousOn h₂.continuousOn (by rw [h₁.apply_zero, h₂.apply_zero])
    h₁.hasMFDerivAt h₂.hasMFDerivAt h₁.mem_interior h₂.mem_interior

omit [IsManifold (𝓡∂ (n + 1)) ∞ W] [T2Space W] [CompactSpace W] in
theorem IsForwardCurve.mono {w : W} {T T' : ℝ} {γ : ℝ → W} (h : IsForwardCurve Y w T γ) (hT : T' ≤ T) : IsForwardCurve Y w T' γ :=
  ⟨h.continuousOn.mono (Icc_subset_Icc_right hT), h.apply_zero,
    fun t ht => h.hasMFDerivAt t ⟨ht.1, ht.2.trans_le hT⟩,
    fun t ht => h.mem_interior t ⟨ht.1, ht.2.trans_le hT⟩⟩

omit [T2Space W] [CompactSpace W] in
theorem IsForwardCurve.height_apply_eq_add (P : ProductFieldData n S₀ S₁ β Y) {w : W} {T : ℝ} {γ : ℝ → W} (h : IsForwardCurve Y w T γ)
    {t : ℝ} (ht : t ∈ Icc 0 T) : β (γ t) = β w + t := by
  have := CollarFieldData.height_eq_add_of_integral_curve P.bottom ht.1 (h.continuousOn.mono (Icc_subset_Icc_right ht.2))
    (fun s hs => h.hasMFDerivAt s ⟨hs.1, hs.2.trans_le ht.2⟩) fun s _ => P.directionalDeriv_eq_one _
  rw [h.apply_zero, sub_zero] at this
  exact this

omit [IsManifold (𝓡∂ (n + 1)) ∞ W] [T2Space W] [CompactSpace W] in
lemma hasMFDerivAt_comp_of_hasDerivAt {γ : ℝ → W} {φ : ℝ → ℝ} {s a : ℝ} (hφ : HasDerivAt φ a s)
    {v : TangentSpace (modelWithCornersEuclideanHalfSpace (n + 1)) (γ (φ s))}
    (h : HasMFDerivAt 𝓘(ℝ, ℝ) (modelWithCornersEuclideanHalfSpace (n + 1)) γ (φ s)
      ((1 : ℝ →L[ℝ] ℝ).smulRight v)) :
    HasMFDerivAt 𝓘(ℝ, ℝ) (modelWithCornersEuclideanHalfSpace (n + 1)) (γ ∘ φ) s
      ((1 : ℝ →L[ℝ] ℝ).smulRight (a • v)) := by
  have hl : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) φ s ((1 : ℝ →L[ℝ] ℝ).smulRight a) :=
    hφ.hasFDerivAt.hasMFDerivAt
  refine (h.comp s hl).congr_mfderiv ?_
  ext
  show ((1 : ℝ →L[ℝ] ℝ) (((1 : ℝ →L[ℝ] ℝ) (1 : ℝ)) • a)) • v = ((1 : ℝ →L[ℝ] ℝ) (1 : ℝ)) • (a • v)
  simp

omit [T2Space W] [CompactSpace W] in
theorem IsForwardCurve.of_bottomCollar (P : ProductFieldData n S₀ S₁ β Y) (C : CollarFieldData.SmoothFlowEmbedding P.bottom) {w : W}
    (hw : β w ≤ C.width) : IsForwardCurve Y w (C.width - β w) fun t => C.map (⟨C.footPoint w, C.footPoint_mem w ⟨P.bottom.height_nonneg w, hw⟩⟩, β w + t) := by
  have hw' : w ∈ (β ⁻¹' Icc 0 C.width : Set W) := ⟨P.bottom.height_nonneg w, hw⟩
  set x : ↥S₀ := ⟨C.footPoint w, C.footPoint_mem w hw'⟩ with hx
  have h0 : 0 ≤ β w := P.bottom.height_nonneg w
  refine ⟨?_, ?_, fun t ht => ?_, fun t ht => ?_⟩
  · exact (C.continuousOn_curve x).comp (continuousOn_const.add continuousOn_id) fun t ht =>
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
  · simp only [add_zero]; exact C.map_footPoint w hw'
  · have hφ : HasDerivAt (fun t : ℝ => β w + t) 1 t := by
      simpa using (hasDerivAt_id t).const_add (β w)
    exact (hasMFDerivAt_comp_of_hasDerivAt (γ := fun s => C.map (x, s)) hφ
      (C.hasMFDerivAt_map x (β w + t) ⟨by linarith [ht.1], by linarith [ht.2]⟩)).congr_mfderiv
      (by rw [one_smul])
  · exact C.map_mem_interior x (β w + t) ⟨by linarith [ht.1], by linarith [ht.2]⟩

omit [T2Space W] [CompactSpace W] in
theorem IsForwardCurve.of_topCollar (P : ProductFieldData n S₀ S₁ β Y) (C : CollarFieldData.SmoothFlowEmbedding P.top) {w : W}
    (hw : 1 - β w ≤ C.width) :
    IsForwardCurve Y w (1 - β w) fun t => C.map (⟨C.footPoint w, C.footPoint_mem w ⟨P.top.height_nonneg w, hw⟩⟩, (1 - β w) - t) := by
  have hw' : w ∈ ((fun w => 1 - β w) ⁻¹' Icc 0 C.width : Set W) := ⟨P.top.height_nonneg w, hw⟩
  set x : ↥S₁ := ⟨C.footPoint w, C.footPoint_mem w hw'⟩ with hx
  have h0 : 0 ≤ 1 - β w := P.top.height_nonneg w
  refine ⟨?_, ?_, fun t ht => ?_, fun t ht => ?_⟩
  · exact (C.continuousOn_curve x).comp (continuousOn_const.sub continuousOn_id) fun t ht =>
      ⟨by linarith [ht.2], by linarith [ht.1]⟩
  · simp only [sub_zero]; exact C.map_footPoint w hw'
  · have hφ : HasDerivAt (fun t : ℝ => (1 - β w) - t) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub (1 - β w)
    exact (hasMFDerivAt_comp_of_hasDerivAt (γ := fun s => C.map (x, s)) hφ
      (C.hasMFDerivAt_map x ((1 - β w) - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩)).congr_mfderiv
      (by rw [neg_one_smul, neg_neg])
  · exact C.map_mem_interior x ((1 - β w) - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩

omit [T2Space W] [CompactSpace W] in
theorem IsForwardCurve.of_flowBox {z : W} (B : LocalChartFlow Y z) {U : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hU : ∀ y ∈ U, 0 < y 0)
    (hBU : ∀ x ∈ ball (extChartAt (modelWithCornersEuclideanHalfSpace (n + 1)) z z) B.radius,
      ∀ t ∈ Ioo (-B.radius) B.radius, B.solution (x, t) ∈ U)
    {w : W} (hws : w ∈ (extChartAt (modelWithCornersEuclideanHalfSpace (n + 1)) z).source)
    (hwb : extChartAt (modelWithCornersEuclideanHalfSpace (n + 1)) z w ∈
      ball (extChartAt (modelWithCornersEuclideanHalfSpace (n + 1)) z z) B.radius)
    {T : ℝ} (hT : T < B.radius) :
    IsForwardCurve Y w T fun t => (extChartAt (modelWithCornersEuclideanHalfSpace (n + 1)) z).symm
      (B.solution (extChartAt (modelWithCornersEuclideanHalfSpace (n + 1)) z w, t)) := by
  set e := extChartAt (modelWithCornersEuclideanHalfSpace (n + 1)) z with he
  have hH : ∀ t ∈ Ioo (-B.radius) B.radius, B.solution (e w, t) ∈ halfSpace (n + 1) := fun t ht =>
    mem_halfSpace.2 (hU _ (hBU _ hwb t ht)).le
  have htgt : ∀ t ∈ Ioo (-B.radius) B.radius, B.solution (e w, t) ∈ e.target := fun t ht =>
    B.mem_target_of_mem_halfSpace _ hwb t ht (hH t ht)
  refine ⟨?_, ?_, fun t ht => ?_, fun t ht => ?_⟩
  · refine (continuousOn_extChartAt_symm z).comp
      (B.contDiffOn.continuousOn.comp ((continuousOn_const (c := e w)).prodMk continuousOn_id)
        fun t ht => ⟨hwb, ⟨by linarith [ht.1, B.radius_pos], ht.2.trans_lt hT⟩⟩) fun t ht => ?_
    exact htgt t ⟨by linarith [ht.1, B.radius_pos], ht.2.trans_lt hT⟩
  · show e.symm (B.solution (e w, 0)) = w
    rw [B.apply_zero _ hwb]; exact e.left_inv hws
  · have ht' : t ∈ Ioo (-B.radius) B.radius := ⟨by linarith [ht.1, B.radius_pos], ht.2.trans hT⟩
    exact ClassicalDifferentialTopology.ClassicalTopology.VectorFieldFlow.hasMFDerivAt_extChartAt_symm_comp (X := Y) (x₀ := z)
      (B.hasDerivAt _ hwb t ht' (hH t ht'))
      (mem_interior_extChartAt_target (htgt t ht') (hU _ (hBU _ hwb t ht')))
  · have ht' : t ∈ Ioo (-B.radius) B.radius := ⟨by linarith [ht.1, B.radius_pos], ht.2.trans hT⟩
    have hsrc : e.symm (B.solution (e w, t)) ∈ (chartAt (EuclideanHalfSpace (n + 1)) z).source := by
      rw [← extChartAt_source (I := modelWithCornersEuclideanHalfSpace (n + 1))]
      exact e.map_target (htgt t ht')
    have := (extChartAt_apply_zero_pos_iff (p := z) hsrc).1
    rw [e.right_inv (htgt t ht')] at this
    exact this (hU _ (hBU _ hwb t ht'))

end ProductFieldData

omit [T2Space W] [CompactSpace W] in
theorem exists_flowBox_of_mem_interior {Y : (x : W) → TangentSpace (𝓡∂ (n + 1)) x}
    (hY : ContMDiff (modelWithCornersEuclideanHalfSpace (n + 1))
      (modelWithCornersEuclideanHalfSpace (n + 1)).tangent ∞
      (fun x => (⟨x, Y x⟩ : TangentBundle (modelWithCornersEuclideanHalfSpace (n + 1)) W)))
    {z : W}
    (hz : z ∈ (modelWithCornersEuclideanHalfSpace (n + 1)).interior W) :
    ∃ B : LocalChartFlow Y z, ∃ U : Set (EuclideanSpace ℝ (Fin (n + 1))), (∀ y ∈ U, 0 < y 0) ∧
      ∀ x ∈ ball (extChartAt (modelWithCornersEuclideanHalfSpace (n + 1)) z z) B.radius,
        ∀ t ∈ Ioo (-B.radius) B.radius, B.solution (x, t) ∈ U := by
  set e := extChartAt (modelWithCornersEuclideanHalfSpace (n + 1)) z with he
  have hx₀ : e z ∈ halfSpace (n + 1) := extChartAt_self_mem_halfSpace z
  have hz0 : 0 < (e z) 0 := (extChartAt_apply_zero_pos_iff (p := z) (mem_chart_source _ z)).2 hz
  obtain ⟨U₁, hU₁o, hzU₁, hU₁H, -⟩ := exists_isOpen_contDiffOn_vectorFieldInChart hY z
  set U : Set (EuclideanSpace ℝ (Fin (n + 1))) := U₁ ∩ ball (e z) ((e z) 0) with hU
  have hUo : IsOpen U := hU₁o.inter isOpen_ball
  have hzU : e z ∈ U := ⟨hzU₁, mem_ball_self hz0⟩
  have hUpos : ∀ y ∈ U, 0 < y 0 := by
    intro y hy
    have h1 : dist y (e z) < (e z) 0 := mem_ball.1 hy.2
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
    fun x hx t ht hH => (hΦode x hx t ht).2 hH⟩, U, hUpos, fun x hx t ht => (hΦode x hx t ht).1⟩

namespace ProductFieldData

variable {S₀ S₁ : Set W} {β : W → ℝ} {Y : (x : W) → TangentSpace (𝓡∂ (n + 1)) x}

omit [IsManifold (𝓡∂ (n + 1)) ∞ W] [T2Space W] [CompactSpace W] in
theorem IsForwardCurve.shift {w : W} {T : ℝ} {γ : ℝ → W} (h : IsForwardCurve Y w T γ) {s : ℝ} (hs : s ∈ Icc 0 T) :
    IsForwardCurve Y (γ s) (T - s) fun r => γ (r + s) := by
  refine ⟨h.continuousOn.comp (continuousOn_id.add continuousOn_const) fun r hr =>
      ⟨by linarith [hr.1, hs.1], by linarith [hr.2]⟩, by simp, fun r hr => ?_, fun r hr =>
      h.mem_interior _ ⟨by linarith [hr.1, hs.1], by linarith [hr.2]⟩⟩
  have hφ : HasDerivAt (fun r : ℝ => r + s) 1 r := (hasDerivAt_id r).add_const s
  exact (hasMFDerivAt_comp_of_hasDerivAt (γ := γ) hφ
    (h.hasMFDerivAt (r + s) ⟨by linarith [hr.1, hs.1], by linarith [hr.2]⟩)).congr_mfderiv
    (by rw [one_smul])

omit [CompactSpace W] in
theorem IsForwardCurve.append (P : ProductFieldData n S₀ S₁ β Y) {w : W} {T : ℝ} {γ : ℝ → W} (h : IsForwardCurve Y w T γ)
    {s T' : ℝ} (hs0 : 0 ≤ s) (hsT : s < T) {γ' : ℝ → W} (h' : IsForwardCurve Y (γ s) T' γ') (hT' : T ≤ s + T') :
    IsForwardCurve Y w (s + T') fun t => if t ≤ T then γ t else γ' (t - s) := by
  have hag : ∀ t ∈ Icc s T, γ t = γ' (t - s) := by
    intro t ht
    have h1 := (h.shift ⟨hs0, hsT.le⟩).eqOn P (h'.mono (by linarith)) (x := t - s)
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
    simpa using h1
  set f : ℝ → W := fun t => if t ≤ T then γ t else γ' (t - s) with hf
  have hf₁ : ∀ t, t ≤ T → f t = γ t := fun t ht => if_pos ht
  have hf₂ : ∀ t, s ≤ t → f t = γ' (t - s) := fun t ht => by
    by_cases htT : t ≤ T
    · rw [hf₁ t htT]; exact hag t ⟨ht, htT⟩
    · exact if_neg htT
  refine ⟨?_, by rw [hf₁ 0 (hs0.trans hsT.le)]; exact h.apply_zero, fun t ht => ?_, fun t ht => ?_⟩
  · have h1 : ContinuousOn f (Icc 0 T) := h.continuousOn.congr fun t ht => hf₁ t ht.2
    have h2 : ContinuousOn f (Icc T (s + T')) :=
      (h'.continuousOn.comp (continuous_sub_right s).continuousOn fun t ht =>
        ⟨by linarith [ht.1], by linarith [ht.2]⟩).congr fun t ht => hf₂ t (hsT.le.trans ht.1)
    have := h1.union_of_isClosed h2 isClosed_Icc isClosed_Icc
    rwa [Icc_union_Icc_eq_Icc (hs0.trans hsT.le) hT'] at this
  · rcases lt_or_ge t T with htT | hTt
    · have hev : f =ᶠ[𝓝 t] γ := by
        filter_upwards [Iio_mem_nhds htT] with r hr using hf₁ r (le_of_lt hr)
      have := (h.hasMFDerivAt t ⟨ht.1, htT⟩).congr_of_eventuallyEq hev
      exact this.congr_mfderiv (by rw [hf₁ t htT.le])
    · have hst : s < t := hsT.trans_le hTt
      have hev : f =ᶠ[𝓝 t] fun r => γ' (r - s) := by
        filter_upwards [Ioi_mem_nhds hst] with r hr using hf₂ r (le_of_lt hr)
      have hφ : HasDerivAt (fun r : ℝ => r - s) 1 t := (hasDerivAt_id t).sub_const s
      have hd := (hasMFDerivAt_comp_of_hasDerivAt (γ := γ') hφ
        (h'.hasMFDerivAt (t - s) ⟨by linarith, by linarith [ht.2]⟩)).congr_of_eventuallyEq hev
      exact hd.congr_mfderiv (by rw [one_smul, hf₂ t hst.le])
  · rcases lt_or_ge t T with htT | hTt
    · rw [hf₁ t htT.le]; exact h.mem_interior t ⟨ht.1, htT⟩
    · rw [hf₂ t (hsT.le.trans hTt)]
      exact h'.mem_interior (t - s) ⟨by linarith, by linarith [ht.2]⟩

theorem exists_uniform_isForwardCurve (P : ProductFieldData n S₀ S₁ β Y) :
    ∃ η > (0 : ℝ), ∀ w : W, ∃ γ, IsForwardCurve Y w (min η (1 - β w)) γ := by
  classical
  obtain ⟨C₀⟩ := CollarFieldData.exists_smoothCollar P.bottom
  obtain ⟨C₁⟩ := CollarFieldData.exists_smoothCollar P.top
  set K : Set W := {w | C₀.width / 2 ≤ β w ∧ β w ≤ 1 - C₁.width / 2} with hK
  have hKc : IsCompact K := by
    refine (IsClosed.inter (isClosed_le continuous_const P.bottom.contMDiff_height.continuous)
      (isClosed_le P.bottom.contMDiff_height.continuous continuous_const)).isCompact
  have hKint : ∀ w ∈ K, w ∈ (modelWithCornersEuclideanHalfSpace (n + 1)).interior W := fun w hw =>
    P.mem_interior_of_pos_of_lt_one (by linarith [hw.1, C₀.width_pos]) (by linarith [hw.2, C₁.width_pos])
  have hbox : ∀ z : ↥K, ∃ B : LocalChartFlow Y (z : W), ∃ U : Set (EuclideanSpace ℝ (Fin (n + 1))),
      (∀ y ∈ U, 0 < y 0) ∧
      ∀ x ∈ ball (extChartAt (modelWithCornersEuclideanHalfSpace (n + 1)) (z : W) z) B.radius,
        ∀ t ∈ Ioo (-B.radius) B.radius, B.solution (x, t) ∈ U := fun z =>
    exists_flowBox_of_mem_interior P.bottom.contMDiff_vectorField (hKint z z.2)
  choose B U hU hBU using hbox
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
  set η : ℝ := min η₁ (min (C₀.width / 2) (C₁.width / 2)) with hη
  have hηpos : 0 < η := lt_min hη₁ (lt_min (by linarith [C₀.width_pos]) (by linarith [C₁.width_pos]))
  refine ⟨η, hηpos, fun w => ?_⟩
  have hηC₀ : η ≤ C₀.width / 2 :=
    (min_le_right _ _).trans (min_le_left _ _)
  by_cases h0 : β w ≤ C₀.width / 2
  · refine ⟨_, (IsForwardCurve.of_bottomCollar P C₀ (by linarith [C₀.width_pos])).mono ?_⟩
    exact (min_le_left _ _).trans (by linarith)
  by_cases h1 : 1 - C₁.width / 2 ≤ β w
  · exact ⟨_, (IsForwardCurve.of_topCollar P C₁ (by linarith [C₁.width_pos])).mono (min_le_right _ _)⟩
  · push Not at h0 h1
    obtain ⟨i, hi, hwi⟩ : ∃ i ∈ T, w ∈ V i := by
      simpa only [mem_iUnion, exists_prop] using hT ⟨h0.le, h1.le⟩
    refine ⟨_, (IsForwardCurve.of_flowBox (B i) (hU i) (hBU i) hwi.1 hwi.2 (T := (B i).radius / 2)
      (by linarith [(B i).radius_pos])).mono ?_⟩
    exact (min_le_left _ _).trans ((min_le_left _ _).trans (hη₁le i hi))

theorem exists_forall_nat_isForwardCurve (P : ProductFieldData n S₀ S₁ β Y) :
    ∃ η > (0 : ℝ), ∀ k : ℕ, ∀ w : W, ∃ γ, IsForwardCurve Y w (min ((k + 1) * η) (1 - β w)) γ := by
  obtain ⟨η₀, hη₀, hloc⟩ := P.exists_uniform_isForwardCurve
  refine ⟨η₀ / 2, by linarith, fun k => ?_⟩
  induction k with
  | zero =>
    intro w
    obtain ⟨γ, hγ⟩ := hloc w
    refine ⟨γ, hγ.mono ?_⟩
    simp only [CharP.cast_eq_zero, zero_add, one_mul]
    exact min_le_min (by linarith) le_rfl
  | succ k ih =>
    intro w
    obtain ⟨γ, hγ⟩ := ih w
    set T : ℝ := min ((k + 1) * (η₀ / 2)) (1 - β w) with hT
    by_cases hcap : 1 - β w ≤ ((k : ℝ) + 1) * (η₀ / 2)
    · refine ⟨γ, ?_⟩
      have h1 : min (((k : ℝ) + 1) * (η₀ / 2)) (1 - β w) = 1 - β w := min_eq_right hcap
      have h2 : min (((↑(k + 1) : ℝ) + 1) * (η₀ / 2)) (1 - β w) = 1 - β w := by
        push_cast; exact min_eq_right (by nlinarith)
      rw [h2]; rw [hT, h1] at hγ; exact hγ
    · push Not at hcap
      have hTk : T = ((k : ℝ) + 1) * (η₀ / 2) := min_eq_left hcap.le
      set s : ℝ := (k : ℝ) * (η₀ / 2) with hs
      have hs0 : 0 ≤ s := by positivity
      have hsT : s < T := by rw [hTk, hs]; linarith
      have hsT' : s ∈ Icc 0 T := ⟨hs0, hsT.le⟩
      have hβs : β (γ s) = β w + s := hγ.height_apply_eq_add P hsT'
      obtain ⟨γ', hγ'⟩ := hloc (γ s)
      rw [hβs] at hγ'
      have hle : T ≤ s + min η₀ (1 - (β w + s)) := by
        rw [hTk, hs]
        have : ((k : ℝ) + 1) * (η₀ / 2) - (k : ℝ) * (η₀ / 2) = η₀ / 2 := by ring
        rcases le_total η₀ (1 - (β w + (k : ℝ) * (η₀ / 2))) with h | h
        · rw [min_eq_left h]; linarith
        · rw [min_eq_right h]; linarith
      refine ⟨_, (hγ.append P hs0 hsT hγ' hle).mono (le_of_eq ?_)⟩
      push_cast
      rw [hs]
      rcases le_total η₀ (1 - (β w + (k : ℝ) * (η₀ / 2))) with h | h
      · rw [min_eq_left h, min_eq_left (by linarith)]; ring
      · rw [min_eq_right h, min_eq_right (by linarith)]; ring

theorem exists_isForwardCurve (P : ProductFieldData n S₀ S₁ β Y) (w : W) : ∃ γ, IsForwardCurve Y w (1 - β w) γ := by
  obtain ⟨η, hη, h⟩ := P.exists_forall_nat_isForwardCurve
  obtain ⟨k, hk⟩ := exists_nat_ge (1 / η)
  obtain ⟨γ, hγ⟩ := h k w
  refine ⟨γ, ?_⟩
  have h1 : 1 ≤ ((k : ℝ) + 1) * η := by
    have := (div_le_iff₀ hη).1 hk
    nlinarith
  have h2 : 1 - β w ≤ (k + 1) * η := by linarith [P.bottom.height_nonneg w]
  rwa [min_eq_right h2] at hγ

def flow (P : ProductFieldData n S₀ S₁ β Y) (w : W) : ℝ → W := (P.exists_isForwardCurve w).choose

theorem isForwardCurve_flow (P : ProductFieldData n S₀ S₁ β Y) (w : W) : IsForwardCurve Y w (1 - β w) (P.flow w) :=
  (P.exists_isForwardCurve w).choose_spec

@[simp] theorem flow_zero (P : ProductFieldData n S₀ S₁ β Y) (w : W) : P.flow w 0 = w :=
  (P.isForwardCurve_flow w).apply_zero

theorem height_flow (P : ProductFieldData n S₀ S₁ β Y) (w : W) {t : ℝ} (ht : t ∈ Icc 0 (1 - β w)) :
    β (P.flow w t) = β w + t := (P.isForwardCurve_flow w).height_apply_eq_add P ht

theorem flow_mem_top (P : ProductFieldData n S₀ S₁ β Y) (w : W) : P.flow w (1 - β w) ∈ S₁ :=
  (P.height_eq_one_iff _).1 (by rw [P.height_flow w ⟨by linarith [P.height_le_one w], le_rfl⟩]; ring)

end ProductFieldData

namespace ProductFieldData

variable {S₀ S₁ : Set W} {β : W → ℝ} {Y : (x : W) → TangentSpace (𝓡∂ (n + 1)) x}

def flowMap (P : ProductFieldData n S₀ S₁ β Y) : W × ℝ → W := fun p => P.flow p.1 p.2

def flowDomain (_P : ProductFieldData n S₀ S₁ β Y) : Set (W × ℝ) := {p | 0 ≤ p.2 ∧ p.2 ≤ 1 - β p.1}

omit [T2Space W] [CompactSpace W] in
@[simp] lemma mem_flowDomain (P : ProductFieldData n S₀ S₁ β Y) {p : W × ℝ} :
    p ∈ P.flowDomain ↔ 0 ≤ p.2 ∧ p.2 ≤ 1 - β p.1 :=
  Iff.rfl

@[simp] lemma flowMap_apply (P : ProductFieldData n S₀ S₁ β Y) (w : W) (t : ℝ) :
    P.flowMap (w, t) = P.flow w t := rfl

end ProductFieldData

namespace ProductFieldData

variable {S₀ S₁ : Set W} {β : W → ℝ} {Y : (x : W) → TangentSpace (𝓡∂ (n + 1)) x}

def footPoint (P : ProductFieldData n S₀ S₁ β Y) (w : W) : W := P.swap_ends.flow w (β w)

theorem footPoint_mem (P : ProductFieldData n S₀ S₁ β Y) (w : W) : P.footPoint w ∈ S₀ := by
  have := P.swap_ends.flow_mem_top w
  simp only [sub_sub_cancel] at this
  exact this

@[simp] theorem height_footPoint (P : ProductFieldData n S₀ S₁ β Y) (w : W) : β (P.footPoint w) = 0 :=
  (P.bottom.height_eq_zero_iff _).2 (P.footPoint_mem w)

end ProductFieldData

end ClassicalDifferentialTopology.ClassicalTopology.ManifoldBoundaryCollar

namespace ClassicalDifferentialTopology.ClassicalTopology.ManifoldTriad

open ClassicalDifferentialTopology.ClassicalTopology.ManifoldBoundaryCollar

variable {n : ℕ} (C : ManifoldTriad n)

structure ProductStructure (f : C.total → ℝ) where
  flow : C.total × ℝ → C.total
  foot : C.total → C.total
  contMDiffOn_flow : ContMDiffOn ((𝓡∂ (n + 1)).prod 𝓘(ℝ, ℝ)) (𝓡∂ (n + 1)) ∞ flow (range C.incomingInclusion ×ˢ Icc 0 1)
  contMDiff_foot : ContMDiff (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) ∞ foot
  flow_zero : ∀ w ∈ range C.incomingInclusion, flow (w, 0) = w
  apply_flow_eq : ∀ w ∈ range C.incomingInclusion, ∀ t ∈ Icc (0 : ℝ) 1, f (flow (w, t)) = t
  foot_mem_range : ∀ w, foot w ∈ range C.incomingInclusion
  flow_foot : ∀ w, flow (foot w, f w) = w
  foot_flow : ∀ w ∈ range C.incomingInclusion, ∀ t ∈ Icc (0 : ℝ) 1, foot (flow (w, t)) = w
  injOn_flow : InjOn flow (range C.incomingInclusion ×ˢ Icc 0 1)
  image_flow_eq_univ : flow '' (range C.incomingInclusion ×ˢ Icc 0 1) = univ
  flow_mem_interior : ∀ w ∈ range C.incomingInclusion, ∀ t ∈ Ioo (0 : ℝ) 1, flow (w, t) ∈ (𝓡∂ (n + 1)).interior C.total
  flow_one_mem_range : ∀ w ∈ range C.incomingInclusion, flow (w, 1) ∈ range C.outgoingInclusion

end ClassicalDifferentialTopology.ClassicalTopology.ManifoldTriad

end
