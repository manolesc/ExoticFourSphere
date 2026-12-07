import MonopoleEquations.BubbleTreeModels.UnitaryMatrixSliceChart
open scoped ContDiff Topology RealInnerProductSpace
open Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace UnitaryMatrixSliceChart

variable {r : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (R : OrthogonalRep r E)

theorem dist_star_mul_one_eq_dist {γ : StandardInnerSpaceEnd r} (hγ : γ ∈ unitary (StandardInnerSpaceEnd r)) (g : StandardInnerSpaceEnd r) :
    dist (star γ * g) 1 = dist g γ := by
  rw [dist_eq_norm, dist_eq_norm, ← CStarRing.norm_mem_unitary_mul (g - γ) (Unitary.star_mem hγ),
    mul_sub, hγ.1]

theorem representation_star_apply_eq_of_apply_eq {γ : StandardInnerSpaceEnd r} (hγ : γ ∈ unitary (StandardInnerSpaceEnd r)) {e₀ : E} (h : R.toFun γ e₀ = e₀) :
    R.toFun (star γ) e₀ = e₀ := by
  conv_lhs => rw [← h]
  exact toFun_star_apply_toFun_apply R hγ e₀

theorem continuous_toFun_apply (e₀ : E) : Continuous fun g : StandardInnerSpaceEnd r => R.toFun g e₀ :=
  R.contDiff.continuous.clm_apply continuous_const

theorem stabilizer_finite_of_isolated (e₀ : E) {ε : ℝ} (hε : 0 < ε)
    (h : ∀ g ∈ unitary (StandardInnerSpaceEnd r), R.toFun g e₀ = e₀ → dist g 1 < ε → g = 1) :
    {g : StandardInnerSpaceEnd r | g ∈ unitary (StandardInnerSpaceEnd r) ∧ R.toFun g e₀ = e₀}.Finite := by
  have hc : IsCompact {g : StandardInnerSpaceEnd r | g ∈ unitary (StandardInnerSpaceEnd r) ∧ R.toFun g e₀ = e₀} :=
    (isCompact_unitary r).inter_right (isClosed_eq (continuous_toFun_apply R e₀) continuous_const)
  obtain ⟨t, ht, htf, hs⟩ := finite_cover_balls_of_compact hc hε
  refine htf.subset fun g hg => ?_
  obtain ⟨γ, hγ, hb⟩ := mem_iUnion₂.1 (hs hg)
  have hγ' := ht hγ
  have h1 := h (star γ * g) (mul_mem (Unitary.star_mem hγ'.1) hg.1)
    (by rw [toFun_mul_apply, hg.2, representation_star_apply_eq_of_apply_eq R hγ'.1 hγ'.2]) (by rw [dist_star_mul_one_eq_dist hγ'.1]; exact hb)
  have : g = γ := by
    calc g = γ * (star γ * g) := by rw [← mul_assoc, hγ'.1.2, one_mul]
      _ = γ := by rw [h1, mul_one]
  rwa [this]

theorem exists_mem_stabilizer_dist_lt (e₀ : E) {ε : ℝ} (hε : 0 < ε) : ∃ η > 0, ∀ g ∈ unitary (StandardInnerSpaceEnd r),
    ‖R.toFun g e₀ - e₀‖ < η → ∃ γ ∈ unitary (StandardInnerSpaceEnd r), R.toFun γ e₀ = e₀ ∧ dist g γ < ε := by
  let O : Set (StandardInnerSpaceEnd r) := ⋃ γ ∈ {g : StandardInnerSpaceEnd r | g ∈ unitary (StandardInnerSpaceEnd r) ∧ R.toFun g e₀ = e₀}, ball γ ε
  have hO : IsOpen O := isOpen_biUnion fun _ _ => isOpen_ball
  have hc : IsCompact ((unitary (StandardInnerSpaceEnd r) : Set (StandardInnerSpaceEnd r)) \ O) := (isCompact_unitary r).diff hO
  obtain ⟨η, hη, h⟩ := hc.exists_forall_le' (f := fun g => ‖R.toFun g e₀ - e₀‖) (a := 0)
    ((continuous_toFun_apply R e₀).sub continuous_const).norm.continuousOn (by
      intro g hg
      rw [norm_pos_iff, sub_ne_zero]
      intro he
      exact hg.2 (mem_iUnion₂.2 ⟨g, ⟨hg.1, he⟩, mem_ball_self hε⟩))
  refine ⟨η, hη, fun g hg hlt => ?_⟩
  by_contra hn
  refine absurd (h g ⟨hg, fun hm => hn ?_⟩) (not_le.2 hlt)
  obtain ⟨γ, hγ, hb⟩ := mem_iUnion₂.1 hm
  exact ⟨γ, hγ.1, hγ.2, hb⟩

theorem exists_smooth_local_branch {e₀ : E} (A : E →L[ℝ] StandardInnerSpaceEnd r) (h1 : ∀ v, star (A v) = -A v)
    (h : OpenPartialHomeomorph (StandardInnerSpaceEnd r × E) (StandardInnerSpaceEnd r × E)) (hh : ⇑h = sliceChartMap R A e₀)
    (hs : ContDiffOn ℝ ∞ h.symm h.target) {δ : ℝ} {g₁ : StandardInnerSpaceEnd r} (hg₁ : g₁ ∈ unitary (StandardInnerSpaceEnd r)) {x₁ : E}
    (hx : x₁ ∈ {x | A (x - e₀) = 0} ∩ ball e₀ δ) (hx' : (1, x₁) ∈ h.source) :
    ∃ (U : Set E) (k : E → StandardInnerSpaceEnd r), IsOpen U ∧ R.toFun g₁ x₁ ∈ U ∧
      ContDiffOn ℝ ∞ k U ∧ k (R.toFun g₁ x₁) = g₁ ∧
      ∀ e ∈ U, k e ∈ unitary (StandardInnerSpaceEnd r) ∧ R.toFun (star (k e)) e ∈ {x | A (x - e₀) = 0} ∩ ball e₀ δ := by
  let j : E → StandardInnerSpaceEnd r × E := fun e => (1, R.toFun (star g₁) e)
  have hj : ContDiff ℝ ∞ j := contDiff_const.prodMk (R.toFun (star g₁)).contDiff
  have hO : IsOpen (h.target ∩ h.symm ⁻¹' (Prod.snd ⁻¹' ball e₀ δ)) :=
    h.isOpen_inter_preimage_symm (isOpen_ball.preimage continuous_snd)
  have e1 : h (1, x₁) = (1, x₁) := by
    rw [hh]; exact (sliceChartMap_eq_one_iff R A h1 _ _ _).2 ⟨one_mem _, hx.1, toFun_one_apply R _⟩
  have e2 : j (R.toFun g₁ x₁) = (1, x₁) := by simp only [j, toFun_star_apply_toFun_apply R hg₁]
  have e3 : h.symm (1, x₁) = (1, x₁) := by
    conv_lhs => rw [← e1]
    exact h.left_inv hx'
  refine ⟨j ⁻¹' (h.target ∩ h.symm ⁻¹' (Prod.snd ⁻¹' ball e₀ δ)), fun e => g₁ * (h.symm (j e)).1,
    hO.preimage hj.continuous, ?_, ?_, ?_, ?_⟩
  · rw [mem_preimage, e2]
    refine ⟨e1 ▸ h.map_source hx', ?_⟩
    rw [mem_preimage, e3]
    exact hx.2
  · exact contDiffOn_const.mul (hs.comp hj.contDiffOn fun e he => he.1).fst
  · simp only [e2, e3, mul_one]
  · intro e he
    have e4 : h (h.symm (j e)) = j e := h.right_inv he.1
    rw [hh] at e4
    obtain ⟨a, b, c⟩ := (sliceChartMap_eq_one_iff R A h1 (h.symm (j e)).1 (h.symm (j e)).2 _).1 e4
    refine ⟨mul_mem hg₁ a, ?_⟩
    have e5 : R.toFun (star (g₁ * (h.symm (j e)).1)) e = (h.symm (j e)).2 := by
      rw [star_mul, toFun_mul_apply, ← c, toFun_star_apply_toFun_apply R a]
    rw [e5]
    exact ⟨b, he.2⟩

end UnitaryMatrixSliceChart
open UnitaryMatrixSliceChart

theorem exists_smooth_slice : ExistsSmoothSlice := by
  intro r E _ _ _ R e₀ hf
  obtain ⟨A, h1, h2⟩ := exists_skew_map_eq_zero_iff_isOrbitNormal R hf
  obtain ⟨h, hh, hs, hsm⟩ := exists_openPartialHomeomorph_of_injective_fderiv _ (contDiff_sliceChartMap R A e₀) _ (injective_fderiv_sliceChartMap R hf A h1 h2)
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 h.open_source _ hs
  have hsrc : ∀ (g : StandardInnerSpaceEnd r) (x : E), dist g 1 < ε → dist x e₀ < ε → (g, x) ∈ h.source := by
    intro g x a b
    apply hb
    rw [mem_ball, Prod.dist_eq]
    exact max_lt a b
  have hinj : ∀ g ∈ unitary (StandardInnerSpaceEnd r), dist g 1 < ε → ∀ x y, A (x - e₀) = 0 → A (y - e₀) = 0 →
      dist x e₀ < ε → dist y e₀ < ε → R.toFun g x = y → g = 1 := by
    intro g hg hg1 x y hx hy hx' hy' e
    have a : h (g, x) = (1, y) := by rw [hh]; exact (sliceChartMap_eq_one_iff R A h1 _ _ _).2 ⟨hg, hx, e⟩
    have b : h (1, y) = (1, y) := by
      rw [hh]; exact (sliceChartMap_eq_one_iff R A h1 _ _ _).2 ⟨one_mem _, hy, toFun_one_apply R _⟩
    exact congrArg Prod.fst
      (h.injOn (hsrc g x hg1 hx') (hsrc 1 y (by simpa using hε) hy') (a.trans b.symm))
  have hfin := stabilizer_finite_of_isolated R e₀ hε fun g hg he hd =>
    hinj g hg hd e₀ e₀ (by simp) (by simp) (by simpa using hε) (by simpa using hε) he
  obtain ⟨η, hη, hnear⟩ := exists_mem_stabilizer_dist_lt R e₀ hε
  set δ := min ε (η / 2) with hδ
  have hδ0 : 0 < δ := lt_min hε (half_pos hη)
  have hδ1 : δ ≤ ε := min_le_left _ _
  have hδ2 : δ ≤ η / 2 := min_le_right _ _
  have hpres : ∀ γ ∈ unitary (StandardInnerSpaceEnd r), R.toFun γ e₀ = e₀ → ∀ x ∈ {x | A (x - e₀) = 0} ∩ ball e₀ δ,
      R.toFun γ x ∈ {x | A (x - e₀) = 0} ∩ ball e₀ δ := by
    intro γ hγ he x hx
    have e : R.toFun γ x - e₀ = R.toFun γ (x - e₀) := by rw [map_sub, he]
    constructor
    · show A (R.toFun γ x - e₀) = 0
      rw [e]
      exact (h2 _).2 (isOrbitNormal_toFun_apply R hγ he ((h2 _).1 hx.1))
    · rw [mem_ball, dist_eq_norm, e, R.norm_map_of_mem_unitary γ hγ, ← dist_eq_norm]
      exact hx.2
  have hbr := fun g₁ (hg₁ : g₁ ∈ unitary (StandardInnerSpaceEnd r)) x₁ (hx : x₁ ∈ {x | A (x - e₀) = 0} ∩ ball e₀ δ) =>
    exists_smooth_local_branch R A h1 h hh hsm hg₁ hx (hsrc 1 x₁ (by simpa using hε) (lt_of_lt_of_le hx.2 hδ1))
  refine ⟨δ, hfin.toFinset, {x | A (x - e₀) = 0} ∩ ball e₀ δ, hδ0, ⟨by simp, mem_ball_self hδ0⟩,
    inter_subset_right, fun g => hfin.mem_toFinset, ?_, ?_, ?_, hbr⟩
  · intro g hg x hx
    rw [hfin.mem_toFinset]
    refine ⟨fun hgx => ?_, fun hγ => hpres g hg hγ.2 x hx⟩
    have hlt : ‖R.toFun g e₀ - e₀‖ < η := by
      have a : dist (R.toFun g e₀) (R.toFun g x) = dist x e₀ := by
        rw [dist_eq_norm, ← map_sub, R.norm_map_of_mem_unitary g hg, ← dist_eq_norm, dist_comm]
      have b := dist_triangle (R.toFun g e₀) (R.toFun g x) e₀
      have c : dist x e₀ < δ := hx.2
      have d : dist (R.toFun g x) e₀ < δ := hgx.2
      rw [← dist_eq_norm]
      linarith
    obtain ⟨γ, hγ, he, hd⟩ := hnear g hg hlt
    have hy := hpres _ (Unitary.star_mem hγ) (representation_star_apply_eq_of_apply_eq R hγ he) _ hgx
    have e1 := hinj (star γ * g) (mul_mem (Unitary.star_mem hγ) hg)
      (by rw [dist_star_mul_one_eq_dist hγ]; exact hd) x _ hx.1 hy.1 (lt_of_lt_of_le hx.2 hδ1)
      (lt_of_lt_of_le hy.2 hδ1) (toFun_mul_apply R _ _ _)
    have : g = γ := by
      calc g = γ * (star γ * g) := by rw [← mul_assoc, hγ.2, one_mul]
        _ = γ := by rw [e1, mul_one]
    rw [this]
    exact ⟨hγ, he⟩
  · rw [isOpen_iff_forall_mem_open]
    rintro _ ⟨g, hg, x, hx, rfl⟩
    obtain ⟨U, k, hU, hm, -, -, hk⟩ := hbr g hg x hx
    exact ⟨U, fun e he => ⟨k e, (hk e he).1, _, (hk e he).2, (toFun_apply_toFun_star_apply R (hk e he).1 e).symm⟩,
      hU, hm⟩
  · intro c _ hc
    have : {x | A (x - e₀) = 0} ∩ ball e₀ δ ∩ closedBall e₀ c =
        {x | A (x - e₀) = 0} ∩ closedBall e₀ c := by
      rw [inter_assoc, inter_eq_right.2 (closedBall_subset_ball hc)]
    rw [this]
    have : ProperSpace E := FiniteDimensional.proper ℝ E
    exact (isCompact_closedBall e₀ c).inter_left
      (isClosed_eq (A.continuous.comp (continuous_id.sub continuous_const)) continuous_const)

instance instFactExistsSmoothSlice : Fact ExistsSmoothSlice := ⟨exists_smooth_slice⟩

end MonopoleEquations
