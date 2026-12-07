import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Geometry.Manifold.Instances.Real

open scoped Topology NNReal Manifold
open Set Filter Metric Function

noncomputable section

namespace IsPicardLindelof

open ODE

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {f : ℝ → E → E} {tmin tmax : ℝ} {t₀ : Icc tmin tmax} {x₀ : E} {a r L K : ℝ≥0}

open Classical in
theorem exists_forall_mem_closedBall_eq_hasDerivWithinAt_mem_closedBall
    (hf : IsPicardLindelof f t₀ x₀ a r L K) :
    ∃ α : E × ℝ → E, (∀ x ∈ closedBall x₀ r, α ⟨x, t₀⟩ = x ∧
      (∀ t ∈ Icc tmin tmax, HasDerivWithinAt (α ⟨x, ·⟩) (f t (α ⟨x, t⟩)) (Icc tmin tmax) t) ∧
      ∀ t ∈ Icc tmin tmax, α ⟨x, t⟩ ∈ closedBall x₀ a) ∧
      ContinuousOn α (closedBall x₀ r ×ˢ Icc tmin tmax) := by
  have hfix : ∀ x (hx : x ∈ closedBall x₀ (r : ℝ)),
      IsFixedPt (FunSpace.next hf hx) (FunSpace.exists_isFixedPt_next hf hx).choose :=
    fun x hx => (FunSpace.exists_isFixedPt_next hf hx).choose_spec
  set β : E → ℝ → E := fun x t =>
    if hx : x ∈ closedBall x₀ (r : ℝ) then (FunSpace.exists_isFixedPt_next hf hx).choose.compProj t
    else 0 with hβ
  have hβx : ∀ x (hx : x ∈ closedBall x₀ (r : ℝ)),
      β x = (FunSpace.exists_isFixedPt_next hf hx).choose.compProj := fun x hx => by
    funext t
    simp only [hβ, dif_pos hx]
  have hmem : ∀ x ∈ closedBall x₀ (r : ℝ), ∀ t, β x t ∈ closedBall x₀ (a : ℝ) := fun x hx t => by
    rw [hβx x hx]
    exact FunSpace.compProj_mem_closedBall _ hf.mul_max_le
  have hval : ∀ x (hx : x ∈ closedBall x₀ (r : ℝ)) (t : Icc tmin tmax),
      β x t = FunSpace.toContinuousMap (FunSpace.exists_isFixedPt_next hf hx).choose t := by
    intro x hx t
    rw [hβx x hx, FunSpace.compProj_val, FunSpace.toContinuousMap_apply_eq_apply]
  have hderiv : ∀ x ∈ closedBall x₀ (r : ℝ), ∀ t ∈ Icc tmin tmax,
      HasDerivWithinAt (β x) (f t (β x t)) (Icc tmin tmax) t := by
    intro x hx t ht
    rw [hβx x hx]
    set γ := (FunSpace.exists_isFixedPt_next hf hx).choose
    have hp : HasDerivWithinAt (picard f t₀ x γ.compProj) (f t (γ.compProj t)) (Icc tmin tmax) t :=
      hasDerivWithinAt_picard_Icc t₀.2 hf.continuousOn_uncurry γ.continuous_compProj.continuousOn
        (fun s _ => γ.compProj_mem_closedBall hf.mul_max_le) x ht
    refine hp.congr_of_mem (fun s hs => ?_) ht
    rw [FunSpace.compProj_of_mem hs]
    exact (FunSpace.isFixedPt_next_iff hf hx).1 (hfix x hx) ⟨s, hs⟩
  obtain ⟨L', hL'⟩ := FunSpace.exists_forall_closedBall_funSpace_dist_le_mul hf
  have hlip : ∀ t ∈ Icc tmin tmax, LipschitzOnWith L' (fun x => β x t) (closedBall x₀ (r : ℝ)) := by
    intro t ht
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    have h1 := hval x hx ⟨t, ht⟩
    have h2 := hval y hy ⟨t, ht⟩
    simp only at h1 h2
    rw [h1, h2]
    refine (ContinuousMap.dist_apply_le_dist _).trans ?_
    exact hL' x y hx hy _ _ (hfix x hx) (hfix y hy)
  refine ⟨fun p => β p.1 p.2, fun x hx => ⟨?_, fun t ht => hderiv x hx t ht, fun t _ => hmem x hx t⟩, ?_⟩
  · have h0 := FunSpace.next_apply₀ hf hx (FunSpace.exists_isFixedPt_next hf hx).choose
    rw [(hfix x hx).eq] at h0
    show β x t₀ = x
    rw [hβx x hx, FunSpace.compProj_val]
    exact h0
  · exact continuousOn_prod_of_continuousOn_lipschitzOnWith (fun p => β p.1 p.2) L'
      (fun x hx => HasDerivWithinAt.continuousOn (hderiv x hx)) hlip

end IsPicardLindelof

namespace ClassicalDifferentialTopology.ClassicalTopology.ManifoldTriad

theorem nonneg_of_deriv_nonneg_of_neg {u u' : ℝ → ℝ} {T : ℝ} (hu : ContinuousOn u (Icc 0 T))
    (hd : ∀ t ∈ Icc 0 T, HasDerivWithinAt u (u' t) (Icc 0 T) t) (h0 : 0 ≤ u 0)
    (hin : ∀ t ∈ Icc 0 T, u t < 0 → 0 ≤ u' t) : ∀ t ∈ Icc 0 T, 0 ≤ u t := by
  intro t₁ ht₁
  by_contra hneg
  push Not at hneg
  set S : Set ℝ := Icc 0 t₁ ∩ u ⁻¹' Ici 0 with hS
  have hSc : IsClosed S :=
    (hu.mono (Icc_subset_Icc_right ht₁.2)).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hSne : S.Nonempty := ⟨0, ⟨left_mem_Icc.2 ht₁.1, h0⟩⟩
  have hSb : BddAbove S := ⟨t₁, fun s hs => hs.1.2⟩
  set τ := sSup S with hτ
  have hτS : τ ∈ S := hSc.csSup_mem hSne hSb
  have hτt₁ : τ < t₁ := lt_of_le_of_ne hτS.1.2 fun h => by
    have := hτS.2; rw [mem_preimage, h] at this; exact absurd this (not_le.2 hneg)
  have hneg' : ∀ t ∈ Ioc τ t₁, u t < 0 := by
    intro t ht
    by_contra h
    push Not at h
    have : t ≤ τ := le_csSup hSb ⟨⟨hτS.1.1.trans ht.1.le, ht.2⟩, h⟩
    linarith [ht.1]
  have hsub : Icc τ t₁ ⊆ Icc 0 T := Icc_subset_Icc hτS.1.1 ht₁.2
  have hmono : MonotoneOn u (Icc τ t₁) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := u') (convex_Icc τ t₁) (hu.mono hsub)
      (fun t ht => ?_) fun t ht => ?_
    · rw [interior_Icc] at ht ⊢
      exact (hd t (hsub (Ioo_subset_Icc_self ht))).mono (Ioo_subset_Icc_self.trans hsub)
    · rw [interior_Icc] at ht
      exact hin t (hsub (Ioo_subset_Icc_self ht)) (hneg' t ⟨ht.1, ht.2.le⟩)
  have := hmono (left_mem_Icc.2 hτt₁.le) (right_mem_Icc.2 hτt₁.le) hτt₁.le
  have hτ0 : 0 ≤ u τ := hτS.2
  linarith

theorem add_mul_le_of_le_deriv {u u' : ℝ → ℝ} {T c : ℝ} (hu : ContinuousOn u (Icc 0 T))
    (hd : ∀ t ∈ Icc 0 T, HasDerivWithinAt u (u' t) (Icc 0 T) t) (hc : ∀ t ∈ Icc 0 T, c ≤ u' t) :
    ∀ t ∈ Icc 0 T, u 0 + c * t ≤ u t := by
  intro t ht
  have hmono : MonotoneOn (fun s => u s - c * s) (Icc 0 T) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun s => u' s - c * 1) (convex_Icc 0 T)
      (hu.sub (continuousOn_const.mul continuousOn_id)) (fun s hs => ?_) fun s hs => ?_
    · rw [interior_Icc] at hs ⊢
      exact ((hd s (Ioo_subset_Icc_self hs)).mono Ioo_subset_Icc_self).sub
        ((hasDerivWithinAt_id s _).const_mul c)
    · rw [interior_Icc] at hs
      have := hc s (Ioo_subset_Icc_self hs)
      simp only [mul_one, sub_nonneg, this]
  have := hmono (left_mem_Icc.2 (ht.1.trans ht.2)) ht ht.1
  simp only [mul_zero, sub_zero] at this
  linarith

theorem eq_add_sub_of_hasDerivAt_one {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hg : ContinuousOn g (Icc a b))
    (hd : ∀ t ∈ Ioo a b, HasDerivAt g 1 t) : g b = g a + (b - a) := by
  rcases hab.eq_or_lt with rfl | hab
  · simp
  · obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope g (fun _ => (1 : ℝ)) hab hg hd
    have hba : 0 < b - a := sub_pos.2 hab
    field_simp at hc
    linarith

theorem exists_last_zero {u : ℝ → ℝ} {a b : ℝ} (hu : ContinuousOn u (Icc a b)) (hb : 0 < u b)
    (h : ∃ t ∈ Icc a b, u t ≤ 0) : ∃ τ ∈ Ico a b, u τ = 0 ∧ ∀ t ∈ Ioc τ b, 0 < u t := by
  obtain ⟨t₁, ht₁, hut₁⟩ := h
  set S : Set ℝ := Icc a b ∩ u ⁻¹' Iic 0 with hS
  have hSc : IsClosed S := hu.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hSne : S.Nonempty := ⟨t₁, ht₁, hut₁⟩
  have hSb : BddAbove S := ⟨b, fun s hs => hs.1.2⟩
  set τ := sSup S with hτ
  have hτS : τ ∈ S := hSc.csSup_mem hSne hSb
  have hτb : τ < b := lt_of_le_of_ne hτS.1.2 fun h => by
    have := hτS.2; rw [mem_preimage, h] at this; exact absurd this (not_le.2 hb)
  have hpos : ∀ t ∈ Ioc τ b, 0 < u t := by
    intro t ht
    by_contra h
    push Not at h
    have : t ≤ τ := le_csSup hSb ⟨⟨hτS.1.1.trans ht.1.le, ht.2⟩, h⟩
    linarith [ht.1]
  refine ⟨τ, ⟨hτS.1.1, hτb⟩, le_antisymm hτS.2 ?_, hpos⟩
  haveI := left_nhdsWithin_Ioc_neBot hτb
  have ht : Tendsto u (𝓝[Ioc τ b] τ) (𝓝 (u τ)) :=
    (hu τ hτS.1).mono_left (nhdsWithin_mono τ fun t ht => ⟨hτS.1.1.trans ht.1.le, ht.2⟩)
  exact ge_of_tendsto ht (eventually_mem_nhdsWithin.mono fun t ht => (hpos t ht).le)

section

variable {d : ℕ} [NeZero d]

def halfSpace (d : ℕ) [NeZero d] : Set (EuclideanSpace ℝ (Fin d)) := {y | 0 ≤ y 0}

@[simp] lemma mem_halfSpace {y : EuclideanSpace ℝ (Fin d)} : y ∈ halfSpace d ↔ 0 ≤ y 0 := Iff.rfl

lemma halfSpace_eq_range : halfSpace d = range (𝓡∂ d) :=
  (range_modelWithCornersEuclideanHalfSpace d).symm

lemma convex_halfSpace : Convex ℝ (halfSpace d) := EuclideanHalfSpace.convex

def halfSpaceRetraction (y : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (update (WithLp.ofLp y) 0 (max (y 0) 0))

lemma halfSpaceRetraction_eq_modelWithCorners (y : EuclideanSpace ℝ (Fin d)) :
    halfSpaceRetraction y = (𝓡∂ d) ((𝓡∂ d).symm y) := rfl

@[simp] lemma halfSpaceRetraction_apply_zero (y : EuclideanSpace ℝ (Fin d)) :
    halfSpaceRetraction y 0 = max (y 0) 0 := by
  simp [halfSpaceRetraction]

lemma halfSpaceRetraction_apply_of_ne_zero (y : EuclideanSpace ℝ (Fin d)) {i : Fin d} (hi : i ≠ 0) :
    halfSpaceRetraction y i = y i := by
  simp [halfSpaceRetraction, hi]

lemma halfSpaceRetraction_mem (y : EuclideanSpace ℝ (Fin d)) : halfSpaceRetraction y ∈ halfSpace d := by
  simp

lemma halfSpaceRetraction_of_mem {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ halfSpace d) :
    halfSpaceRetraction y = y := by
  ext i
  by_cases hi : i = 0
  · subst hi; rw [halfSpaceRetraction_apply_zero, max_eq_left (mem_halfSpace.1 hy)]
  · exact halfSpaceRetraction_apply_of_ne_zero y hi

lemma halfSpaceRetraction_apply_zero_of_nonpos {y : EuclideanSpace ℝ (Fin d)} (hy : y 0 ≤ 0) :
    halfSpaceRetraction y 0 = 0 := by
  rw [halfSpaceRetraction_apply_zero, max_eq_right hy]

lemma dist_halfSpaceRetraction_halfSpaceRetraction_le : LipschitzWith 1 (halfSpaceRetraction (d := d)) := by
  refine LipschitzWith.of_dist_le_mul fun y y' => ?_
  rw [NNReal.coe_one, one_mul, EuclideanSpace.dist_eq, EuclideanSpace.dist_eq]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => ?_)
  refine pow_le_pow_left₀ dist_nonneg ?_ 2
  by_cases hi : i = 0
  · subst hi
    rw [halfSpaceRetraction_apply_zero, halfSpaceRetraction_apply_zero, Real.dist_eq, Real.dist_eq]
    exact abs_max_sub_max_le_abs _ _ _
  · rw [halfSpaceRetraction_apply_of_ne_zero y hi, halfSpaceRetraction_apply_of_ne_zero y' hi]

lemma dist_halfSpaceRetraction_le {y x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ halfSpace d) :
    dist (halfSpaceRetraction y) x₀ ≤ dist y x₀ := by
  conv_lhs => rw [← halfSpaceRetraction_of_mem hx₀]
  simpa using dist_halfSpaceRetraction_halfSpaceRetraction_le.dist_le_mul y x₀

lemma halfSpaceRetraction_mem_closedBall_inter {y x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ halfSpace d)
    {a : ℝ} (hy : y ∈ closedBall x₀ a) : halfSpaceRetraction y ∈ closedBall x₀ a ∩ halfSpace d :=
  ⟨mem_closedBall.2 ((dist_halfSpaceRetraction_le hx₀).trans (mem_closedBall.1 hy)), halfSpaceRetraction_mem y⟩

end

section

variable {d : ℕ} [NeZero d] {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {x₀ : EuclideanSpace ℝ (Fin d)} {a K : ℝ≥0}

lemma dist_comp_halfSpaceRetraction_le_mul_on_closedBall (hx₀ : x₀ ∈ halfSpace d)
    (hF : LipschitzOnWith K F (closedBall x₀ a ∩ halfSpace d)) :
    LipschitzOnWith K (F ∘ halfSpaceRetraction) (closedBall x₀ a) := by
  refine LipschitzOnWith.of_dist_le_mul fun y hy y' hy' => ?_
  calc dist (F (halfSpaceRetraction y)) (F (halfSpaceRetraction y'))
      ≤ K * dist (halfSpaceRetraction y) (halfSpaceRetraction y') :=
        hF.dist_le_mul _ (halfSpaceRetraction_mem_closedBall_inter hx₀ hy) _
          (halfSpaceRetraction_mem_closedBall_inter hx₀ hy')
    _ ≤ K * dist y y' := by
        gcongr
        simpa using dist_halfSpaceRetraction_halfSpaceRetraction_le.dist_le_mul y y'

lemma norm_comp_halfSpaceRetraction_le (hx₀ : x₀ ∈ halfSpace d)
    (hF : LipschitzOnWith K F (closedBall x₀ a ∩ halfSpace d)) {y : EuclideanSpace ℝ (Fin d)}
    (hy : y ∈ closedBall x₀ a) : ‖(F ∘ halfSpaceRetraction) y‖ ≤ (‖F x₀‖₊ + K * a : ℝ≥0) := by
  have hx₀' : x₀ ∈ closedBall x₀ a ∩ halfSpace d := ⟨mem_closedBall_self a.2, hx₀⟩
  have h1 := hF.dist_le_mul _ (halfSpaceRetraction_mem_closedBall_inter hx₀ hy) _ hx₀'
  have h2 : dist (halfSpaceRetraction y) x₀ ≤ a :=
    (dist_halfSpaceRetraction_le hx₀).trans (mem_closedBall.1 hy)
  rw [dist_eq_norm] at h1
  push_cast
  calc ‖F (halfSpaceRetraction y)‖ ≤ ‖F (halfSpaceRetraction y) - F x₀‖ + ‖F x₀‖ := norm_le_norm_sub_add _ _
    _ ≤ K * dist (halfSpaceRetraction y) x₀ + ‖F x₀‖ := by gcongr
    _ ≤ K * a + ‖F x₀‖ := by gcongr
    _ = ‖F x₀‖ + K * a := by rw [add_comm]

theorem exists_oneSidedLocalFlow (hx₀ : x₀ ∈ halfSpace d) (ha : 0 < a)
    (hF : LipschitzOnWith K F (closedBall x₀ a ∩ halfSpace d))
    (hin : ∀ y ∈ closedBall x₀ (a : ℝ), y 0 = 0 → 0 ≤ F y 0) :
    ∃ ε > (0 : ℝ), ∃ Φ : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin d),
      ContinuousOn Φ ((closedBall x₀ (a / 2) ∩ halfSpace d) ×ˢ Icc 0 ε) ∧
      ∀ x ∈ closedBall x₀ (a / 2 : ℝ) ∩ halfSpace d,
        Φ (x, 0) = x ∧
        (∀ t ∈ Icc 0 ε, Φ (x, t) ∈ closedBall x₀ (a : ℝ) ∩ halfSpace d) ∧
        (∀ t ∈ Icc 0 ε, HasDerivWithinAt (fun s => Φ (x, s)) (F (Φ (x, t))) (Icc 0 ε) t) ∧
        ∀ c : ℝ, (∀ y ∈ closedBall x₀ (a : ℝ) ∩ halfSpace d, c ≤ F y 0) →
          ∀ t ∈ Icc 0 ε, x 0 + c * t ≤ Φ (x, t) 0 := by
  set G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := F ∘ halfSpaceRetraction with hG
  set L : ℝ≥0 := ‖F x₀‖₊ + K * a with hL
  set ε : ℝ := (a / 2 : ℝ) / (L + 1) with hε
  have hεpos : 0 < ε := by positivity
  have ht₀ : (0 : ℝ) ∈ Icc 0 ε := ⟨le_rfl, hεpos.le⟩
  have hpl : IsPicardLindelof (fun _ : ℝ => G) (tmin := 0) (tmax := ε) ⟨0, ht₀⟩ x₀ a (a / 2) L K := by
    refine IsPicardLindelof.of_time_independent
      (fun y hy => norm_comp_halfSpaceRetraction_le hx₀ hF hy) (dist_comp_halfSpaceRetraction_le_mul_on_closedBall hx₀ hF) ?_
    have h1 : max (ε - (0 : ℝ)) ((0 : ℝ) - 0) = ε := by
      rw [sub_zero, sub_self, max_eq_left hεpos.le]
    rw [h1, hε, NNReal.coe_div, NNReal.coe_two]
    calc (L : ℝ) * ((a : ℝ) / 2 / (L + 1)) = (L / (L + 1)) * ((a : ℝ) / 2) := by ring
      _ ≤ 1 * ((a : ℝ) / 2) := by
          gcongr
          rw [div_le_one (by positivity)]
          linarith
      _ = (a : ℝ) - (a : ℝ) / 2 := by ring
  obtain ⟨α, hα, hcont⟩ := hpl.exists_forall_mem_closedBall_eq_hasDerivWithinAt_mem_closedBall
  have hr : ((a / 2 : ℝ≥0) : ℝ) = (a : ℝ) / 2 := by rw [NNReal.coe_div, NNReal.coe_two]
  rw [hr] at hα hcont
  refine ⟨ε, hεpos, α, hcont.mono (prod_mono inter_subset_left Subset.rfl), fun x hx => ?_⟩
  obtain ⟨hα0, hαd, hαm⟩ := hα x hx.1
  have hu : ContinuousOn (fun s => α (x, s) 0) (Icc 0 ε) :=
    (PiLp.continuous_apply 2 _ 0).comp_continuousOn
      (hcont.comp (continuousOn_const.prodMk continuousOn_id) fun s hs => ⟨hx.1, hs⟩)
  have hud : ∀ t ∈ Icc 0 ε,
      HasDerivWithinAt (fun s => α (x, s) 0) (G (α (x, t)) 0) (Icc 0 ε) t := fun t ht => by
    have := (EuclideanSpace.proj (0 : Fin d) : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).hasFDerivAt
      |>.comp_hasDerivWithinAt t (hαd t ht)
    simpa [Function.comp_def] using this
  have hH : ∀ t ∈ Icc 0 ε, α (x, t) ∈ halfSpace d := by
    have h := nonneg_of_deriv_nonneg_of_neg hu hud (by rw [hα0]; exact hx.2) fun t ht hneg => by
      have hb : halfSpaceRetraction (α (x, t)) 0 = 0 := halfSpaceRetraction_apply_zero_of_nonpos hneg.le
      exact hin _ (halfSpaceRetraction_mem_closedBall_inter hx₀ (hαm t ht)).1 hb
    exact fun t ht => mem_halfSpace.2 (h t ht)
  have hGF : ∀ t ∈ Icc 0 ε, G (α (x, t)) = F (α (x, t)) := fun t ht => by
    simp only [hG, comp_apply, halfSpaceRetraction_of_mem (hH t ht)]
  refine ⟨hα0, fun t ht => ⟨hαm t ht, hH t ht⟩, fun t ht => (hGF t ht) ▸ hαd t ht, fun c hc => ?_⟩
  have := add_mul_le_of_le_deriv hu hud fun t ht => by
    rw [hGF t ht]; exact hc _ ⟨hαm t ht, hH t ht⟩
  rw [hα0] at this
  exact this

theorem eqOn_of_forall_hasDerivWithinAt_Ici (hF : LipschitzOnWith K F (closedBall x₀ a ∩ halfSpace d)) {T : ℝ}
    {γ₁ γ₂ : ℝ → EuclideanSpace ℝ (Fin d)} (h₁ : ContinuousOn γ₁ (Icc 0 T))
    (h₁' : ∀ t ∈ Ico 0 T, HasDerivWithinAt γ₁ (F (γ₁ t)) (Ici t) t)
    (h₁m : ∀ t ∈ Ico 0 T, γ₁ t ∈ closedBall x₀ (a : ℝ) ∩ halfSpace d)
    (h₂ : ContinuousOn γ₂ (Icc 0 T)) (h₂' : ∀ t ∈ Ico 0 T, HasDerivWithinAt γ₂ (F (γ₂ t)) (Ici t) t)
    (h₂m : ∀ t ∈ Ico 0 T, γ₂ t ∈ closedBall x₀ (a : ℝ) ∩ halfSpace d) (h0 : γ₁ 0 = γ₂ 0) :
    EqOn γ₁ γ₂ (Icc 0 T) :=
  ODE_solution_unique_of_mem_Icc_right (v := fun _ => F) (s := fun _ => closedBall x₀ a ∩ halfSpace d)
    (fun _ _ => hF) h₁ h₁' h₁m h₂ h₂' h₂m h0

omit [NeZero d] in
lemma hasDerivWithinAt_Ici_of_Icc {γ : ℝ → EuclideanSpace ℝ (Fin d)}
    {v : EuclideanSpace ℝ (Fin d)} {ε t : ℝ}
    (h : HasDerivWithinAt γ v (Icc 0 ε) t) (ht : t ∈ Ico 0 ε) : HasDerivWithinAt γ v (Ici t) t :=
  h.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ⟨ht.1, ht.2⟩)

theorem exists_dist_le_mul_dist_of_contDiffOn {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U)
    (hx₀U : x₀ ∈ U) (hx₀ : x₀ ∈ halfSpace d) (hF : ContDiffOn ℝ 1 F (U ∩ halfSpace d)) :
    ∃ a : ℝ≥0, 0 < a ∧ closedBall x₀ (a : ℝ) ⊆ U ∧
      ∃ K : ℝ≥0, LipschitzOnWith K F (closedBall x₀ a ∩ halfSpace d) := by
  obtain ⟨ρ, hρ, hρU⟩ := Metric.isOpen_iff.1 hU x₀ hx₀U
  have hs : Convex ℝ (closedBall x₀ (ρ / 2) ∩ halfSpace d) :=
    (convex_closedBall x₀ (ρ / 2)).inter convex_halfSpace
  have hsub : closedBall x₀ (ρ / 2) ∩ halfSpace d ⊆ U ∩ halfSpace d :=
    inter_subset_inter_left _ ((closedBall_subset_ball (by linarith)).trans hρU)
  have hcd : ContDiffWithinAt ℝ 1 F (closedBall x₀ (ρ / 2) ∩ halfSpace d) x₀ :=
    (hF x₀ ⟨hx₀U, hx₀⟩).mono hsub
  obtain ⟨K, t, ht, hK⟩ := hcd.exists_lipschitzOnWith hs
  obtain ⟨δ, hδ, hδt⟩ := Metric.mem_nhdsWithin_iff.1 ht
  set a : ℝ := min (δ / 2) (ρ / 2) with ha
  have hapos : 0 < a := lt_min (by linarith) (by linarith)
  refine ⟨⟨a, hapos.le⟩, hapos, ?_, K, hK.mono fun y hy => hδt ⟨?_, ?_⟩⟩
  · exact (closedBall_subset_ball (show a < ρ from (min_le_right _ _).trans_lt (by linarith))).trans
      hρU
  · exact mem_ball.2 ((mem_closedBall.1 hy.1).trans_lt ((min_le_left _ _).trans_lt (by linarith)))
  · exact ⟨mem_closedBall.2 ((mem_closedBall.1 hy.1).trans (min_le_right _ _)), hy.2⟩

theorem exists_oneSidedLocalFlow_of_contDiffOn {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U)
    (hx₀U : x₀ ∈ U) (hx₀ : x₀ ∈ halfSpace d) (hF : ContDiffOn ℝ 1 F (U ∩ halfSpace d))
    (hin : ∀ y ∈ U, y 0 = 0 → 0 ≤ F y 0) :
    ∃ a : ℝ≥0, 0 < a ∧ closedBall x₀ (a : ℝ) ⊆ U ∧
      (∃ K : ℝ≥0, LipschitzOnWith K F (closedBall x₀ a ∩ halfSpace d)) ∧
      ∃ ε > (0 : ℝ), ∃ Φ : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin d),
        ContinuousOn Φ ((closedBall x₀ (a / 2) ∩ halfSpace d) ×ˢ Icc 0 ε) ∧
        ∀ x ∈ closedBall x₀ (a / 2 : ℝ) ∩ halfSpace d,
          Φ (x, 0) = x ∧
          (∀ t ∈ Icc 0 ε, Φ (x, t) ∈ closedBall x₀ (a : ℝ) ∩ halfSpace d) ∧
          (∀ t ∈ Icc 0 ε, HasDerivWithinAt (fun s => Φ (x, s)) (F (Φ (x, t))) (Icc 0 ε) t) ∧
          ∀ c : ℝ, (∀ y ∈ closedBall x₀ (a : ℝ) ∩ halfSpace d, c ≤ F y 0) →
            ∀ t ∈ Icc 0 ε, x 0 + c * t ≤ Φ (x, t) 0 := by
  obtain ⟨a, ha, haU, K, hK⟩ := exists_dist_le_mul_dist_of_contDiffOn hU hx₀U hx₀ hF
  exact ⟨a, ha, haU, ⟨K, hK⟩,
    exists_oneSidedLocalFlow hx₀ ha hK fun y hy h0 => hin y (haU hy) h0⟩

theorem eqOn_of_forall_Ioo_hasDerivAt (hF : LipschitzOnWith K F (closedBall x₀ a ∩ halfSpace d))
    {δ : ℝ} {g₁ g₂ : ℝ → EuclideanSpace ℝ (Fin d)} (h₁ : ContinuousOn g₁ (Icc 0 δ))
    (h₂ : ContinuousOn g₂ (Icc 0 δ)) (h0 : g₁ 0 = g₂ 0)
    (h₁' : ∀ t ∈ Ioo 0 δ, HasDerivAt g₁ (F (g₁ t)) t) (h₂' : ∀ t ∈ Ioo 0 δ, HasDerivAt g₂ (F (g₂ t)) t)
    (h₁m : ∀ t ∈ Ioo 0 δ, g₁ t ∈ closedBall x₀ (a : ℝ) ∩ halfSpace d)
    (h₂m : ∀ t ∈ Ioo 0 δ, g₂ t ∈ closedBall x₀ (a : ℝ) ∩ halfSpace d) : EqOn g₁ g₂ (Icc 0 δ) := by
  intro t ht
  rcases ht.1.eq_or_lt with rfl | ht0
  · exact h0
  have hgr : ∀ s ∈ Ioo 0 t, dist (g₁ t) (g₂ t) ≤ dist (g₁ s) (g₂ s) * Real.exp (K * (t - s)) := by
    intro s hs
    have hsub : Icc s t ⊆ Icc 0 δ := Icc_subset_Icc hs.1.le ht.2
    have hsub' : Ico s t ⊆ Ioo 0 δ := fun r hr => ⟨hs.1.trans_le hr.1, hr.2.trans_le ht.2⟩
    exact dist_le_of_trajectories_ODE_of_mem (v := fun _ => F)
      (s := fun _ => closedBall x₀ a ∩ halfSpace d) (fun _ _ => hF) (h₁.mono hsub)
      (fun r hr => (h₁' r (hsub' hr)).hasDerivWithinAt) (fun r hr => h₁m r (hsub' hr)) (h₂.mono hsub)
      (fun r hr => (h₂' r (hsub' hr)).hasDerivWithinAt) (fun r hr => h₂m r (hsub' hr)) le_rfl t
      (right_mem_Icc.2 hs.2.le)
  haveI : (𝓝[Ioo 0 t] (0 : ℝ)).NeBot := left_nhdsWithin_Ioo_neBot ht0
  have hlim : Tendsto (fun s => dist (g₁ s) (g₂ s) * Real.exp (K * (t - s))) (𝓝[Ioo 0 t] 0)
      (𝓝 (dist (g₁ 0) (g₂ 0) * Real.exp (K * (t - 0)))) := by
    have hI : Ioo 0 t ⊆ Icc 0 δ := fun r hr => ⟨hr.1.le, hr.2.le.trans ht.2⟩
    have hc₁ : Tendsto g₁ (𝓝[Ioo 0 t] 0) (𝓝 (g₁ 0)) :=
      (h₁ 0 ⟨le_rfl, ht.1.trans ht.2⟩).mono_left (nhdsWithin_mono 0 hI)
    have hc₂ : Tendsto g₂ (𝓝[Ioo 0 t] 0) (𝓝 (g₂ 0)) :=
      (h₂ 0 ⟨le_rfl, ht.1.trans ht.2⟩).mono_left (nhdsWithin_mono 0 hI)
    refine (hc₁.dist hc₂).mul ?_
    exact ((Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id)))
      |>.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
  rw [h0, dist_self, zero_mul] at hlim
  exact dist_le_zero.1 (ge_of_tendsto hlim (eventually_mem_nhdsWithin.mono hgr))

theorem exists_twoSidedLocalFlow_comp_halfSpaceRetraction (hx₀ : x₀ ∈ halfSpace d) (ha : 0 < a)
    (hF : LipschitzOnWith K F (closedBall x₀ a ∩ halfSpace d)) :
    ∃ ε > (0 : ℝ), ∃ α : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin d),
      ContinuousOn α (closedBall x₀ (a / 2) ×ˢ Icc (-ε) ε) ∧
      ∀ y ∈ closedBall x₀ (a / 2 : ℝ),
        α (y, 0) = y ∧
        (∀ t ∈ Icc (-ε) ε, α (y, t) ∈ closedBall x₀ (a : ℝ)) ∧
        (∀ t ∈ Icc (-ε) ε,
          HasDerivWithinAt (fun s => α (y, s)) ((F ∘ halfSpaceRetraction) (α (y, t))) (Icc (-ε) ε) t) ∧
        ∀ t ∈ Icc (-(ε / 2)) (ε / 2), dist (α (y, t)) y ≤ a / 4 := by
  set G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := F ∘ halfSpaceRetraction with hG
  set L : ℝ≥0 := ‖F x₀‖₊ + K * a with hL
  set ε : ℝ := (a / 2 : ℝ) / (L + 1) with hε
  have hεpos : 0 < ε := by positivity
  have ht₀ : (0 : ℝ) ∈ Icc (-ε) ε := ⟨by linarith, hεpos.le⟩
  have hLε : (L : ℝ) * ε ≤ (a : ℝ) / 2 := by
    rw [hε]
    calc (L : ℝ) * ((a : ℝ) / 2 / (L + 1)) = (L / (L + 1)) * ((a : ℝ) / 2) := by ring
      _ ≤ 1 * ((a : ℝ) / 2) := by
          gcongr
          rw [div_le_one (by positivity)]
          linarith
      _ = (a : ℝ) / 2 := one_mul _
  have hpl : IsPicardLindelof (fun _ : ℝ => G) (tmin := -ε) (tmax := ε) ⟨0, ht₀⟩ x₀ a (a / 2) L K := by
    refine IsPicardLindelof.of_time_independent
      (fun y hy => norm_comp_halfSpaceRetraction_le hx₀ hF hy) (dist_comp_halfSpaceRetraction_le_mul_on_closedBall hx₀ hF) ?_
    have h1 : max (ε - (0 : ℝ)) ((0 : ℝ) - -ε) = ε := by
      rw [sub_zero, zero_sub, neg_neg, max_self]
    rw [h1, NNReal.coe_div, NNReal.coe_two]
    linarith
  obtain ⟨α, hα, hcont⟩ := hpl.exists_forall_mem_closedBall_eq_hasDerivWithinAt_mem_closedBall
  have hr : ((a / 2 : ℝ≥0) : ℝ) = (a : ℝ) / 2 := by rw [NNReal.coe_div, NNReal.coe_two]
  rw [hr] at hα hcont
  refine ⟨ε, hεpos, α, hcont, fun y hy => ?_⟩
  obtain ⟨hα0, hαd, hαm⟩ := hα y hy
  refine ⟨hα0, hαm, hαd, fun t ht => ?_⟩
  have hts : t ∈ Icc (-ε) ε := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hmv := (convex_Icc (-ε) ε).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun s => α (y, s)) (fun s hs => hαd s hs)
    (fun s hs => norm_comp_halfSpaceRetraction_le hx₀ hF (hαm s hs)) ht₀ hts
  have hα0' : α (y, 0) = y := hα0
  simp only [hα0', sub_zero, Real.norm_eq_abs] at hmv
  rw [dist_eq_norm]
  calc ‖α (y, t) - y‖ ≤ L * |t| := hmv
    _ ≤ L * (ε / 2) := by gcongr; exact abs_le.2 ⟨by linarith [ht.1], ht.2⟩
    _ ≤ (a : ℝ) / 4 := by linarith

end

end ClassicalDifferentialTopology.ClassicalTopology.ManifoldTriad

end
