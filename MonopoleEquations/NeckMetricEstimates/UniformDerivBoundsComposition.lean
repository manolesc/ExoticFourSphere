import MonopoleEquations.NeckMetricEstimates.BoundedIteratedFDeriv
open scoped RealInnerProductSpace ContDiff Topology Manifold
open Metric Set Filter
noncomputable section
namespace MonopoleEquations
namespace UniformDerivBoundsComposition

variable {ι E A : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup A]
  [NormedSpace ℝ A]

theorem hasUniformDerivBounds_comp_sub_comp [Fact UniformDerivBoundsClosedUnderAlgebra] (S : ι → Set E) (w : ι → ℝ) (k : ℕ) : ∀ {B : Type} [NormedAddCommGroup B]
    [NormedSpace ℝ B] (G : A → B), HasBoundedIteratedFDeriv G → ∀ g g' : ι → E → A, HasUniformDerivBounds k S 1 g → HasUniformDerivBounds k S 1 g' →
    HasUniformDerivBounds k S w (fun i x => g i x - g' i x) → HasUniformDerivBounds k S w fun i x => G (g i x) - G (g' i x) := by
  induction k with
  | zero => intro B _ _ G hG g g' hg hg' hd; exact hasUniformDerivBounds_zero_comp_sub hG hg hg' hd
  | succ m ih =>
    intro B _ _ G hG g g' hg hg' hd
    refine (hasUniformDerivBounds_succ_iff m S w _).2 ⟨hasUniformDerivBounds_zero_comp_sub hG (hasUniformDerivBounds_of_le_order hg (Nat.zero_le _)) (hasUniformDerivBounds_of_le_order hg' (Nat.zero_le _))
      (hasUniformDerivBounds_of_le_order hd (Nat.zero_le _)), ?_⟩
    have hdg := ((hasUniformDerivBounds_succ_iff m S 1 g).1 hg).2
    have hP := hasUniformDerivBounds_congr_weight (hasUniformDerivBounds_bilinear_apply (ContinuousLinearMap.compL ℝ E A B)
      (ih (fderiv ℝ G) (hasBoundedIteratedFDeriv_fderiv hG) g g' (hasUniformDerivBounds_of_le_order hg (Nat.le_succ m))
        (hasUniformDerivBounds_of_le_order hg' (Nat.le_succ m)) (hasUniformDerivBounds_of_le_order hd (Nat.le_succ m))) hdg) (w' := w)
      (funext fun i => by simp)
    have hdd : HasUniformDerivBounds m S w (fun i x => fderiv ℝ (g i) x - fderiv ℝ (g' i) x) := by
      refine hasUniformDerivBounds_congr_of_eventuallyEq ((hasUniformDerivBounds_succ_iff m S w _).1 hd).2 fun i x hx => ?_
      filter_upwards [hg.1 i x hx, hg'.1 i x hx] with y h1 h2
      exact (fderiv_sub (h1.differentiableAt (by simp)) (h2.differentiableAt (by simp))).symm
    have hQ := hasUniformDerivBounds_congr_weight (hasUniformDerivBounds_bilinear_apply (ContinuousLinearMap.compL ℝ E A B)
      (hasUniformDerivBounds_comp_left (hasBoundedIteratedFDeriv_fderiv hG) m (hasUniformDerivBounds_of_le_order hg' (Nat.le_succ m))) hdd) (w' := w)
      (funext fun i => by simp)
    refine hasUniformDerivBounds_congr_of_eventuallyEq (hasUniformDerivBounds_add hP hQ) fun i x hx => ?_
    filter_upwards [hg.1 i x hx, hg'.1 i x hx] with y h1 h2
    have dG : Differentiable ℝ G := hG.1.differentiable (by simp)
    have e1 : HasFDerivAt (fun x => G (g i x)) ((fderiv ℝ G (g i y)).comp (fderiv ℝ (g i) y)) y :=
      (dG _).hasFDerivAt.comp y (h1.differentiableAt (by simp)).hasFDerivAt
    have e2 : HasFDerivAt (fun x => G (g' i x)) ((fderiv ℝ G (g' i y)).comp (fderiv ℝ (g' i) y)) y :=
      (dG _).hasFDerivAt.comp y (h2.differentiableAt (by simp)).hasFDerivAt
    have e3 : HasFDerivAt (fun x => G (g i x) - G (g' i x)) _ y := e1.sub e2
    rw [e3.fderiv]
    ext v
    simp only [sub_apply, ContinuousLinearMap.comp_apply,
      add_apply, ContinuousLinearMap.compL_apply, Function.comp_apply, map_sub]
    abel

variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]

theorem exists_hasBoundedIteratedFDeriv_eventuallyEq [FiniteDimensional ℝ A] (K : Set A) (hK : IsCompact K) (F : A → B)
    (hF : ∀ y ∈ K, IsSmoothNear F y) : ∃ G : A → B, HasBoundedIteratedFDeriv G ∧ ∀ y ∈ K, G =ᶠ[𝓝 y] F := by
  have hKU : K ⊆ interior {z | ContDiffAt ℝ ∞ F z} := fun y hy => mem_interior_iff_mem_nhds.2 (hF y hy)
  obtain ⟨L, hL, hKL, hLU⟩ := exists_compact_between hK isOpen_interior hKU
  obtain ⟨f, h1, h0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior 𝓘(ℝ, A) (n := ⊤)
    hK.isClosed hKL
  have hf : ContDiff ℝ ∞ (f : A → ℝ) := contMDiff_iff_contDiff.1 f.contMDiff
  have hcf : HasCompactSupport (f : A → ℝ) := HasCompactSupport.intro hL fun z hz => h0 z hz
  refine ⟨fun z => f z • F z, hasBoundedIteratedFDeriv_of_hasCompactSupport ?_ ?_, fun y hy => ?_⟩
  · refine contDiff_iff_contDiffAt.2 fun z => ?_
    by_cases hz : z ∈ L
    · exact hf.contDiffAt.smul (interior_subset (hLU hz))
    · refine contDiffAt_const (c := (0 : B)).congr_of_eventuallyEq ?_
      filter_upwards [hL.isClosed.isOpen_compl.mem_nhds hz] with y hy
      simp [h0 y hy]
  · exact hcf.smul_right (f' := F)
  · filter_upwards [h1.filter_mono (nhds_le_nhdsSet hy)] with z hz
    simp [hz]

theorem hasUniformDerivBounds_comp_and_comp_sub_of_isCompact [Fact UniformDerivBoundsClosedUnderAlgebra] [FiniteDimensional ℝ A] (k : ℕ) (S : ι → Set E) (w : ι → ℝ)
    (K : Set A) (F : A → B) (g g' : ι → E → A) (hK : IsCompact K) (hF : ∀ y ∈ K, IsSmoothNear F y)
    (hg : HasUniformDerivBounds k S 1 g) (hm : ∀ i, MapsTo (g i) (S i) K) :
    HasUniformDerivBounds k S 1 (fun i => F ∘ g i) ∧
    (HasUniformDerivBounds k S 1 g' → (∀ i, MapsTo (g' i) (S i) K) → HasUniformDerivBounds k S w (fun i x => g i x - g' i x) →
      HasUniformDerivBounds k S w fun i x => F (g i x) - F (g' i x)) := by
  obtain ⟨G, hG, hGF⟩ := exists_hasBoundedIteratedFDeriv_eventuallyEq K hK F hF
  have ev : ∀ (h : ι → E → A), HasUniformDerivBounds k S 1 h → (∀ i, MapsTo (h i) (S i) K) →
      ∀ i, ∀ x ∈ S i, F ∘ h i =ᶠ[𝓝 x] G ∘ h i := fun h hh hhm i x hx =>
    ((hGF _ (hhm i hx)).comp_tendsto (hh.1 i x hx).self_of_nhds.continuousAt).symm
  refine ⟨hasUniformDerivBounds_congr_of_eventuallyEq (hasUniformDerivBounds_comp_left hG k hg) (ev g hg hm), fun hg' hm' hd => ?_⟩
  refine hasUniformDerivBounds_congr_of_eventuallyEq (hasUniformDerivBounds_comp_sub_comp S w k G hG g g' hg hg' hd) fun i x hx => ?_
  exact (ev g hg hm i x hx).sub (ev g' hg' hm' i x hx)

theorem exists_norm_le_of_hasCompactSupport_deriv {F : ℝ → B} (hF : ContDiff ℝ ∞ F) (hc : HasCompactSupport (deriv F)) :
    ∃ M, ∀ x, ‖F x‖ ≤ M := by
  obtain ⟨r, hr0, hr⟩ := hc.isCompact.isBounded.subset_closedBall_lt 0 0
  set R := r + 1
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℝ) R).exists_bound_of_continuousOn
    hF.continuous.continuousOn
  have hd0 : ∀ y : ℝ, R ≤ |y| → deriv F y = 0 := fun y hy => by
    refine image_eq_zero_of_notMem_tsupport fun h => ?_
    have := hr h
    rw [mem_closedBall, Real.dist_eq, sub_zero] at this
    linarith
  have cst : ∀ a b : ℝ, a ≤ b → (∀ y ∈ Icc a b, R ≤ |y|) → F b = F a := fun a b hab hy => by
    have := Convex.norm_image_sub_le_of_norm_deriv_le (s := Icc a b) (C := 0)
      (fun y _ => hF.differentiable (by simp) y) (fun y hy' => by rw [hd0 y (hy y hy'), norm_zero])
      (convex_Icc a b) (left_mem_Icc.2 hab) (right_mem_Icc.2 hab)
    rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at this
    exact this
  have hR : R ∈ closedBall (0 : ℝ) R := by
    rw [mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg (by linarith)]
  have hR' : -R ∈ closedBall (0 : ℝ) R := by
    rw [mem_closedBall, Real.dist_eq, sub_zero, abs_neg, abs_of_nonneg (by linarith)]
  refine ⟨M, fun x => ?_⟩
  rcases le_or_gt x R with h1 | h1
  · rcases le_or_gt (-R) x with h2 | h2
    · exact hM x (by rw [mem_closedBall, Real.dist_eq, sub_zero, abs_le]; exact ⟨h2, h1⟩)
    · rw [← cst x (-R) h2.le fun y hy => by rw [abs_of_neg (by linarith [hy.2])]; linarith [hy.2]]
      exact hM _ hR'
  · rw [cst R x h1.le fun y hy => by rw [abs_of_pos (by linarith [hy.1])]; exact hy.1]
    exact hM _ hR

theorem hasBoundedIteratedFDeriv_of_hasCompactSupport_deriv {F : ℝ → B} (hF : ContDiff ℝ ∞ F) (hc : HasCompactSupport (deriv F)) :
    HasBoundedIteratedFDeriv F := by
  have hcf : HasCompactSupport (fderiv ℝ F) := by
    refine hc.mono' fun x hx => subset_tsupport _ ?_
    rw [Function.mem_support] at hx ⊢
    intro h0; apply hx
    rw [← norm_eq_zero, ← norm_deriv_eq_norm_fderiv, h0, norm_zero]
  refine ⟨hF, fun j => ?_⟩
  cases j with
  | zero =>
    obtain ⟨M, hM⟩ := exists_norm_le_of_hasCompactSupport_deriv hF hc
    exact ⟨M, fun x => by rw [norm_iteratedFDeriv_zero]; exact hM x⟩
  | succ m =>
    obtain ⟨C, hC⟩ := ((hF.fderiv_right (m := ∞) (by simp)).continuous_iteratedFDeriv
      (m := m) (by exact_mod_cast le_top)).bounded_above_of_compact_support (hcf.iteratedFDeriv m)
    exact ⟨C, fun x => by rw [← norm_iteratedFDeriv_fderiv]; exact hC x⟩

end UniformDerivBoundsComposition

open UniformDerivBoundsComposition in
theorem uniformDerivBoundsClosedUnderComp [Fact UniformDerivBoundsClosedUnderAlgebra] : UniformDerivBoundsClosedUnderComp := by
  intro ι E A B _ _ _ _ _ _ k S w
  refine ⟨fun S' F h hF hm hs hdh => hasUniformDerivBounds_succ_comp S k w S' F h hF hm hs hdh,
    fun K F g g' hK hF hg hm => hasUniformDerivBounds_comp_and_comp_sub_of_isCompact k S w K F g g' hK hF hg hm,
    fun F hF hc => hasUniformDerivBounds_const_univ (hasBoundedIteratedFDeriv_of_hasCompactSupport_deriv hF hc) k⟩

instance instFactUniformDerivBoundsClosedUnderComp [Fact UniformDerivBoundsClosedUnderAlgebra] : Fact UniformDerivBoundsClosedUnderComp := ⟨uniformDerivBoundsClosedUnderComp⟩

end MonopoleEquations
