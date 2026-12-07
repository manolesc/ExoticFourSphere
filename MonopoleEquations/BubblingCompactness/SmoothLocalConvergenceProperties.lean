import MonopoleEquations.BubblingCompactness.GaugeFixingStatements
open scoped ContDiff Topology
open Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace IteratedFDerivLocalBounds

variable {E W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup W]
  [NormedSpace ℝ W]

theorem norm_iteratedFDeriv_zero_sub (f g : E → W) (y : E) :
    ‖iteratedFDeriv ℝ 0 f y - iteratedFDeriv ℝ 0 g y‖ = ‖f y - g y‖ := by
  rw [iteratedFDeriv_zero_eq_comp, iteratedFDeriv_zero_eq_comp]
  simp only [Function.comp_apply]
  rw [← map_sub, LinearIsometryEquiv.norm_map]

theorem norm_iteratedFDeriv_fderiv_sub (f g : E → W) (j : ℕ) (y : E) :
    ‖iteratedFDeriv ℝ j (fderiv ℝ f) y - iteratedFDeriv ℝ j (fderiv ℝ g) y‖ =
      ‖iteratedFDeriv ℝ (j + 1) f y - iteratedFDeriv ℝ (j + 1) g y‖ := by
  rw [iteratedFDeriv_succ_eq_comp_right, iteratedFDeriv_succ_eq_comp_right]
  simp only [Function.comp_apply]
  rw [← map_sub, LinearIsometryEquiv.norm_map]

theorem exists_finset_ball_cover_of_isCompact {K : Set E} (hK : IsCompact K) (P : E → ℝ → Prop)
    (h : ∀ x ∈ K, ∃ ρ > 0, P x ρ) :
    ∃ (t : Finset E) (ρ : E → ℝ), (∀ x ∈ t, 0 < ρ x ∧ P x (ρ x)) ∧
      K ⊆ ⋃ x ∈ t, ball x (ρ x) := by
  classical
  let ρ : E → ℝ := fun x => if hx : x ∈ K then Classical.choose (h x hx) else 1
  have hρ : ∀ x ∈ K, 0 < ρ x ∧ P x (ρ x) := by
    intro x hx
    simp only [ρ, dif_pos hx]
    exact Classical.choose_spec (h x hx)
  obtain ⟨t, htK, ht⟩ := hK.elim_nhds_subcover (fun x => ball x (ρ x))
    (fun x hx => ball_mem_nhds x (hρ x hx).1)
  exact ⟨t, ρ, fun x hx => hρ x (htK x hx), ht⟩

theorem contDiffOn_biUnion_ball {t : Finset E} {ρ : E → ℝ} {f : E → W}
    (h : ∀ x ∈ t, ContDiffOn ℝ ∞ f (ball x (ρ x))) :
    ContDiffOn ℝ ∞ f (⋃ x ∈ t, ball x (ρ x)) := by
  apply contDiffOn_of_locally_contDiffOn
  intro y hy
  obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 hy
  exact ⟨ball x (ρ x), isOpen_ball, hyx, (h x hx).mono inter_subset_right⟩

theorem exists_closedBall_norm_iteratedFDeriv_le [ProperSpace E] {U : Set E} {g : E → W} (hU : IsOpen U)
    (hg : ContDiffOn ℝ ∞ g U) {x : E} (hx : x ∈ U) (k : ℕ) :
    ∃ r > 0, ∃ M : ℝ, closedBall x r ⊆ U ∧
      ∀ j ≤ k, ∀ y ∈ closedBall x r, ‖iteratedFDeriv ℝ j g y‖ ≤ M := by
  obtain ⟨r0, hr0, hsub⟩ := Metric.isOpen_iff.1 hU x hx
  have hcb : closedBall x (r0 / 2) ⊆ U := (closedBall_subset_ball (by linarith)).trans hsub
  have hc : ∀ j : ℕ, ContinuousOn (iteratedFDeriv ℝ j g) U := fun j =>
    (hg.continuousOn_iteratedFDerivWithin (by exact_mod_cast le_top) hU.uniqueDiffOn).congr
      (fun y hy => (iteratedFDerivWithin_of_isOpen j hU hy).symm)
  have hs : ContinuousOn (fun y => ∑ j ∈ Finset.range (k + 1), ‖iteratedFDeriv ℝ j g y‖)
      (closedBall x (r0 / 2)) :=
    continuousOn_finsetSum _ fun j _ => ((hc j).mono hcb).norm
  obtain ⟨M, hM⟩ := (isCompact_closedBall x (r0 / 2)).exists_bound_of_continuousOn hs
  refine ⟨r0 / 2, by linarith, M, hcb, fun j hj y hy => ?_⟩
  have h1 := hM y hy
  rw [Real.norm_eq_abs] at h1
  calc ‖iteratedFDeriv ℝ j g y‖ ≤ ∑ i ∈ Finset.range (k + 1), ‖iteratedFDeriv ℝ i g y‖ :=
        Finset.single_le_sum (f := fun i => ‖iteratedFDeriv ℝ i g y‖)
          (fun _ _ => norm_nonneg _) (Finset.mem_range.2 (by omega))
    _ ≤ M := (le_abs_self _).trans h1

end IteratedFDerivLocalBounds

section
variable {ι E W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup W]
  [NormedSpace ℝ W] {l : Filter ι} {U : Set E} {f : ι → E → W} {g : E → W}

theorem TendstoSmoothLocally.locallyUniformContDiffBounded [FiniteDimensional ℝ E] (h : TendstoSmoothLocally l U f g) : LocallyUniformContDiffBounded l U f := by
  intro x hx k
  obtain ⟨ρ, hρ, hconv⟩ := h.tendsto_iteratedFDeriv x hx k
  obtain ⟨r, hr, M, -, hM⟩ := IteratedFDerivLocalBounds.exists_closedBall_norm_iteratedFDeriv_le h.isOpen h.contDiffOn hx k
  refine ⟨min r ρ, lt_min hr hρ, M + 1, ?_⟩
  filter_upwards [hconv 1 one_pos] with n hn
  refine ⟨isOpen_ball, hn.1.mono (ball_subset_ball (min_le_right _ _)), fun j hj y hy => ?_⟩
  have hy1 : y ∈ ball x ρ := ball_subset_ball (min_le_right _ _) hy
  have hy2 : y ∈ closedBall x r :=
    ball_subset_closedBall (ball_subset_ball (min_le_left _ _) hy)
  have h1 := hn.2 j hj y hy1
  have h2 := hM j hj y hy2
  have h3 := norm_sub_norm_le (iteratedFDeriv ℝ j (f n) y) (iteratedFDeriv ℝ j g y)
  linarith

theorem TendstoSmoothLocally.tendstoSmoothLocally_fderiv (h : TendstoSmoothLocally l U f g) :
    TendstoSmoothLocally l U (fun n => fderiv ℝ (f n)) (fderiv ℝ g) := by
  refine ⟨h.isOpen, ((contDiffOn_infty_iff_fderiv_of_isOpen h.isOpen).1 h.contDiffOn).2,
    fun x hx k => ?_⟩
  obtain ⟨ρ, hρ, hconv⟩ := h.tendsto_iteratedFDeriv x hx (k + 1)
  refine ⟨ρ, hρ, fun ε hε => ?_⟩
  filter_upwards [hconv ε hε] with n hn
  refine ⟨((contDiffOn_infty_iff_fderiv_of_isOpen isOpen_ball).1 hn.1).2, fun j hj y hy => ?_⟩
  rw [IteratedFDerivLocalBounds.norm_iteratedFDeriv_fderiv_sub]
  exact hn.2 (j + 1) (by omega) y hy

theorem TendstoSmoothLocally.tendsto (h : TendstoSmoothLocally l U f g) {x : E} (hx : x ∈ U) :
    Tendsto (fun n => f n x) l (𝓝 (g x)) := by
  obtain ⟨ρ, hρ, hconv⟩ := h.tendsto_iteratedFDeriv x hx 0
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hconv (ε / 2) (half_pos hε)] with n hn
  have h1 := hn.2 0 le_rfl x (mem_ball_self hρ)
  rw [IteratedFDerivLocalBounds.norm_iteratedFDeriv_zero_sub, ← dist_eq_norm] at h1
  linarith

theorem TendstoSmoothLocally.tendstoUniformlyOn_and_eventually_contDiffOn (h : TendstoSmoothLocally l U f g) {K : Set E} (hKU : K ⊆ U) (hK : IsCompact K) :
    TendstoUniformlyOn f g l K ∧
      (∀ᶠ n in l, ∃ O, IsOpen O ∧ K ⊆ O ∧ ContDiffOn ℝ ∞ (f n) O) := by
  obtain ⟨t, ρ, ht, hKt⟩ := IteratedFDerivLocalBounds.exists_finset_ball_cover_of_isCompact hK
    (fun x ρ => ∀ ε > 0, ∀ᶠ n in l, ContDiffOn ℝ ∞ (f n) (ball x ρ) ∧
      ∀ j ≤ 0, ∀ y ∈ ball x ρ, ‖iteratedFDeriv ℝ j (f n) y - iteratedFDeriv ℝ j g y‖ ≤ ε)
    (fun x hx => h.tendsto_iteratedFDeriv x (hKU hx) 0)
  have hall : ∀ ε > 0, ∀ᶠ n in l, ∀ x ∈ t, ContDiffOn ℝ ∞ (f n) (ball x (ρ x)) ∧
      ∀ j ≤ 0, ∀ y ∈ ball x (ρ x),
        ‖iteratedFDeriv ℝ j (f n) y - iteratedFDeriv ℝ j g y‖ ≤ ε :=
    fun ε hε => (eventually_all_finset t).2 fun x hx => (ht x hx).2 ε hε
  constructor
  · rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [hall (ε / 2) (half_pos hε)] with n hn y hy
    obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 (hKt hy)
    have h1 := (hn x hx).2 0 le_rfl y hyx
    rw [IteratedFDerivLocalBounds.norm_iteratedFDeriv_zero_sub, ← dist_eq_norm, dist_comm] at h1
    linarith
  · filter_upwards [hall 1 one_pos] with n hn
    exact ⟨_, isOpen_biUnion fun x _ => isOpen_ball, hKt,
      IteratedFDerivLocalBounds.contDiffOn_biUnion_ball fun x hx => (hn x hx).1⟩

theorem TendstoSmoothLocally.mono (h : TendstoSmoothLocally l U f g) {U' : Set E} (hU' : U' ⊆ U) (ho : IsOpen U') :
    TendstoSmoothLocally l U' f g :=
  ⟨ho, h.contDiffOn.mono hU', fun x hx k => h.tendsto_iteratedFDeriv x (hU' hx) k⟩

theorem LocallyUniformContDiffBounded.exists_isOpen_uniformContDiffBound_of_isCompact (h : LocallyUniformContDiffBounded l U f) {K : Set E} (hKU : K ⊆ U) (hK : IsCompact K)
    (k : ℕ) : ∃ O, IsOpen O ∧ K ⊆ O ∧ UniformContDiffBound l (fun _ => O) k f := by
  obtain ⟨t, ρ, ht, hKt⟩ := IteratedFDerivLocalBounds.exists_finset_ball_cover_of_isCompact hK (fun x ρ => UniformContDiffBound l (fun _ => ball x ρ) k f)
    (fun x hx => h x (hKU hx) k)
  have hC0 : ∀ x ∈ t, ∃ C : ℝ, ∀ᶠ n in l, IsOpen (ball x (ρ x)) ∧
      ContDiffOn ℝ ∞ (f n) (ball x (ρ x)) ∧
      ∀ j ≤ k, ∀ y ∈ ball x (ρ x), ‖iteratedFDeriv ℝ j (f n) y‖ ≤ C :=
    fun x hx => (ht x hx).2
  choose! C hC using hC0
  refine ⟨_, isOpen_biUnion fun x _ => isOpen_ball, hKt, ∑ x ∈ t, |C x|, ?_⟩
  have hall : ∀ᶠ n in l, ∀ x ∈ t, IsOpen (ball x (ρ x)) ∧
      ContDiffOn ℝ ∞ (f n) (ball x (ρ x)) ∧
      ∀ j ≤ k, ∀ y ∈ ball x (ρ x), ‖iteratedFDeriv ℝ j (f n) y‖ ≤ C x :=
    (eventually_all_finset t).2 hC
  filter_upwards [hall] with n hn
  refine ⟨isOpen_biUnion fun x _ => isOpen_ball,
    IteratedFDerivLocalBounds.contDiffOn_biUnion_ball fun x hx => (hn x hx).2.1, fun j hj y hy => ?_⟩
  obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 hy
  calc _ ≤ C x := (hn x hx).2.2 j hj y hyx
    _ ≤ |C x| := le_abs_self _
    _ ≤ ∑ x ∈ t, |C x| :=
      Finset.single_le_sum (f := fun x => |C x|) (fun _ _ => abs_nonneg _) hx

theorem TendstoSmoothLocally.of_tendsto [Fact SmoothLocalCompactness] [FiniteDimensional ℝ E] [FiniteDimensional ℝ W]
    (u : Ultrafilter ι) (hU : IsOpen U) (hf : LocallyUniformContDiffBounded (u : Filter ι) U f)
    (hg : ∀ x ∈ U, Tendsto (fun n => f n x) (u : Filter ι) (𝓝 (g x))) :
    TendstoSmoothLocally (u : Filter ι) U f g := by
  obtain ⟨g', hg'⟩ := (Fact.out : SmoothLocalCompactness) ι E W u U f hU hf
  have heq : EqOn g g' U := fun x hx => tendsto_nhds_unique (hg x hx) (hg'.tendsto hx)
  refine ⟨hU, hg'.contDiffOn.congr heq, fun x hx k => ?_⟩
  obtain ⟨ρ, hρ, hconv⟩ := hg'.tendsto_iteratedFDeriv x hx k
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 hU x hx
  refine ⟨min ρ r, lt_min hρ hr, fun ε hε => ?_⟩
  filter_upwards [hconv ε hε] with n hn
  refine ⟨hn.1.mono (ball_subset_ball (min_le_left _ _)), fun j hj y hy => ?_⟩
  have hyU : y ∈ U := hsub (ball_subset_ball (min_le_right _ _) hy)
  have hev : g =ᶠ[𝓝 y] g' := Filter.eventuallyEq_of_mem (hU.mem_nhds hyU) heq
  rw [(hev.iteratedFDeriv ℝ j).eq_of_nhds]
  exact hn.2 j hj y (ball_subset_ball (min_le_left _ _) hy)

end

theorem tendstoSmoothLocallyProperties_of_smoothLocalCompactness [Fact SmoothLocalCompactness] : TendstoSmoothLocallyProperties := by
  intro ι E W _ _ _ _ _ _ U f g
  exact ⟨fun l h => ⟨h.locallyUniformContDiffBounded, h.tendstoSmoothLocally_fderiv, fun x hx => h.tendsto hx,
    fun K hKU hK => h.tendstoUniformlyOn_and_eventually_contDiffOn hKU hK, fun U' hU' ho => h.mono hU' ho⟩,
    fun l h K hKU hK k => h.exists_isOpen_uniformContDiffBound_of_isCompact hKU hK k,
    fun l hU hf hg => TendstoSmoothLocally.of_tendsto l hU hf hg⟩

instance instFactTendstoSmoothLocallyProperties [Fact SmoothLocalCompactness] : Fact TendstoSmoothLocallyProperties := ⟨tendstoSmoothLocallyProperties_of_smoothLocalCompactness⟩

end MonopoleEquations
