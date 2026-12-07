import MonopoleEquations.CuspNeckDensities.ParametrizedBaseCharts
open scoped ContDiff Topology
open Metric Set Filter
noncomputable section
namespace MonopoleEquations.UniformChartOperations

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem natCast_le_top (n : ℕ) : ((n : ℕ∞ω)) ≤ (∞ : ℕ∞ω) := by exact_mod_cast le_top

theorem isSmoothNear_of_contDiffOn_isOpen {O : Set E} {f : E → F} (hO : IsOpen O) (hf : ContDiffOn ℝ ∞ f O) {p : E} (hp : p ∈ O) :
    IsSmoothNear f p :=
  Filter.eventually_of_mem (hO.mem_nhds hp) fun _ hy => hf.contDiffAt (hO.mem_nhds hy)

theorem isSmoothNear_comp_of_contDiff_inner {g : F → G} {h : E → F} {x : E} (hg : IsSmoothNear g (h x)) (hh : ContDiff ℝ ∞ h) :
    IsSmoothNear (g ∘ h) x :=
  ((hh.continuous.tendsto x).eventually hg).mono fun y hy => hy.comp y hh.contDiffAt

theorem isSmoothNear_comp_of_contDiff_outer {g : F → G} {h : E → F} {x : E} (hh : IsSmoothNear h x) (hg : ContDiff ℝ ∞ g) :
    IsSmoothNear (g ∘ h) x :=
  hh.mono fun y hy => hg.contDiffAt.comp y hy

theorem isSmoothNear_of_contDiff {g : F → G} (hg : ContDiff ℝ ∞ g) (y : F) : IsSmoothNear g y :=
  Filter.Eventually.of_forall fun _ => hg.contDiffAt

theorem exists_isOpen_contDiffOn_of_isSmoothNear {g : F → G} {y : F} (h : IsSmoothNear g y) : ∃ t, IsOpen t ∧ y ∈ t ∧ ContDiffOn ℝ ∞ g t :=
  ⟨interior {z | ContDiffAt ℝ ∞ g z}, isOpen_interior, mem_interior_iff_mem_nhds.2 h,
    fun z hz => (show ContDiffAt ℝ ∞ g z from interior_subset hz).contDiffWithinAt⟩

theorem norm_iteratedFDeriv_comp_le_factorial_mul {g : F → G} {h : E → F} {x : E} (hg : IsSmoothNear g (h x)) (hh : ContDiff ℝ ∞ h) {n : ℕ}
    {C D : ℝ} (hC : ∀ i ≤ n, ‖iteratedFDeriv ℝ i g (h x)‖ ≤ C)
    (hD : ∀ i, 1 ≤ i → i ≤ n → ‖iteratedFDeriv ℝ i h x‖ ≤ D ^ i) :
    ‖iteratedFDeriv ℝ n (g ∘ h) x‖ ≤ n.factorial * C * D ^ n := by
  obtain ⟨t, ht, hyt, hgt⟩ := exists_isOpen_contDiffOn_of_isSmoothNear hg
  have hs : IsOpen (h ⁻¹' t) := ht.preimage hh.continuous
  have hx : x ∈ h ⁻¹' t := hyt
  have key := norm_iteratedFDerivWithin_comp_le hgt hh.contDiffOn (natCast_le_top n) ht.uniqueDiffOn
    hs.uniqueDiffOn (mapsTo_preimage h t) hx (C := C) (D := D) ?_ ?_
  · rwa [iteratedFDerivWithin_of_isOpen n hs hx] at key
  · intro i hi; rw [iteratedFDerivWithin_of_isOpen i ht hyt]; exact hC i hi
  · intro i h1 hi; rw [iteratedFDerivWithin_of_isOpen i hs hx]; exact hD i h1 hi

theorem norm_iteratedFDeriv_affine_le (L : E →L[ℝ] F) (c : F) (x : E) {i : ℕ} (hi : 1 ≤ i) :
    ‖iteratedFDeriv ℝ i (fun y => L y + c) x‖ ≤ ‖L‖ := by
  obtain ⟨n, rfl⟩ : ∃ n, i = n + 1 := ⟨i - 1, by omega⟩
  rw [← norm_iteratedFDeriv_fderiv]
  have hf : fderiv ℝ (fun y => L y + c) = fun _ => L := by
    funext y; rw [fderiv_add_const]; exact L.fderiv
  rw [hf]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [iteratedFDeriv_const_of_ne (by omega)]; simp

theorem norm_iteratedFDeriv_continuousLinearMap_le (L : E →L[ℝ] F) (x : E) {i : ℕ} (hi : 1 ≤ i) :
    ‖iteratedFDeriv ℝ i L x‖ ≤ ‖L‖ := by
  simpa using norm_iteratedFDeriv_affine_le L 0 x hi

theorem jetBoundedOn_mono {k : ℕ} {C C' : ℝ} {S S' : Set E} {f : E → F} (h : JetBoundedOn k C S f) (hC : C ≤ C')
    (hS : S' ⊆ S) : JetBoundedOn k C' S' f := fun x hx =>
  ⟨(h x (hS hx)).1, fun j hj => ((h x (hS hx)).2 j hj).trans hC⟩

theorem jetBoundedOn_congr {k : ℕ} {C : ℝ} {S : Set E} {f g : E → F} (hS : IsOpen S) (he : EqOn f g S)
    (h : JetBoundedOn k C S f) : JetBoundedOn k C S g := by
  intro x hx
  have hev : f =ᶠ[𝓝 x] g := Filter.eventually_of_mem (hS.mem_nhds hx) he
  obtain ⟨h1, h2⟩ := h x hx
  refine ⟨?_, fun j hj => ?_⟩
  · filter_upwards [h1, hev.eventuallyEq_nhds] with y hy hy' using hy.congr_of_eventuallyEq hy'.symm
  · rw [← (hev.iteratedFDeriv ℝ j).eq_of_nhds]; exact h2 j hj

theorem jetBoundedOn_comp {g : F → G} {h : E → F} {S : Set E} {T : Set F} {k : ℕ} {C D : ℝ} (hg : JetBoundedOn k C T g)
    (hh : ContDiff ℝ ∞ h) (hmap : MapsTo h S T)
    (hD : ∀ x ∈ S, ∀ i, 1 ≤ i → i ≤ k → ‖iteratedFDeriv ℝ i h x‖ ≤ D ^ i) (hD1 : 1 ≤ D) (hC : 0 ≤ C) :
    JetBoundedOn k (k.factorial * C * D ^ k) S (g ∘ h) := by
  intro x hx
  refine ⟨isSmoothNear_comp_of_contDiff_inner (hg (h x) (hmap hx)).1 hh, fun j hj => ?_⟩
  refine (norm_iteratedFDeriv_comp_le_factorial_mul (hg (h x) (hmap hx)).1 hh (n := j) (C := C) (D := D)
    (fun i hi => (hg (h x) (hmap hx)).2 i (hi.trans hj)) (fun i h1 hi => hD x hx i h1 (hi.trans hj))).trans ?_
  have h1 : (j.factorial : ℝ) ≤ k.factorial := by exact_mod_cast Nat.factorial_le hj
  have h2 : D ^ j ≤ D ^ k := pow_le_pow_right₀ hD1 hj
  have h3 : (0 : ℝ) ≤ j.factorial := by positivity
  have h4 : 0 ≤ D ^ j := by positivity
  calc (j.factorial : ℝ) * C * D ^ j ≤ k.factorial * C * D ^ j := by gcongr
    _ ≤ k.factorial * C * D ^ k := by gcongr

theorem exists_jetBoundedOn_of_isCompact {O Kt : Set E} {f : E → F} (hO : IsOpen O) (hf : ContDiffOn ℝ ∞ f O)
    (hKt : IsCompact Kt) (hKtO : Kt ⊆ O) (k : ℕ) : ∃ M, 0 ≤ M ∧ JetBoundedOn k M Kt f := by
  have hb : ∀ j : ℕ, ∃ M, ∀ p ∈ Kt, ‖iteratedFDeriv ℝ j f p‖ ≤ M := by
    intro j
    have hc : ContinuousOn (iteratedFDeriv ℝ j f) O := by
      have := hf.continuousOn_iteratedFDerivWithin (m := j) (natCast_le_top j) hO.uniqueDiffOn
      exact this.congr fun p hp => (iteratedFDerivWithin_of_isOpen j hO hp).symm
    exact hKt.exists_bound_of_continuousOn (hc.mono hKtO)
  choose M hM using hb
  refine ⟨∑ j ∈ Finset.range (k + 1), |M j|, Finset.sum_nonneg fun _ _ => abs_nonneg _,
    fun p hp => ⟨isSmoothNear_of_contDiffOn_isOpen hO hf (hKtO hp), fun j hj => ?_⟩⟩
  calc ‖iteratedFDeriv ℝ j f p‖ ≤ M j := hM j p hp
    _ ≤ |M j| := le_abs_self _
    _ ≤ ∑ j ∈ Finset.range (k + 1), |M j| :=
      Finset.single_le_sum (f := fun j => |M j|) (fun _ _ => abs_nonneg _) (Finset.mem_range.2 (by omega))

end MonopoleEquations.UniformChartOperations
