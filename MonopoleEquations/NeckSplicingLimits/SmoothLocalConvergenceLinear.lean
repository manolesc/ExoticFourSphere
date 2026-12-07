import MonopoleEquations.NeckSplicingLimits.LinearizedBubbleTree
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace RootSplicingLimit

section
variable {ι E W W' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup W]
  [NormedSpace ℝ W] [NormedAddCommGroup W'] [NormedSpace ℝ W']

theorem contDiffAt_of_contDiffOn_isOpen {f : E → W} {s : Set E} {y : E} (hf : ContDiffOn ℝ ∞ f s) (hs : IsOpen s) (hy : y ∈ s)
    (j : ℕ) : ContDiffAt ℝ j f y :=
  (hf.contDiffAt (hs.mem_nhds hy)).of_le (by exact_mod_cast le_top)

theorem exists_ball_subset_iteratedFDeriv_sub_le {l : Filter ι} {U : Set E} {f : ι → E → W} {g : E → W} (h : TendstoSmoothLocally l U f g)
    {x : E} (hx : x ∈ U) (k : ℕ) : ∃ ρ > 0, ball x ρ ⊆ U ∧ ∀ ε > 0, ∀ᶠ n in l,
      ContDiffOn ℝ ∞ (f n) (ball x ρ) ∧ ∀ j ≤ k, ∀ y ∈ ball x ρ,
        ‖iteratedFDeriv ℝ j (f n) y - iteratedFDeriv ℝ j g y‖ ≤ ε := by
  obtain ⟨ρ, hρ, H⟩ := h.tendsto_iteratedFDeriv x hx k
  obtain ⟨ρ0, hρ0, hU⟩ := Metric.isOpen_iff.1 h.isOpen x hx
  refine ⟨min ρ ρ0, lt_min hρ hρ0, (ball_subset_ball (min_le_right _ _)).trans hU, fun ε hε => ?_⟩
  exact (H ε hε).mono fun n hn => ⟨hn.1.mono (ball_subset_ball (min_le_left _ _)),
    fun j hj y hy => hn.2 j hj y (ball_subset_ball (min_le_left _ _) hy)⟩

theorem tendstoSmoothLocally_clm_comp {l : Filter ι} {U : Set E} {f : ι → E → W} {g : E → W} (h : TendstoSmoothLocally l U f g)
    (L : W →L[ℝ] W') : TendstoSmoothLocally l U (fun n x => L (f n x)) (fun x => L (g x)) := by
  refine ⟨h.isOpen, L.contDiff.comp_contDiffOn h.contDiffOn, fun x hx k => ?_⟩
  obtain ⟨ρ, hρ, hsub, H⟩ := exists_ball_subset_iteratedFDeriv_sub_le h hx k
  refine ⟨ρ, hρ, fun ε hε => ?_⟩
  refine (H (ε / (‖L‖ + 1)) (by positivity)).mono fun n hn =>
    ⟨L.contDiff.comp_contDiffOn hn.1, fun j hj y hy => ?_⟩
  have e1 : iteratedFDeriv ℝ j (fun x => L (f n x)) y =
      L.compContinuousMultilinearMap (iteratedFDeriv ℝ j (f n) y) :=
    L.iteratedFDeriv_comp_left (contDiffAt_of_contDiffOn_isOpen hn.1 isOpen_ball hy j) le_rfl
  have e2 : iteratedFDeriv ℝ j (fun x => L (g x)) y =
      L.compContinuousMultilinearMap (iteratedFDeriv ℝ j g y) :=
    L.iteratedFDeriv_comp_left (contDiffAt_of_contDiffOn_isOpen h.contDiffOn h.isOpen (hsub hy) j) le_rfl
  have e3 : L.compContinuousMultilinearMap (iteratedFDeriv ℝ j (f n) y) -
      L.compContinuousMultilinearMap (iteratedFDeriv ℝ j g y) =
      L.compContinuousMultilinearMap (iteratedFDeriv ℝ j (f n) y - iteratedFDeriv ℝ j g y) := by
    ext v; simp
  rw [e1, e2, e3]
  refine (L.norm_compContinuousMultilinearMap_le _).trans ?_
  have h1 := hn.2 j hj y hy
  have hL : 0 ≤ ‖L‖ := norm_nonneg _
  calc ‖L‖ * ‖iteratedFDeriv ℝ j (f n) y - iteratedFDeriv ℝ j g y‖ ≤ ‖L‖ * (ε / (‖L‖ + 1)) :=
        mul_le_mul_of_nonneg_left h1 hL
    _ ≤ (‖L‖ + 1) * (ε / (‖L‖ + 1)) := by gcongr; linarith
    _ = ε := by field_simp

theorem tendstoSmoothLocally_add {l : Filter ι} {U : Set E} {f f₂ : ι → E → W} {g g₂ : E → W} (h : TendstoSmoothLocally l U f g)
    (h₂ : TendstoSmoothLocally l U f₂ g₂) : TendstoSmoothLocally l U (fun n x => f n x + f₂ n x) (fun x => g x + g₂ x) := by
  refine ⟨h.isOpen, h.contDiffOn.add h₂.contDiffOn, fun x hx k => ?_⟩
  obtain ⟨ρ, hρ, hsub, H⟩ := exists_ball_subset_iteratedFDeriv_sub_le h hx k
  obtain ⟨ρ₂, hρ₂, hsub₂, H₂⟩ := exists_ball_subset_iteratedFDeriv_sub_le h₂ hx k
  refine ⟨min ρ ρ₂, lt_min hρ hρ₂, fun ε hε => ?_⟩
  have b1 : ball x (min ρ ρ₂) ⊆ ball x ρ := ball_subset_ball (min_le_left _ _)
  have b2 : ball x (min ρ ρ₂) ⊆ ball x ρ₂ := ball_subset_ball (min_le_right _ _)
  refine ((H (ε / 2) (by positivity)).and (H₂ (ε / 2) (by positivity))).mono fun n hn =>
    ⟨(hn.1.1.mono b1).add (hn.2.1.mono b2), fun j hj y hy => ?_⟩
  have e1 : iteratedFDeriv ℝ j (fun x => f n x + f₂ n x) y =
      iteratedFDeriv ℝ j (f n) y + iteratedFDeriv ℝ j (f₂ n) y :=
    iteratedFDeriv_add_apply (contDiffAt_of_contDiffOn_isOpen hn.1.1 isOpen_ball (b1 hy) j) (contDiffAt_of_contDiffOn_isOpen hn.2.1 isOpen_ball (b2 hy) j)
  have e2 : iteratedFDeriv ℝ j (fun x => g x + g₂ x) y =
      iteratedFDeriv ℝ j g y + iteratedFDeriv ℝ j g₂ y :=
    iteratedFDeriv_add_apply (contDiffAt_of_contDiffOn_isOpen h.contDiffOn h.isOpen (hsub (b1 hy)) j)
      (contDiffAt_of_contDiffOn_isOpen h₂.contDiffOn h₂.isOpen (hsub₂ (b2 hy)) j)
  rw [e1, e2]
  have h1 := hn.1.2 j hj y (b1 hy)
  have h2 := hn.2.2 j hj y (b2 hy)
  calc ‖iteratedFDeriv ℝ j (f n) y + iteratedFDeriv ℝ j (f₂ n) y -
        (iteratedFDeriv ℝ j g y + iteratedFDeriv ℝ j g₂ y)‖
      = ‖(iteratedFDeriv ℝ j (f n) y - iteratedFDeriv ℝ j g y) +
        (iteratedFDeriv ℝ j (f₂ n) y - iteratedFDeriv ℝ j g₂ y)‖ := by congr 1; abel
    _ ≤ ε / 2 + ε / 2 := (norm_add_le _ _).trans (add_le_add h1 h2)
    _ = ε := by ring

theorem tendstoSmoothLocally_zero {l : Filter ι} {U : Set E} (hU : IsOpen U) :
    TendstoSmoothLocally l U (fun (_ : ι) (_ : E) => (0 : W)) (fun _ => 0) := by
  refine ⟨hU, contDiffOn_const, fun x _ k => ⟨1, one_pos, fun ε hε =>
    Eventually.of_forall fun n => ⟨contDiffOn_const, fun j _ y _ => ?_⟩⟩⟩
  simp [hε.le]

theorem tendstoSmoothLocally_congr {l : Filter ι} {U : Set E} {f f₂ : ι → E → W} {g g₂ : E → W}
    (h : TendstoSmoothLocally l U f g) (hf : f = f₂) (hg : g = g₂) : TendstoSmoothLocally l U f₂ g₂ := hf ▸ hg ▸ h
end

end RootSplicingLimit
end MonopoleEquations
