import MonopoleEquations.BubblingCompactness.TopologicalChargeIntegrality
open scoped Topology
open Metric Set Filter
noncomputable section
namespace MonopoleEquations
namespace OscillationChainBound

def OscillationBounded (O : Set RealFourSpace) (C : ℝ) (x y : RealFourSpace) : Prop :=
  ∀ (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W] (f : RealFourSpace → W) (M : ℝ), 0 ≤ M →
    DifferentiableOn ℝ f O → (∀ z ∈ O, ‖fderiv ℝ f z‖ ≤ M) → ‖f x - f y‖ ≤ C * M

variable {O K : Set RealFourSpace} {C C' : ℝ} {x y z : RealFourSpace}

theorem OscillationBounded.mono (h : OscillationBounded O C x y) (hc : C ≤ C') : OscillationBounded O C' x y :=
  fun W _ _ f M hM hd hb => (h W f M hM hd hb).trans (mul_le_mul_of_nonneg_right hc hM)

theorem OscillationBounded.trans_add (h : OscillationBounded O C x y) (h' : OscillationBounded O C' y z) : OscillationBounded O (C + C') x z := by
  intro W _ _ f M hM hd hb
  have h1 := h W f M hM hd hb
  have h2 := h' W f M hM hd hb
  calc ‖f x - f z‖ = ‖(f x - f y) + (f y - f z)‖ := by rw [sub_add_sub_cancel]
    _ ≤ ‖f x - f y‖ + ‖f y - f z‖ := norm_add_le _ _
    _ ≤ (C + C') * M := by rw [add_mul]; exact add_le_add h1 h2

theorem OscillationBounded.of_mem_ball (hO : IsOpen O) {c : RealFourSpace} {r : ℝ} (hb : ball c r ⊆ O) (hx : x ∈ ball c r)
    (hy : y ∈ ball c r) : OscillationBounded O ‖x - y‖ x y := by
  intro W _ _ f M _ hd hbd
  have := (convex_ball c r).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := f) (C := M)
    (fun w hw => (hd w (hb hw)).differentiableAt (hO.mem_nhds (hb hw)))
    (fun w hw => hbd w (hb hw)) hy hx
  rw [mul_comm]
  exact this

theorem exists_oscillationBounded_of_isPreconnected (hO : IsOpen O) (hK : IsPreconnected K) (hKO : K ⊆ O) (hx : x ∈ K) (hy : y ∈ K) :
    ∃ C, OscillationBounded O C x y := by
  refine hK.induction₂' (fun x y => ∃ C, OscillationBounded O C x y) ?_ ?_ hx hy
  · intro a ha
    obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 hO a (hKO ha)
    have hn : ball a r ∈ 𝓝[K] a := mem_nhdsWithin_of_mem_nhds (ball_mem_nhds a hr)
    filter_upwards [hn] with w hw
    exact ⟨⟨_, OscillationBounded.of_mem_ball hO hb (mem_ball_self hr) hw⟩, ⟨_, OscillationBounded.of_mem_ball hO hb hw (mem_ball_self hr)⟩⟩
  · rintro a b c - - - ⟨C, h⟩ ⟨C', h'⟩
    exact ⟨_, h.trans_add h'⟩

theorem exists_forall_oscillationBounded_of_isCompact (hO : IsOpen O) (hKc : IsCompact K) (hK : IsPreconnected K) (hKO : K ⊆ O) :
    ∃ C, ∀ p ∈ K ×ˢ K, OscillationBounded O C p.1 p.2 := by
  refine (hKc.prod hKc).induction_on (p := fun S => ∃ C, ∀ p ∈ S, OscillationBounded O C p.1 p.2)
    ⟨0, by simp⟩ ?_ ?_ ?_
  · rintro s t hst ⟨C, h⟩
    exact ⟨C, fun p hp => h p (hst hp)⟩
  · rintro s t ⟨C, h⟩ ⟨C', h'⟩
    refine ⟨max C C', ?_⟩
    rintro p (hp | hp)
    · exact (h p hp).mono (le_max_left _ _)
    · exact (h' p hp).mono (le_max_right _ _)
  · rintro ⟨a, b⟩ ⟨ha, hb⟩
    obtain ⟨C0, hC0⟩ := exists_oscillationBounded_of_isPreconnected hO hK hKO ha hb
    obtain ⟨ra, hra, hba⟩ := Metric.isOpen_iff.1 hO a (hKO ha)
    obtain ⟨rb, hrb, hbb⟩ := Metric.isOpen_iff.1 hO b (hKO hb)
    refine ⟨ball a ra ×ˢ ball b rb, mem_nhdsWithin_of_mem_nhds
      (prod_mem_nhds (ball_mem_nhds a hra) (ball_mem_nhds b hrb)), ra + C0 + rb, ?_⟩
    rintro ⟨u, v⟩ ⟨hu, hv⟩
    have h1 : OscillationBounded O ra u a := (OscillationBounded.of_mem_ball hO hba hu (mem_ball_self hra)).mono
      (by rw [← dist_eq_norm]; exact (mem_ball.1 hu).le)
    have h2 : OscillationBounded O rb b v := (OscillationBounded.of_mem_ball hO hbb (mem_ball_self hrb) hv).mono
      (by rw [← dist_eq_norm, dist_comm]; exact (mem_ball.1 hv).le)
    exact (h1.trans_add hC0).trans_add h2

end OscillationChainBound

open OscillationChainBound in
theorem oscillationLeDerivBound : OscillationLeDerivBound := by
  intro O K hO hKc hK hKO
  obtain ⟨C, hC⟩ := exists_forall_oscillationBounded_of_isCompact hO hKc hK hKO
  refine ⟨|C| + 1, by positivity, ?_⟩
  intro W _ _ f M hd hb x hx y hy
  have hM : 0 ≤ M := (norm_nonneg _).trans (hb x (hKO hx))
  exact (hC (x, y) ⟨hx, hy⟩).mono ((le_abs_self C).trans (by linarith)) W f M hM hd hb

instance instFactOscillationLeDerivBound : Fact OscillationLeDerivBound := ⟨oscillationLeDerivBound⟩

end MonopoleEquations
