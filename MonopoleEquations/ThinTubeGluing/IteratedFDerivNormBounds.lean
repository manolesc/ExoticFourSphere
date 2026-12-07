import Mathlib
open scoped ContDiff Topology
open Set Filter Metric
noncomputable section
namespace MonopoleEquations
namespace FrameJetLinearization

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

def IteratedFDerivNormLe {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    (f : A → B) (x : A) (k : ℕ) (C : ℝ) : Prop := ∀ j ≤ k, ‖iteratedFDeriv ℝ j f x‖ ≤ C

theorem natCast_le_infty (j : ℕ) : ((j : ℕ∞ω) ≤ ∞) := by exact_mod_cast le_top

theorem IteratedFDerivNormLe.mono {f : E → F} {x : E} {k k' : ℕ} {C C' : ℝ} (h : IteratedFDerivNormLe f x k C) (hk : k' ≤ k) (hC : C ≤ C') :
    IteratedFDerivNormLe f x k' C' := fun j hj => (h j (hj.trans hk)).trans hC

theorem IteratedFDerivNormLe.nonneg {f : E → F} {x : E} {k : ℕ} {C : ℝ} (h : IteratedFDerivNormLe f x k C) : 0 ≤ C :=
  (norm_nonneg _).trans (h 0 (Nat.zero_le _))

theorem iteratedFDerivNormLe_continuousLinearMap_comp (L : F →L[ℝ] G) {f : E → F} {x : E} {k : ℕ} {C : ℝ} (hf : ContDiffAt ℝ ∞ f x)
    (h : IteratedFDerivNormLe f x k C) : IteratedFDerivNormLe (fun y => L (f y)) x k (‖L‖ * C) := fun j hj =>
  (L.norm_iteratedFDeriv_comp_left (n := j) hf (natCast_le_infty j)).trans
    (mul_le_mul_of_nonneg_left (h j hj) (norm_nonneg _))

theorem iteratedFDerivNormLe_add {f g : E → F} {x : E} {k : ℕ} {A B : ℝ} (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x)
    (h1 : IteratedFDerivNormLe f x k A) (h2 : IteratedFDerivNormLe g x k B) : IteratedFDerivNormLe (fun y => f y + g y) x k (A + B) := by
  intro j hj
  have := iteratedFDeriv_add_apply (i := j) (hf.of_le (natCast_le_infty j)) (hg.of_le (natCast_le_infty j))
  rw [show (fun y => f y + g y) = f + g from rfl, this]
  exact (norm_add_le _ _).trans (add_le_add (h1 j hj) (h2 j hj))

theorem iteratedFDerivNormLe_congr {f g : E → F} {x : E} {k : ℕ} {C : ℝ} (h : f =ᶠ[𝓝 x] g) (hf : IteratedFDerivNormLe f x k C) : IteratedFDerivNormLe g x k C := by
  intro j hj
  rw [← (h.iteratedFDeriv ℝ j).eq_of_nhds]
  exact hf j hj

theorem iteratedFDerivNormLe_fderiv {f : E → F} {x : E} {k : ℕ} {C : ℝ} (h : IteratedFDerivNormLe f x (k + 1) C) : IteratedFDerivNormLe (fderiv ℝ f) x k C := by
  intro j hj
  rw [norm_iteratedFDeriv_fderiv]
  exact h (j + 1) (by omega)

theorem iteratedFDerivNormLe_bilinear (β : F →L[ℝ] G →L[ℝ] E) {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {f : D → F} {g : D → G} {U : Set D} {x : D} {k : ℕ} {A B : ℝ} (hU : IsOpen U) (hx : x ∈ U)
    (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U) (h1 : IteratedFDerivNormLe f x k A) (h2 : IteratedFDerivNormLe g x k B) :
    IteratedFDerivNormLe (fun y => β (f y) (g y)) x k (‖β‖ * 2 ^ k * A * B) := by
  intro j hj
  have hA := h1.nonneg
  have hB := h2.nonneg
  have key := β.norm_iteratedFDerivWithin_le_of_bilinear hf hg hU.uniqueDiffOn hx (n := j) (natCast_le_infty j)
  rw [iteratedFDerivWithin_of_isOpen j hU hx] at key
  refine key.trans ?_
  have hs : ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * ‖iteratedFDerivWithin ℝ i f U x‖ *
      ‖iteratedFDerivWithin ℝ (j - i) g U x‖ ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * A * B := by
    apply Finset.sum_le_sum
    intro i hi
    have hi' : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [iteratedFDerivWithin_of_isOpen i hU hx, iteratedFDerivWithin_of_isOpen (j - i) hU hx]
    have := h1 i (hi'.trans hj)
    have := h2 (j - i) ((Nat.sub_le j i).trans hj)
    gcongr
  have h2j : ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * A * B = 2 ^ j * A * B := by
    rw [← Finset.sum_mul, ← Finset.sum_mul]
    congr 2
    exact_mod_cast Nat.sum_range_choose j
  have : (2 : ℝ) ^ j ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hj
  calc ‖β‖ * ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * ‖iteratedFDerivWithin ℝ i f U x‖ *
        ‖iteratedFDerivWithin ℝ (j - i) g U x‖ ≤ ‖β‖ * (2 ^ j * A * B) := by
          rw [← h2j]; exact mul_le_mul_of_nonneg_left hs (norm_nonneg _)
    _ ≤ ‖β‖ * 2 ^ k * A * B := by
          have : 2 ^ j * A * B ≤ 2 ^ k * A * B := by gcongr
          nlinarith [norm_nonneg β]

theorem iteratedFDerivNormLe_comp {g : F → G} {f : E → F} {U : Set E} {O : Set F} {x : E} {k : ℕ} {C D : ℝ}
    (hO : IsOpen O) (hU : IsOpen U) (hx : x ∈ U) (hg : ContDiffOn ℝ ∞ g O) (hf : ContDiffOn ℝ ∞ f U)
    (hm : MapsTo f U O) (hC : IteratedFDerivNormLe g (f x) k C) (hD1 : 1 ≤ D) (hD : IteratedFDerivNormLe f x k D) :
    IteratedFDerivNormLe (fun y => g (f y)) x k (k.factorial * C * D ^ k) := by
  intro j hj
  have hC0 := hC.nonneg
  have key := norm_iteratedFDerivWithin_comp_le (n := j) hg hf (natCast_le_infty j) hO.uniqueDiffOn hU.uniqueDiffOn
    hm hx (C := C) (D := D) (fun i hi => by
      rw [iteratedFDerivWithin_of_isOpen i hO (hm hx)]; exact hC i (hi.trans hj))
    (fun i hi1 hi => by
      rw [iteratedFDerivWithin_of_isOpen i hU hx]
      exact (hD i (hi.trans hj)).trans (le_self_pow₀ hD1 (by omega)))
  rw [iteratedFDerivWithin_of_isOpen j hU hx] at key
  refine key.trans ?_
  have h1 : (j.factorial : ℝ) ≤ k.factorial := by exact_mod_cast Nat.factorial_le hj
  have h2 : D ^ j ≤ D ^ k := pow_le_pow_right₀ hD1 hj
  have h3 : 0 ≤ D ^ j := by positivity
  calc (j.factorial : ℝ) * C * D ^ j ≤ k.factorial * C * D ^ j := by gcongr
    _ ≤ k.factorial * C * D ^ k := by gcongr

end FrameJetLinearization
end MonopoleEquations
