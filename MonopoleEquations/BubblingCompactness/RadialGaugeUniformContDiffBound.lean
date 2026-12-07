import MonopoleEquations.BubblingCompactness.RadialFieldStrengthDerivative
open scoped ContDiff Topology RealInnerProductSpace
open Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace RadialGaugeUniformBounds

section
variable [Fact UniformContDiffBoundClosure] {ι E W W' W'' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup W'] [NormedSpace ℝ W']
  [NormedAddCommGroup W''] [NormedSpace ℝ W''] {l : Filter ι} {V : ι → Set E}

theorem uniformContDiffBound_congr {k : ℕ} {f g : ι → E → W} (hf : UniformContDiffBound l V k f) (h : ∀ᶠ n in l, EqOn (g n) (f n) (V n)) :
    UniformContDiffBound l V k g := ((Fact.out : UniformContDiffBoundClosure) ι E W W W l V).1 k f g hf h

theorem uniformContDiffBound_continuousLinearMap_comp {k : ℕ} (L : W →L[ℝ] W') {f : ι → E → W} (hf : UniformContDiffBound l V k f) :
    UniformContDiffBound l V k fun n x => L (f n x) := ((Fact.out : UniformContDiffBoundClosure) ι E W W' W l V).2.2.2.1 k L f hf

theorem uniformContDiffBound_bilinear {k : ℕ} (B : W →L[ℝ] W' →L[ℝ] W'') {f : ι → E → W} {g : ι → E → W'}
    (hf : UniformContDiffBound l V k f) (hg : UniformContDiffBound l V k g) : UniformContDiffBound l V k fun n x => B (f n x) (g n x) :=
  ((Fact.out : UniformContDiffBoundClosure) ι E W W' W'' l V).2.2.2.2.1 k B f g hf hg

theorem uniformContDiffBound_succ_iff {k : ℕ} {f : ι → E → W} :
    UniformContDiffBound l V (k + 1) f ↔ UniformContDiffBound l V 0 f ∧ UniformContDiffBound l V k fun n => fderiv ℝ (f n) :=
  ((Fact.out : UniformContDiffBoundClosure) ι E W W W l V).2.2.2.2.2.2.1 k f

theorem uniformContDiffBound_finset_sum {k : ℕ} {κ : Type} (S : Finset κ) {f : κ → ι → E → W} (hV : ∀ᶠ n in l, IsOpen (V n))
    (hf : ∀ a ∈ S, UniformContDiffBound l V k (f a)) : UniformContDiffBound l V k fun n x => ∑ a ∈ S, f a n x :=
  ((Fact.out : UniformContDiffBoundClosure) ι E W W W l V).2.2.2.2.2.2.2.1 k κ S f hV hf

theorem uniformContDiffBound_piLp_iff {k : ℕ} {κ : Type} [Fintype κ] {f : ι → E → PiLp 2 fun _ : κ => W}
    (hV : ∀ᶠ n in l, IsOpen (V n)) : (∀ a, UniformContDiffBound l V k fun n x => f n x a) ↔ UniformContDiffBound l V k f :=
  ((Fact.out : UniformContDiffBoundClosure) ι E W W W l V).2.2.2.2.2.2.2.2 k κ f hV

theorem uniformContDiffBound_smul {k : ℕ} {c : ι → E → ℝ} {f : ι → E → W} (hc : UniformContDiffBound l V k c) (hf : UniformContDiffBound l V k f) :
    UniformContDiffBound l V k fun n x => c n x • f n x :=
  uniformContDiffBound_bilinear (ContinuousLinearMap.lsmul ℝ ℝ) hc hf
end

theorem uniformContDiffBound_const {ι E W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {l : Filter ι} {V : ι → Set E} (k : ℕ) (v : W)
    (hV : ∀ᶠ n in l, IsOpen (V n)) : UniformContDiffBound l V k fun _ _ => v := by
  refine ⟨‖v‖, ?_⟩
  filter_upwards [hV] with n hn
  refine ⟨hn, contDiffOn_const, fun j _ y _ => ?_⟩
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp
  · rw [iteratedFDeriv_const_of_ne hj.ne']; simp

theorem uniformContDiffBound_sub_center [Fact UniformContDiffBoundClosure] {ι : Type} {l : Filter ι} {U : ι → Set RealFourSpace} {q : ι → RealFourSpace} {R : ℝ}
    (hU : ∀ᶠ n in l, IsOpen (U n) ∧ U n ⊆ ball (q n) R) (k : ℕ) :
    UniformContDiffBound l U k fun n (x : RealFourSpace) => x - q n := by
  have h0 : UniformContDiffBound l U 0 fun n (x : RealFourSpace) => x - q n := by
    refine ⟨R, ?_⟩
    filter_upwards [hU] with n hn
    refine ⟨hn.1, contDiffOn_id.sub contDiffOn_const, fun j hj y hy => ?_⟩
    obtain rfl : j = 0 := by omega
    rw [norm_iteratedFDeriv_zero, ← dist_eq_norm]
    exact (mem_ball.mp (hn.2 hy)).le
  cases k with
  | zero => exact h0
  | succ k =>
    refine uniformContDiffBound_succ_iff.mpr ⟨h0, ?_⟩
    refine uniformContDiffBound_congr (uniformContDiffBound_const k (ContinuousLinearMap.id ℝ RealFourSpace) (hU.mono fun _ h => h.1)) ?_
    exact Eventually.of_forall fun n x _ => by
      simp only
      rw [fderiv_sub_const, fderiv_id']

end RadialGaugeUniformBounds
end MonopoleEquations
