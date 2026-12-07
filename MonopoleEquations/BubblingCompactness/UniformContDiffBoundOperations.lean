import MonopoleEquations.BubblingCompactness.GaugeFixingStatements
open scoped ContDiff Topology
open Filter Set
noncomputable section
namespace MonopoleEquations

namespace IteratedFDerivOnOpenSet
theorem natCast_le_top (j : ℕ) : (j : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top

variable {E W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem iteratedFDeriv_eq_iteratedFDerivWithin_of_isOpen {V : Set E} (hV : IsOpen V) {y : E} (hy : y ∈ V) (j : ℕ) (f : E → W) :
    iteratedFDeriv ℝ j f y = iteratedFDerivWithin ℝ j f V y :=
  (iteratedFDerivWithin_of_isOpen j hV hy).symm
end IteratedFDerivOnOpenSet

open IteratedFDerivOnOpenSet

section
variable {ι E W W' W'' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup W'] [NormedSpace ℝ W']
  [NormedAddCommGroup W''] [NormedSpace ℝ W''] {l : Filter ι} {V : ι → Set E} {k : ℕ}

theorem UniformContDiffBound.congr_eventuallyEqOn {f g : ι → E → W} (h : UniformContDiffBound l V k f)
    (he : ∀ᶠ n in l, EqOn (g n) (f n) (V n)) : UniformContDiffBound l V k g := by
  obtain ⟨C, hC⟩ := h
  refine ⟨C, ?_⟩
  filter_upwards [hC, he] with n hn hq
  obtain ⟨ho, hs, hb⟩ := hn
  refine ⟨ho, hs.congr hq, fun j hj y hy => ?_⟩
  have h1 : g n =ᶠ[𝓝 y] f n := Filter.eventually_of_mem (ho.mem_nhds hy) hq
  rw [(h1.iteratedFDeriv (𝕜 := ℝ) j).eq_of_nhds]
  exact hb j hj y hy

theorem UniformContDiffBound.mono {k' : ℕ} {V' : ι → Set E} {f : ι → E → W} (h : UniformContDiffBound l V k f) (hk : k' ≤ k)
    (hV : ∀ᶠ n in l, IsOpen (V' n) ∧ V' n ⊆ V n) : UniformContDiffBound l V' k' f := by
  obtain ⟨C, hC⟩ := h
  refine ⟨C, ?_⟩
  filter_upwards [hC, hV] with n hn hv
  obtain ⟨_, hs, hb⟩ := hn
  exact ⟨hv.1, hs.mono hv.2, fun j hj y hy => hb j (hj.trans hk) y (hv.2 hy)⟩

theorem UniformContDiffBound.add {f g : ι → E → W} (hf : UniformContDiffBound l V k f) (hg : UniformContDiffBound l V k g) :
    UniformContDiffBound l V k fun n x => f n x + g n x := by
  obtain ⟨C, hC⟩ := hf
  obtain ⟨D, hD⟩ := hg
  refine ⟨C + D, ?_⟩
  filter_upwards [hC, hD] with n hn hm
  obtain ⟨ho, hs, hb⟩ := hn
  obtain ⟨_, ht, hc⟩ := hm
  refine ⟨ho, hs.add ht, fun j hj y hy => ?_⟩
  have h1 : ContDiffAt ℝ j (f n) y :=
    (hs.contDiffAt (ho.mem_nhds hy)).of_le (natCast_le_top j)
  have h2 : ContDiffAt ℝ j (g n) y :=
    (ht.contDiffAt (ho.mem_nhds hy)).of_le (natCast_le_top j)
  have h3 := iteratedFDeriv_add_apply h1 h2
  have h4 : (fun x => f n x + g n x) = f n + g n := rfl
  rw [h4, h3]
  exact (norm_add_le _ _).trans (add_le_add (hb j hj y hy) (hc j hj y hy))

theorem UniformContDiffBound.continuousLinearMap_comp {f : ι → E → W} (L : W →L[ℝ] W') (hf : UniformContDiffBound l V k f) :
    UniformContDiffBound l V k fun n x => L (f n x) := by
  obtain ⟨C, hC⟩ := hf
  refine ⟨‖L‖ * C, ?_⟩
  filter_upwards [hC] with n hn
  obtain ⟨ho, hs, hb⟩ := hn
  refine ⟨ho, L.contDiff.comp_contDiffOn hs, fun j hj y hy => ?_⟩
  have h1 := L.norm_iteratedFDerivWithin_comp_left (hs y hy) ho.uniqueDiffOn hy (natCast_le_top j)
  rw [← iteratedFDeriv_eq_iteratedFDerivWithin_of_isOpen ho hy, ← iteratedFDeriv_eq_iteratedFDerivWithin_of_isOpen ho hy] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left (hb j hj y hy) (norm_nonneg _))

theorem UniformContDiffBound.bilinear (B : W →L[ℝ] W' →L[ℝ] W'') {f : ι → E → W} {g : ι → E → W'}
    (hf : UniformContDiffBound l V k f) (hg : UniformContDiffBound l V k g) : UniformContDiffBound l V k fun n x => B (f n x) (g n x) := by
  obtain ⟨C, hC⟩ := hf
  obtain ⟨D, hD⟩ := hg
  let T : ℕ → ℝ := fun j => ‖B‖ * ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * |C| * |D|
  have hT : ∀ j, 0 ≤ T j := fun j => mul_nonneg (norm_nonneg _) (Finset.sum_nonneg fun i _ => by positivity)
  refine ⟨∑ j ∈ Finset.range (k + 1), T j, ?_⟩
  filter_upwards [hC, hD] with n hn hm
  obtain ⟨ho, hs, hb⟩ := hn
  obtain ⟨_, ht, hc⟩ := hm
  refine ⟨ho, B.isBoundedBilinearMap.contDiff.comp_contDiffOn (hs.prodMk ht), fun j hj y hy => ?_⟩
  have h1 := B.norm_iteratedFDerivWithin_le_of_bilinear hs ht ho.uniqueDiffOn hy (natCast_le_top j)
  rw [← iteratedFDeriv_eq_iteratedFDerivWithin_of_isOpen ho hy] at h1
  refine h1.trans (le_trans ?_ (Finset.single_le_sum (f := T) (fun i _ => hT i)
    (Finset.mem_range.2 (Nat.lt_succ_of_le hj))))
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi => ?_) (norm_nonneg _)
  have hi' : i ≤ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  rw [← iteratedFDeriv_eq_iteratedFDerivWithin_of_isOpen ho hy, ← iteratedFDeriv_eq_iteratedFDerivWithin_of_isOpen ho hy]
  have a1 := (hb i (hi'.trans hj) y hy).trans (le_abs_self C)
  have a2 := (hc (j - i) ((Nat.sub_le _ _).trans hj) y hy).trans (le_abs_self D)
  have hch : (0 : ℝ) ≤ (j.choose i : ℝ) := by positivity
  calc _ ≤ (j.choose i : ℝ) * |C| * ‖iteratedFDeriv ℝ (j - i) (g n) y‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left a1 hch) (norm_nonneg _)
    _ ≤ _ := mul_le_mul_of_nonneg_left a2 (by positivity)

theorem UniformContDiffBound.prodMk {f : ι → E → W} {g : ι → E → W'} (hf : UniformContDiffBound l V k f) (hg : UniformContDiffBound l V k g) :
    UniformContDiffBound l V k fun n x => (f n x, g n x) :=
  (UniformContDiffBound.add (hf.continuousLinearMap_comp (ContinuousLinearMap.inl ℝ W W')) (hg.continuousLinearMap_comp (ContinuousLinearMap.inr ℝ W W'))).congr_eventuallyEqOn
    (.of_forall fun n x _ => by simp)

theorem UniformContDiffBound.succ_iff {f : ι → E → W} :
    UniformContDiffBound l V (k + 1) f ↔ UniformContDiffBound l V 0 f ∧ UniformContDiffBound l V k fun n => fderiv ℝ (f n) := by
  constructor
  · rintro ⟨C, hC⟩
    refine ⟨⟨C, ?_⟩, ⟨C, ?_⟩⟩
    · filter_upwards [hC] with n hn
      exact ⟨hn.1, hn.2.1, fun j hj => hn.2.2 j (by omega)⟩
    · filter_upwards [hC] with n hn
      obtain ⟨ho, hs, hb⟩ := hn
      refine ⟨ho, hs.fderiv_of_isOpen ho (by simp), fun j hj y hy => ?_⟩
      rw [norm_iteratedFDeriv_fderiv]
      exact hb (j + 1) (by omega) y hy
  · rintro ⟨⟨C, hC⟩, ⟨D, hD⟩⟩
    refine ⟨max C D, ?_⟩
    filter_upwards [hC, hD] with n hn hm
    obtain ⟨ho, hs, hb⟩ := hn
    refine ⟨ho, hs, fun j hj y hy => ?_⟩
    cases j with
    | zero => exact (hb 0 le_rfl y hy).trans (le_max_left _ _)
    | succ j =>
      rw [← norm_iteratedFDeriv_fderiv]
      exact (hm.2.2 j (by omega) y hy).trans (le_max_right _ _)

theorem UniformContDiffBound.sum {κ : Type} (S : Finset κ) {f : κ → ι → E → W} (hV : ∀ᶠ n in l, IsOpen (V n))
    (h : ∀ a ∈ S, UniformContDiffBound l V k (f a)) : UniformContDiffBound l V k fun n x => ∑ a ∈ S, f a n x := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨0, hV.mono fun n ho => ⟨ho, ?_, fun j _ y _ => ?_⟩⟩
    · simpa using contDiffOn_const
    · simp
  | insert a S ha ih =>
    refine (UniformContDiffBound.add (h a (Finset.mem_insert_self a S))
      (ih fun b hb => h b (Finset.mem_insert_of_mem hb))).congr_eventuallyEqOn (.of_forall fun n x _ => ?_)
    simp [Finset.sum_insert ha]

theorem UniformContDiffBound.forall_piLp_apply_iff {κ : Type} [Fintype κ] {f : ι → E → PiLp 2 fun _ : κ => W}
    (hV : ∀ᶠ n in l, IsOpen (V n)) :
    (∀ a, UniformContDiffBound l V k fun n x => f n x a) ↔ UniformContDiffBound l V k f := by
  classical
  constructor
  · intro h
    let L : κ → (W →L[ℝ] PiLp 2 fun _ : κ => W) := fun a =>
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : κ => W)).symm.toContinuousLinearMap ∘L
        ContinuousLinearMap.single ℝ (fun _ : κ => W) a
    refine (UniformContDiffBound.sum Finset.univ (f := fun a n x => L a (f n x a)) hV
      fun a _ => (h a).continuousLinearMap_comp (L a)).congr_eventuallyEqOn (.of_forall fun n x _ => ?_)
    ext b
    simp [L, Pi.single_apply]
  · intro h a
    exact h.continuousLinearMap_comp (PiLp.proj 2 (fun _ : κ => W) a)
end

theorem uniformContDiffBoundClosure_holds : UniformContDiffBoundClosure := by
  intro ι E W W' W'' _ _ _ _ _ _ _ _ l V
  exact ⟨fun k f g h he => h.congr_eventuallyEqOn he, fun k k' V' f h hk hV => h.mono hk hV,
    fun k f g hf hg => hf.add hg, fun k L f hf => hf.continuousLinearMap_comp L,
    fun k B f g hf hg => UniformContDiffBound.bilinear B hf hg, fun k f g hf hg => hf.prodMk hg,
    fun k f => UniformContDiffBound.succ_iff, fun k κ S f hV h => UniformContDiffBound.sum S hV h,
    fun k κ _ f hV => UniformContDiffBound.forall_piLp_apply_iff hV⟩

instance instFactUniformContDiffBoundClosure : Fact UniformContDiffBoundClosure := ⟨uniformContDiffBoundClosure_holds⟩

end MonopoleEquations
