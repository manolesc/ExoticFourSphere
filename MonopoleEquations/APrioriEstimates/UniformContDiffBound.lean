import MonopoleEquations.BubblingCompactness.GaugeFixingStatements
open scoped ContDiff Topology
open Metric Filter Set
noncomputable section
namespace MonopoleEquations.UniformDerivativeBounds

section
variable {ι E F W W' W'' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup W'] [NormedSpace ℝ W']
  [NormedAddCommGroup W''] [NormedSpace ℝ W'']

theorem natCast_le_top (j : ℕ) : (j : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top

theorem uniformContDiffBound_comp_continuousLinearMap {l : Filter ι} {O : ι → Set F} {V : ι → Set E} {k : ℕ} {φ : ι → F → W}
    (L : E →L[ℝ] F) (hφ : UniformContDiffBound l O k φ) (hV : ∀ᶠ n in l, IsOpen (V n) ∧ MapsTo L (V n) (O n)) :
    UniformContDiffBound l V k (fun n x => φ n (L x)) := by
  obtain ⟨C, hC⟩ := hφ
  refine ⟨C * max 1 ‖L‖ ^ k, ?_⟩
  filter_upwards [hC, hV] with n ⟨hO, hs, hb⟩ ⟨hVo, hm⟩
  refine ⟨hVo, hs.comp L.contDiff.contDiffOn hm, ?_⟩
  intro j hj y hy
  have hpre : IsOpen (L ⁻¹' O n) := hO.preimage L.continuous
  have hyo : y ∈ L ⁻¹' O n := hm hy
  have e1 : iteratedFDeriv ℝ j (fun x => φ n (L x)) y =
      iteratedFDerivWithin ℝ j (φ n ∘ L) (L ⁻¹' O n) y :=
    (iteratedFDerivWithin_of_isOpen j hpre hyo).symm
  rw [e1, L.iteratedFDerivWithin_comp_right hs hO.uniqueDiffOn hpre.uniqueDiffOn hyo (natCast_le_top j)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hb' := hb j hj (L y) hyo
  have e2 : iteratedFDerivWithin ℝ j (φ n) (O n) (L y) = iteratedFDeriv ℝ j (φ n) (L y) :=
    iteratedFDerivWithin_of_isOpen j hO hyo
  rw [e2]
  have h1 : ‖L‖ ^ j ≤ max 1 ‖L‖ ^ k :=
    (pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) j).trans
      (pow_le_pow_right₀ (le_max_left _ _) hj)
  calc _ ≤ C * ‖L‖ ^ j := mul_le_mul_of_nonneg_right hb' (by positivity)
    _ ≤ C * max 1 ‖L‖ ^ k := mul_le_mul_of_nonneg_left h1 (le_trans (norm_nonneg _) hb')

theorem uniformContDiffBound_const_of_hasCompactSupport {l : Filter ι} (k : ℕ) (h : F → W) (hh : ContDiff ℝ ∞ h) (hc : HasCompactSupport h) :
    UniformContDiffBound l (fun _ => (univ : Set F)) k (fun _ => h) := by
  have : ∀ j, ∃ C, ∀ x, ‖iteratedFDeriv ℝ j h x‖ ≤ C := fun j =>
    (hh.continuous_iteratedFDeriv (natCast_le_top j)).bounded_above_of_compact_support
      (hc.iteratedFDeriv j)
  choose C hC using this
  refine ⟨∑ j ∈ Finset.range (k + 1), |C j|, Filter.Eventually.of_forall fun _ =>
    ⟨isOpen_univ, hh.contDiffOn, fun j hj y _ => ?_⟩⟩
  exact (hC j y).trans ((le_abs_self _).trans (Finset.single_le_sum (f := fun j => |C j|)
    (fun _ _ => abs_nonneg _) (Finset.mem_range.2 (by omega))))

theorem uniformContDiffBound_const {l : Filter ι} {V : ι → Set E} (k : ℕ) (c : W) (hV : ∀ᶠ n in l, IsOpen (V n)) :
    UniformContDiffBound l V k (fun _ _ => c) := by
  refine ⟨‖c‖, ?_⟩
  filter_upwards [hV] with n hn
  refine ⟨hn, contDiffOn_const, fun j _ y _ => ?_⟩
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [norm_iteratedFDeriv_zero]
  · rw [iteratedFDeriv_const_of_ne (by omega)]; simp

theorem isOpen_of_uniformContDiffBound {l : Filter ι} {V : ι → Set E} {k : ℕ} {f : ι → E → W} (h : UniformContDiffBound l V k f) :
    ∀ᶠ n in l, IsOpen (V n) := by
  obtain ⟨C, hC⟩ := h; filter_upwards [hC] with n hn using hn.1

theorem contDiffOn_of_uniformContDiffBound {l : Filter ι} {V : ι → Set E} {k : ℕ} {f : ι → E → W} (h : UniformContDiffBound l V k f) :
    ∀ᶠ n in l, ContDiffOn ℝ ∞ (f n) (V n) := by
  obtain ⟨C, hC⟩ := h; filter_upwards [hC] with n hn using hn.2.1

theorem exists_norm_iteratedFDeriv_le_of_uniformContDiffBound {l : Filter ι} {V : ι → Set E} {k : ℕ} {f : ι → E → W} (h : UniformContDiffBound l V k f) :
    ∃ C, ∀ᶠ n in l, ∀ j ≤ k, ∀ y ∈ V n, ‖iteratedFDeriv ℝ j (f n) y‖ ≤ C := by
  obtain ⟨C, hC⟩ := h; exact ⟨C, by filter_upwards [hC] with n hn using hn.2.2⟩

variable [Fact UniformContDiffBoundClosure]

theorem uniformContDiffBound_congr {l : Filter ι} {V : ι → Set E} {k : ℕ} {f g : ι → E → W} (hf : UniformContDiffBound l V k f)
    (h : ∀ᶠ n in l, EqOn (g n) (f n) (V n)) : UniformContDiffBound l V k g :=
  ((Fact.out : UniformContDiffBoundClosure) ι E W W W l V).1 k f g hf h

theorem uniformContDiffBound_mono {l : Filter ι} {V : ι → Set E} {k k' : ℕ} {f : ι → E → W} (hf : UniformContDiffBound l V k f)
    (h : k' ≤ k) : UniformContDiffBound l V k' f :=
  ((Fact.out : UniformContDiffBoundClosure) ι E W W W l V).2.1 k k' V f hf h
    (by filter_upwards [isOpen_of_uniformContDiffBound hf] with n hn using ⟨hn, subset_rfl⟩)

theorem uniformContDiffBound_add {l : Filter ι} {V : ι → Set E} {k : ℕ} {f g : ι → E → W} (hf : UniformContDiffBound l V k f)
    (hg : UniformContDiffBound l V k g) : UniformContDiffBound l V k (fun n x => f n x + g n x) :=
  ((Fact.out : UniformContDiffBoundClosure) ι E W W W l V).2.2.1 k f g hf hg

theorem uniformContDiffBound_continuousLinearMap_comp {l : Filter ι} {V : ι → Set E} {k : ℕ} (L : W →L[ℝ] W') {f : ι → E → W}
    (hf : UniformContDiffBound l V k f) : UniformContDiffBound l V k (fun n x => L (f n x)) :=
  ((Fact.out : UniformContDiffBoundClosure) ι E W W' W l V).2.2.2.1 k L f hf

theorem uniformContDiffBound_bilinear {l : Filter ι} {V : ι → Set E} {k : ℕ} (B : W →L[ℝ] W' →L[ℝ] W'') {f : ι → E → W}
    {g : ι → E → W'} (hf : UniformContDiffBound l V k f) (hg : UniformContDiffBound l V k g) : UniformContDiffBound l V k (fun n x => B (f n x) (g n x)) :=
  ((Fact.out : UniformContDiffBoundClosure) ι E W W' W'' l V).2.2.2.2.1 k B f g hf hg

theorem uniformContDiffBound_succ_iff {l : Filter ι} {V : ι → Set E} {k : ℕ} {f : ι → E → W} :
    UniformContDiffBound l V (k + 1) f ↔ UniformContDiffBound l V 0 f ∧ UniformContDiffBound l V k fun n => fderiv ℝ (f n) :=
  ((Fact.out : UniformContDiffBoundClosure) ι E W W W l V).2.2.2.2.2.2.1 k f

theorem uniformContDiffBound_sum {l : Filter ι} {V : ι → Set E} {k : ℕ} {κ : Type} (S : Finset κ) {f : κ → ι → E → W}
    (hV : ∀ᶠ n in l, IsOpen (V n)) (h : ∀ a ∈ S, UniformContDiffBound l V k (f a)) :
    UniformContDiffBound l V k (fun n x => ∑ a ∈ S, f a n x) :=
  ((Fact.out : UniformContDiffBoundClosure) ι E W W W l V).2.2.2.2.2.2.2.1 k κ S f hV h

theorem uniformContDiffBound_piLp_iff {l : Filter ι} {V : ι → Set E} {k : ℕ} {κ : Type} [Fintype κ]
    {f : ι → E → PiLp 2 fun _ : κ => W} (hV : ∀ᶠ n in l, IsOpen (V n)) :
    (∀ a, UniformContDiffBound l V k fun n x => f n x a) ↔ UniformContDiffBound l V k f :=
  ((Fact.out : UniformContDiffBoundClosure) ι E W W W l V).2.2.2.2.2.2.2.2 k κ f hV

theorem uniformContDiffBound_smul {l : Filter ι} {V : ι → Set E} {k : ℕ} {f : ι → E → ℝ} {g : ι → E → W}
    (hf : UniformContDiffBound l V k f) (hg : UniformContDiffBound l V k g) : UniformContDiffBound l V k (fun n x => f n x • g n x) :=
  uniformContDiffBound_bilinear (ContinuousLinearMap.lsmul ℝ ℝ) hf hg

theorem uniformContDiffBound_sub {l : Filter ι} {V : ι → Set E} {k : ℕ} {f g : ι → E → W} (hf : UniformContDiffBound l V k f)
    (hg : UniformContDiffBound l V k g) : UniformContDiffBound l V k (fun n x => f n x - g n x) := by
  have := uniformContDiffBound_add hf (uniformContDiffBound_continuousLinearMap_comp (-ContinuousLinearMap.id ℝ W) hg)
  simpa [sub_eq_add_neg] using this

theorem uniformContDiffBound_mul {l : Filter ι} {V : ι → Set E} {k : ℕ} {f g : ι → E → ℝ}
    (hf : UniformContDiffBound l V k f) (hg : UniformContDiffBound l V k g) : UniformContDiffBound l V k (fun n x => f n x * g n x) :=
  uniformContDiffBound_smul hf hg

theorem uniformContDiffBound_fderiv_apply {l : Filter ι} {V : ι → Set E} {k : ℕ} {f : ι → E → W} {v : ι → E → E}
    (hf : UniformContDiffBound l V (k + 1) f) (hv : UniformContDiffBound l V k v) : UniformContDiffBound l V k (fun n x => fderiv ℝ (f n) x (v n x)) :=
  uniformContDiffBound_bilinear (ContinuousLinearMap.id ℝ (E →L[ℝ] W)) (uniformContDiffBound_succ_iff.1 hf).2 hv

end
end MonopoleEquations.UniformDerivativeBounds
