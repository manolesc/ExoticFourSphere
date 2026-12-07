import MonopoleEquations.CuspNeckDensities.PeriodicCollarStretch
open scoped ContDiff Topology Real
open Set Filter
noncomputable section
namespace MonopoleEquations.CollarStretch
open MonopoleEquations.SurfaceDegenerationHypotheses

variable {s₀ P₀ : ℝ}

lemma smoothTransition_affine_eq_zero_of_le (hs : 0 < s₀) {w : ℝ} (hw : w ≤ -(s₀ / 48)) :
    Real.smoothTransition ((48 * w / s₀ + 1) / 2) = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  have : 48 * w / s₀ ≤ -1 := by rw [div_le_iff₀ hs]; linarith
  linarith

lemma smoothTransition_affine_eq_one_of_le (hs : 0 < s₀) {w : ℝ} (hw : s₀ / 48 ≤ w) :
    Real.smoothTransition ((48 * w / s₀ + 1) / 2) = 1 := by
  apply Real.smoothTransition.one_of_one_le
  have : 1 ≤ 48 * w / s₀ := by rw [le_div_iff₀ hs]; linarith
  linarith

lemma quasiPeriodicStep_eq_of_abs_sub_le (hs : 0 < s₀) (hP : s₀ ≤ P₀) (j : ℤ) {u : ℝ} (h : |u - j * P₀| ≤ P₀ / 2) :
    quasiPeriodicStep s₀ P₀ u = j + Real.smoothTransition ((48 * (u - j * P₀) / s₀ + 1) / 2) := by
  have hP0 : 0 < P₀ := by linarith
  rcases abs_le.1 h with ⟨h1, h2⟩
  simp only [quasiPeriodicStep, centeredRemainder, BubbleGluing.smoothStep]
  rcases h2.lt_or_eq with h2 | h2
  · rw [round_div_eq_of_le_of_lt hP0 (j := j) (by linarith) (by linarith), mul_comm P₀ (j : ℝ)]
  · rw [round_div_eq_of_le_of_lt hP0 (j := j + 1) (by push_cast; linarith) (by push_cast; linarith),
      smoothTransition_affine_eq_zero_of_le hs (show u - P₀ * ((j + 1 : ℤ) : ℝ) ≤ -(s₀ / 48) by push_cast; linarith),
      smoothTransition_affine_eq_one_of_le hs (show s₀ / 48 ≤ u - j * P₀ by linarith)]
    push_cast; ring

lemma quasiPeriodicStep_eq_add_one_of_le_of_le (hs : 0 < s₀) (hP : s₀ ≤ P₀) (j : ℤ) {u : ℝ} (h1 : j * P₀ + s₀ / 48 ≤ u)
    (h2 : u ≤ (j + 1) * P₀ - s₀ / 48) : quasiPeriodicStep s₀ P₀ u = j + 1 := by
  rcases le_or_gt (u - j * P₀) (P₀ / 2) with h | h
  · rw [quasiPeriodicStep_eq_of_abs_sub_le hs hP j (abs_le.2 ⟨by linarith, h⟩), smoothTransition_affine_eq_one_of_le hs (by linarith)]
  · rw [quasiPeriodicStep_eq_of_abs_sub_le hs hP (j + 1) (abs_le.2 ⟨by push_cast; linarith, by push_cast; linarith⟩),
      smoothTransition_affine_eq_zero_of_le hs (by push_cast; linarith)]
    push_cast; ring

lemma contDiff_quasiPeriodicStep (hs : 0 < s₀) (hP : s₀ < P₀) : ContDiff ℝ ∞ (quasiPeriodicStep s₀ P₀) := by
  have hP0 : 0 < P₀ := by linarith
  rw [contDiff_iff_contDiffAt]
  intro u
  obtain ⟨j, hj | ⟨h1, h2⟩⟩ := exists_int_abs_sub_mul_lt_or_mem_Ioo hP0 (m := s₀ / 48) (by linarith) u
  · have e : quasiPeriodicStep s₀ P₀ =ᶠ[𝓝 u]
        (fun u => j + Real.smoothTransition ((48 * (u - j * P₀) / s₀ + 1) / 2)) := by
      filter_upwards [(isOpen_lt ((continuous_id.sub continuous_const).abs) continuous_const).mem_nhds hj]
        with r hr
      exact quasiPeriodicStep_eq_of_abs_sub_le hs hP.le j hr.le
    refine ContDiffAt.congr_of_eventuallyEq ?_ e
    exact (contDiff_const.add (Real.smoothTransition.contDiff.comp (by fun_prop))).contDiffAt
  · have e : quasiPeriodicStep s₀ P₀ =ᶠ[𝓝 u] (fun _ => (j : ℝ) + 1) := by
      filter_upwards [(isOpen_lt continuous_const continuous_id).mem_nhds h1,
        (isOpen_lt continuous_id continuous_const).mem_nhds h2] with r hr1 hr2
      exact quasiPeriodicStep_eq_add_one_of_le_of_le hs hP.le j hr1.le hr2.le
    exact ContDiffAt.congr_of_eventuallyEq contDiffAt_const e

lemma quasiPeriodicStep_add_int_mul (hs : 0 < s₀) (hP : s₀ ≤ P₀) (u : ℝ) (j : ℤ) : quasiPeriodicStep s₀ P₀ (u + j * P₀) = quasiPeriodicStep s₀ P₀ u + j := by
  have hP0 : 0 < P₀ := by linarith
  have h := abs_sub_round_div_mul_le hP0 u
  set k := round (u / P₀)
  rw [quasiPeriodicStep_eq_of_abs_sub_le hs hP k h, quasiPeriodicStep_eq_of_abs_sub_le hs hP (k + j) (by push_cast; convert h using 2; ring),
    show u + j * P₀ - ((k + j : ℤ) : ℝ) * P₀ = u - k * P₀ by push_cast; ring]
  push_cast; ring

lemma quasiPeriodicStep_neg (hs : 0 < s₀) (hP : s₀ ≤ P₀) (u : ℝ) : quasiPeriodicStep s₀ P₀ (-u) = 1 - quasiPeriodicStep s₀ P₀ u := by
  have hP0 : 0 < P₀ := by linarith
  have h := abs_sub_round_div_mul_le hP0 u
  set k := round (u / P₀)
  rw [quasiPeriodicStep_eq_of_abs_sub_le hs hP k h, quasiPeriodicStep_eq_of_abs_sub_le hs hP (-k) (by push_cast; rw [← abs_neg]; convert h using 2; ring),
    show (48 * (-u - ((-k : ℤ) : ℝ) * P₀) / s₀ + 1) / 2 = 1 - (48 * (u - k * P₀) / s₀ + 1) / 2 by
      push_cast; ring, smoothTransition_one_sub]
  push_cast; ring

lemma quasiPeriodicStep_eq_of_abs_le (hs : 0 < s₀) (hP : s₀ ≤ P₀) {u : ℝ} (h : |u| ≤ P₀ / 2) :
    quasiPeriodicStep s₀ P₀ u = Real.smoothTransition ((48 * u / s₀ + 1) / 2) := by
  rw [quasiPeriodicStep_eq_of_abs_sub_le hs hP 0 (by simpa using h)]
  simp

lemma surjective_of_add_int_mul_eq {f : ℝ → ℝ} (hf : Continuous f) {P c : ℝ} (hc : 0 < c)
    (hper : ∀ u (j : ℤ), f (u + j * P) = f u + j * c) : Function.Surjective f := by
  intro y
  obtain ⟨n, hn⟩ := exists_nat_gt ((|y| + |f 0|) / c)
  have h1 := hper 0 n
  have h2 := hper 0 (-n)
  push_cast at h1 h2
  rw [zero_add] at h1 h2
  have hn' : |y| + |f 0| < n * c := by rwa [div_lt_iff₀ hc] at hn
  have hy : y ∈ Icc (f (-(n : ℝ) * P)) (f ((n : ℝ) * P)) :=
    ⟨by rw [h2]; linarith [le_abs_self (f 0), neg_abs_le y], by
      rw [h1]; linarith [neg_abs_le (f 0), le_abs_self y]⟩
  exact intermediate_value_univ _ _ hf hy

lemma isSmoothDiffeoFamily_of_deriv_pos_of_surjective [hMI : Fact ExistsSmoothParametricInverse] (F : ℝ × ℝ → ℝ → ℝ) (W : Set (ℝ × ℝ)) (hW : IsOpen W)
    (hF : ContDiff ℝ ∞ (fun q : (ℝ × ℝ) × ℝ => F q.1 q.2))
    (hd : ∀ p ∈ W, ∀ x, 0 < deriv (F p) x) (hs : ∀ p ∈ W, Function.Surjective (F p)) :
    IsSmoothDiffeoFamily W F := by
  classical
  have hinj : ∀ p ∈ W, Function.Injective (F p) := fun p hp =>
    (strictMono_of_deriv_pos (hd p hp)).injective
  refine ⟨fun p => Function.invFun (F p), hF.contDiffOn, ?_,
    fun p hp x => Function.leftInverse_invFun (hinj p hp) x, fun p hp y => Function.invFun_eq (hs p hp y)⟩
  intro q hq
  have hq1 : q.1 ∈ W := hq.1
  obtain ⟨N, hN⟩ : ∃ N : ℕ, |Function.invFun (F q.1) q.2| < N := exists_nat_gt _
  obtain ⟨g, hO, hg, hgl⟩ := hMI.out W (fun _ => -(N : ℝ)) (fun _ => (N : ℝ))
    (fun q => F q.1 q.2) hW continuousOn_const continuousOn_const hF.contDiffOn (fun p hp x _ => hd p hp x)
  have hqO : q ∈ {q : (ℝ × ℝ) × ℝ | q.1 ∈ W ∧ ∃ x ∈ Ioo (-(N : ℝ)) N, F q.1 x = q.2} :=
    ⟨hq1, _, abs_lt.1 hN, Function.invFun_eq (hs _ hq1 _)⟩
  have e : (fun q : (ℝ × ℝ) × ℝ => Function.invFun (F q.1) q.2) =ᶠ[𝓝 q] g := by
    filter_upwards [hO.mem_nhds hqO] with r hr
    obtain ⟨hr1, x, hx, hxr⟩ := hr
    have := hgl r.1 hr1 x hx
    simp only at this
    rw [← hxr, Function.leftInverse_invFun (hinj _ hr1) x, ← this, hxr]
  exact ((hg.contDiffAt (hO.mem_nhds hqO)).congr_of_eventuallyEq e).contDiffWithinAt

end MonopoleEquations.CollarStretch
