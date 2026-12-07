import MonopoleEquations.CuspNeckDensities.PeriodicNeckRescaleBasic
open scoped ContDiff Topology
open Set Filter
noncomputable section
namespace MonopoleEquations.PeriodicNeckRescale
open MonopoleEquations.SurfaceDegenerationHypotheses

variable {G Gi : ℝ → ℝ}

theorem contDiffAt_lineNeckRescale [h : Fact NeckRescaleProperties] (hG : IsNeckCoordinate G Gi) (q : (ℝ × ℝ) × ℝ) (hq : 0 < q.1.1 ∧ 0 < q.1.2) :
    ContDiffAt ℝ ∞ (fun q : (ℝ × ℝ) × ℝ => lineNeckRescale G Gi q.1.1 q.1.2 q.2) q := by
  obtain ⟨⟨A, A'⟩, x⟩ := q
  obtain ⟨hA, hA'⟩ := hq
  simp only at hA hA'
  have m1 := min_le_left A A'; have m2 := min_le_right A A'
  have mp : 0 < min A A' := lt_min hA hA'
  have e1 : ∀ᶠ q : (ℝ × ℝ) × ℝ in 𝓝 ((A, A'), x), 0 < q.1.1 :=
    (isOpen_lt continuous_const (by fun_prop)).mem_nhds hA
  have e2 : ∀ᶠ q : (ℝ × ℝ) × ℝ in 𝓝 ((A, A'), x), 0 < q.1.2 :=
    (isOpen_lt continuous_const (by fun_prop)).mem_nhds hA'
  have cm : Continuous fun q : (ℝ × ℝ) × ℝ => min q.1.1 q.1.2 / 4 := by fun_prop
  rcases lt_or_ge x (min A A' / 4) with h1 | h1
  · have e3 : ∀ᶠ q : (ℝ × ℝ) × ℝ in 𝓝 ((A, A'), x), q.2 < min q.1.1 q.1.2 / 4 :=
      (isOpen_lt (by fun_prop) cm).mem_nhds h1
    refine contDiffAt_snd.congr_of_eventuallyEq ?_
    filter_upwards [e1, e2, e3] with q a b c
    exact lineNeckRescale_of_le_min_div_four hG a b c.le
  rcases lt_or_ge (A - min A A' / 4) x with h2 | h2
  · have e3 : ∀ᶠ q : (ℝ × ℝ) × ℝ in 𝓝 ((A, A'), x), q.1.1 - min q.1.1 q.1.2 / 4 < q.2 :=
      (isOpen_lt (by fun_prop) (by fun_prop)).mem_nhds h2
    refine (show ContDiffAt ℝ ∞ (fun q : (ℝ × ℝ) × ℝ => q.2 - q.1.1 + q.1.2) ((A, A'), x) by
      fun_prop).congr_of_eventuallyEq ?_
    filter_upwards [e1, e2, e3] with q a b c
    exact lineNeckRescale_of_sub_min_div_four_le hG a b c.le
  · have e3 : ∀ᶠ q : (ℝ × ℝ) × ℝ in 𝓝 ((A, A'), x), 0 < q.2 :=
      (isOpen_lt continuous_const (by fun_prop)).mem_nhds (show 0 < x by linarith)
    have e4 : ∀ᶠ q : (ℝ × ℝ) × ℝ in 𝓝 ((A, A'), x), q.2 < q.1.1 :=
      (isOpen_lt (by fun_prop) (by fun_prop)).mem_nhds (show x < A by linarith)
    have hN := (h.out G Gi hG).2.1
    have f1 : ∀ᶠ p : ℝ × ℝ × ℝ in 𝓝 (A, A', x), 0 < p.1 :=
      (isOpen_lt continuous_const (by fun_prop)).mem_nhds hA
    have f2 : ∀ᶠ p : ℝ × ℝ × ℝ in 𝓝 (A, A', x), 0 < p.2.1 :=
      (isOpen_lt continuous_const (by fun_prop)).mem_nhds hA'
    have f3 : ∀ᶠ p : ℝ × ℝ × ℝ in 𝓝 (A, A', x), 0 < p.2.2 :=
      (isOpen_lt continuous_const (by fun_prop)).mem_nhds (show 0 < x by linarith)
    have f4 : ∀ᶠ p : ℝ × ℝ × ℝ in 𝓝 (A, A', x), p.2.2 < p.1 :=
      (isOpen_lt (by fun_prop) (by fun_prop)).mem_nhds (show x < A by linarith)
    have hO : {p : ℝ × ℝ × ℝ | 0 < p.1 ∧ 0 < p.2.1 ∧ 0 < p.2.2 ∧ p.2.2 < p.1} ∈ 𝓝 (A, A', x) := by
      filter_upwards [f1, f2, f3, f4] with p a b c d using ⟨a, b, c, d⟩
    have hc : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ × ℝ => neckRescale G Gi p.1 p.2.1 p.2.2) (A, A', x) :=
      hN.contDiffAt hO
    have hL : ContDiffAt ℝ ∞ (fun q : (ℝ × ℝ) × ℝ => ((q.1.1, q.1.2, q.2) : ℝ × ℝ × ℝ)) ((A, A'), x) := by
      fun_prop
    refine (hc.comp ((A, A'), x) hL).congr_of_eventuallyEq ?_
    filter_upwards [e3, e4] with q a b
    exact lineNeckRescale_eq_neckRescale_of_mem_Ioo a b

theorem lineNeckRescale_isSmoothDiffeomorphFamily [Fact NeckRescaleProperties] (hG : IsNeckCoordinate G Gi) :
    IsSmoothDiffeomorphFamily positiveQuadrant (fun p => lineNeckRescale G Gi p.1 p.2) (fun p => lineNeckRescale G Gi p.2 p.1) where
  contDiffOn_map := fun q hq => by
    have hq' : 0 < q.1.1 ∧ 0 < q.1.2 := hq.1
    exact (contDiffAt_lineNeckRescale hG q hq').contDiffWithinAt
  contDiffOn_inv := fun q hq => by
    have hq' : 0 < q.1.1 ∧ 0 < q.1.2 := hq.1
    have := contDiffAt_lineNeckRescale hG ((q.1.2, q.1.1), q.2) ⟨hq'.2, hq'.1⟩
    have hL : ContDiffAt ℝ ∞ (fun q : (ℝ × ℝ) × ℝ => ((q.1.2, q.1.1), q.2)) q := by fun_prop
    exact (this.comp q hL).contDiffWithinAt
  left_inv := fun p hp x => by
    have hp' : 0 < p.1 ∧ 0 < p.2 := hp
    show lineNeckRescale G Gi p.2 p.1 (lineNeckRescale G Gi p.1 p.2 x) = x
    rw [lineNeckRescale_comp hG hp'.1 hp'.2 hp'.1, lineNeckRescale_self hG hp'.1]
  right_inv := fun p hp x => by
    have hp' : 0 < p.1 ∧ 0 < p.2 := hp
    show lineNeckRescale G Gi p.1 p.2 (lineNeckRescale G Gi p.2 p.1 x) = x
    rw [lineNeckRescale_comp hG hp'.2 hp'.1 hp'.2, lineNeckRescale_self hG hp'.2]

theorem periodicNeckRescale_eq_intCast_mul_add_lineNeckRescale [Fact NeckRescaleProperties] (hG : IsNeckCoordinate G Gi) {A A' x : ℝ} (hA : 0 < A) (hA' : 0 < A') (j : ℤ)
    (h0 : -(min A A' / 4) ≤ x - j * A) (h1 : x - j * A ≤ A + min A A' / 4) :
    periodicNeckRescale G Gi A A' x = j * A' + lineNeckRescale G Gi A A' (x - j * A) := by
  have := periodicNeckRescale_add_intCast_mul (G := G) (Gi := Gi) (A' := A') (x := x - j * A) hA j
  rw [sub_add_cancel] at this
  rw [this, periodicNeckRescale_eq_lineNeckRescale hG hA hA' h0 h1]; ring

theorem contDiffAt_periodicNeckRescale [Fact NeckRescaleProperties] (hG : IsNeckCoordinate G Gi) (q : (ℝ × ℝ) × ℝ) (hq : 0 < q.1.1 ∧ 0 < q.1.2) :
    ContDiffAt ℝ ∞ (fun q : (ℝ × ℝ) × ℝ => periodicNeckRescale G Gi q.1.1 q.1.2 q.2) q := by
  obtain ⟨⟨A, A'⟩, x⟩ := q
  obtain ⟨hA, hA'⟩ := hq
  simp only at hA hA'
  obtain ⟨j, hj⟩ : ∃ j : ℤ, j = ⌊x / A⌋ := ⟨_, rfl⟩
  obtain ⟨d0, d1⟩ := sub_floor_div_mul_nonneg_and_lt (x := x) hA
  rw [← hj] at d0 d1
  have mp : 0 < min A A' := lt_min hA hA'
  have e1 : ∀ᶠ q : (ℝ × ℝ) × ℝ in 𝓝 ((A, A'), x), 0 < q.1.1 :=
    (isOpen_lt continuous_const (by fun_prop)).mem_nhds hA
  have e2 : ∀ᶠ q : (ℝ × ℝ) × ℝ in 𝓝 ((A, A'), x), 0 < q.1.2 :=
    (isOpen_lt continuous_const (by fun_prop)).mem_nhds hA'
  have e3 : ∀ᶠ q : (ℝ × ℝ) × ℝ in 𝓝 ((A, A'), x), -(min q.1.1 q.1.2 / 4) < q.2 - j * q.1.1 :=
    (isOpen_lt (by fun_prop) (by fun_prop)).mem_nhds (show -(min A A' / 4) < x - j * A by linarith)
  have e4 : ∀ᶠ q : (ℝ × ℝ) × ℝ in 𝓝 ((A, A'), x), q.2 - j * q.1.1 < q.1.1 + min q.1.1 q.1.2 / 4 :=
    (isOpen_lt (by fun_prop) (by fun_prop)).mem_nhds (show x - j * A < A + min A A' / 4 by linarith)
  have hR := contDiffAt_lineNeckRescale hG ((A, A'), x - j * A) ⟨hA, hA'⟩
  have hL : ContDiffAt ℝ ∞ (fun q : (ℝ × ℝ) × ℝ => ((q.1.1, q.1.2), q.2 - j * q.1.1)) ((A, A'), x) := by
    fun_prop
  have hc := (show ContDiffAt ℝ ∞ (fun q : (ℝ × ℝ) × ℝ => (j : ℝ) * q.1.2) ((A, A'), x) by fun_prop).add
    (hR.comp ((A, A'), x) hL)
  refine hc.congr_of_eventuallyEq ?_
  filter_upwards [e1, e2, e3, e4] with q a b c d
  exact periodicNeckRescale_eq_intCast_mul_add_lineNeckRescale hG a b j c.le d.le

theorem periodicNeckRescale_isSmoothDiffeomorphFamily [Fact NeckRescaleProperties] (hG : IsNeckCoordinate G Gi) :
    IsSmoothDiffeomorphFamily positiveQuadrant (fun p => periodicNeckRescale G Gi p.1 p.2) (fun p => periodicNeckRescale G Gi p.2 p.1) where
  contDiffOn_map := fun q hq => by
    have hq' : 0 < q.1.1 ∧ 0 < q.1.2 := hq.1
    exact (contDiffAt_periodicNeckRescale hG q hq').contDiffWithinAt
  contDiffOn_inv := fun q hq => by
    have hq' : 0 < q.1.1 ∧ 0 < q.1.2 := hq.1
    have := contDiffAt_periodicNeckRescale hG ((q.1.2, q.1.1), q.2) ⟨hq'.2, hq'.1⟩
    have hL : ContDiffAt ℝ ∞ (fun q : (ℝ × ℝ) × ℝ => ((q.1.2, q.1.1), q.2)) q := by fun_prop
    exact (this.comp q hL).contDiffWithinAt
  left_inv := fun p hp x => by
    have hp' : 0 < p.1 ∧ 0 < p.2 := hp
    show periodicNeckRescale G Gi p.2 p.1 (periodicNeckRescale G Gi p.1 p.2 x) = x
    rw [periodicNeckRescale_comp hG hp'.1 hp'.2 hp'.1, periodicNeckRescale_self hG hp'.1]
  right_inv := fun p hp x => by
    have hp' : 0 < p.1 ∧ 0 < p.2 := hp
    show periodicNeckRescale G Gi p.1 p.2 (periodicNeckRescale G Gi p.2 p.1 x) = x
    rw [periodicNeckRescale_comp hG hp'.2 hp'.1 hp'.2, periodicNeckRescale_self hG hp'.2]

theorem deriv_lineNeckRescale_pos [Fact NeckRescaleProperties] (hG : IsNeckCoordinate G Gi) {A A' : ℝ} (hA : 0 < A) (hA' : 0 < A') (x : ℝ) :
    0 < deriv (lineNeckRescale G Gi A A') x := by
  have mp : 0 < min A A' := lt_min hA hA'
  have m1 := min_le_left A A'
  rcases lt_or_ge x (min A A' / 4) with h1 | h1
  · have : lineNeckRescale G Gi A A' =ᶠ[𝓝 x] fun y => y := by
      filter_upwards [Iio_mem_nhds h1] with y hy using lineNeckRescale_of_le_min_div_four hG hA hA' (le_of_lt hy)
    rw [this.deriv_eq, deriv_id'']; norm_num
  rcases lt_or_ge (A - min A A' / 4) x with h2 | h2
  · have : lineNeckRescale G Gi A A' =ᶠ[𝓝 x] fun y => y - A + A' := by
      filter_upwards [Ioi_mem_nhds h2] with y hy using lineNeckRescale_of_sub_min_div_four_le hG hA hA' (le_of_lt hy)
    rw [this.deriv_eq]; simp
  · have : lineNeckRescale G Gi A A' =ᶠ[𝓝 x] neckRescale G Gi A A' := by
      filter_upwards [Ioo_mem_nhds (show 0 < x by linarith) (show x < A by linarith)] with y hy
        using lineNeckRescale_eq_neckRescale_of_mem_Ioo hy.1 hy.2
    rw [this.deriv_eq]; exact (neckRescale_spec hG hA hA' ⟨by linarith, by linarith⟩).2.2.2.2.2

theorem deriv_periodicNeckRescale_pos [Fact NeckRescaleProperties] (hG : IsNeckCoordinate G Gi) {A A' : ℝ} (hA : 0 < A) (hA' : 0 < A') (x : ℝ) :
    0 < deriv (periodicNeckRescale G Gi A A') x := by
  obtain ⟨d0, d1⟩ := sub_floor_div_mul_nonneg_and_lt (x := x) hA
  have mp : 0 < min A A' := lt_min hA hA'
  have : periodicNeckRescale G Gi A A' =ᶠ[𝓝 x] fun y => (⌊x / A⌋ : ℝ) * A' + lineNeckRescale G Gi A A' (y - ⌊x / A⌋ * A) := by
    have o1 : ∀ᶠ y : ℝ in 𝓝 x, -(min A A' / 4) < y - ⌊x / A⌋ * A :=
      (isOpen_lt continuous_const (by fun_prop)).mem_nhds (show -(min A A' / 4) < x - ⌊x / A⌋ * A by linarith)
    have o2 : ∀ᶠ y : ℝ in 𝓝 x, y - ⌊x / A⌋ * A < A + min A A' / 4 :=
      (isOpen_lt (by fun_prop) continuous_const).mem_nhds (show x - ⌊x / A⌋ * A < A + min A A' / 4 by linarith)
    filter_upwards [o1, o2] with y a b using periodicNeckRescale_eq_intCast_mul_add_lineNeckRescale hG hA hA' _ a.le b.le
  rw [this.deriv_eq, deriv_const_add, deriv_comp_sub_const]
  exact deriv_lineNeckRescale_pos hG hA hA' _

end MonopoleEquations.PeriodicNeckRescale
