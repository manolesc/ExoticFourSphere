import MonopoleEquations.CuspNeckDensities.TraceSecondDerivAndProfileHypotheses
open scoped ContDiff Topology Real ComplexConjugate
open Metric Set Filter Complex
noncomputable section
namespace MonopoleEquations.LatticeLogPoleBumps
open MonopoleEquations MonopoleEquations.SurfaceDegenerationHypotheses

lemma latticePoint_sub (e₁ e₂ : ℂ) (m m' : ℤ × ℤ) : latticePoint e₁ e₂ (m - m') = latticePoint e₁ e₂ m - latticePoint e₁ e₂ m' := by
  simp only [latticePoint, Prod.fst_sub, Prod.snd_sub]; push_cast; ring

lemma latticePoint_neg (e₁ e₂ : ℂ) (m : ℤ × ℤ) : latticePoint e₁ e₂ (-m) = -latticePoint e₁ e₂ m := by
  simp only [latticePoint, Prod.fst_neg, Prod.snd_neg]; push_cast; ring

lemma latticePoint_conj (e₁ e₂ : ℂ) (m : ℤ × ℤ) : latticePoint (conj e₁) (conj e₂) m = conj (latticePoint e₁ e₂ m) := by
  simp [latticePoint, map_add, map_mul]

lemma im_latticePoint_mul_conj_fst (e₁ e₂ : ℂ) (m : ℤ × ℤ) : (latticePoint e₁ e₂ m * conj e₁).im = m.2 * (e₂ * conj e₁).im := by
  simp [latticePoint, Complex.mul_im, Complex.mul_re]; ring

lemma im_latticePoint_mul_conj_snd (e₁ e₂ : ℂ) (m : ℤ × ℤ) : (latticePoint e₁ e₂ m * conj e₂).im = -(m.1 * (e₂ * conj e₁).im) := by
  simp [latticePoint, Complex.mul_im, Complex.mul_re]; ring

lemma abs_coord_latticePoint_le (e₁ e₂ : ℂ) (m : ℤ × ℤ) :
    |(m.2 : ℝ)| * |(e₂ * conj e₁).im| ≤ ‖latticePoint e₁ e₂ m‖ * ‖e₁‖ ∧
    |(m.1 : ℝ)| * |(e₂ * conj e₁).im| ≤ ‖latticePoint e₁ e₂ m‖ * ‖e₂‖ := by
  constructor
  · rw [← abs_mul, ← im_latticePoint_mul_conj_fst, ← Complex.norm_conj e₁, ← norm_mul]; exact Complex.abs_im_le_norm _
  · rw [← abs_mul, ← abs_neg, ← im_latticePoint_mul_conj_snd, ← Complex.norm_conj e₂, ← norm_mul]; exact Complex.abs_im_le_norm _

lemma latticePoint_injective {e₁ e₂ : ℂ} (h : (e₂ * conj e₁).im ≠ 0) : Function.Injective (latticePoint e₁ e₂) := by
  intro m m' hm
  have h0 : latticePoint e₁ e₂ (m - m') = 0 := by rw [latticePoint_sub, hm, sub_self]
  have hc := abs_coord_latticePoint_le e₁ e₂ (m - m')
  rw [h0, norm_zero, zero_mul, zero_mul] at hc
  have hp : 0 < |(e₂ * conj e₁).im| := abs_pos.mpr h
  have a2 : |((m - m').2 : ℝ)| = 0 := le_antisymm (by nlinarith [hc.1, abs_nonneg ((m - m').2 : ℝ)]) (abs_nonneg _)
  have a1 : |((m - m').1 : ℝ)| = 0 := le_antisymm (by nlinarith [hc.2, abs_nonneg ((m - m').1 : ℝ)]) (abs_nonneg _)
  rw [abs_eq_zero] at a1 a2
  have b1 : (m - m').1 = 0 := by exact_mod_cast a1
  have b2 : (m - m').2 = 0 := by exact_mod_cast a2
  have : m - m' = 0 := Prod.ext b1 b2
  exact sub_eq_zero.mp this

def squareBox (N : ℕ) : Finset (ℤ × ℤ) := Finset.Icc (-(N : ℤ)) N ×ˢ Finset.Icc (-(N : ℤ)) N

lemma mem_squareBox_of_norm_latticePoint_le {e₁ e₂ : ℂ} {m : ℤ × ℤ} {M E d : ℝ} (hd : 0 < d) (hdle : d ≤ |(e₂ * conj e₁).im|)
    (h1 : ‖e₁‖ ≤ E) (h2 : ‖e₂‖ ≤ E) (hM : ‖latticePoint e₁ e₂ m‖ ≤ M) : m ∈ squareBox ⌈M * E / d⌉₊ := by
  have hc := abs_coord_latticePoint_le e₁ e₂ m
  have hE0 : 0 ≤ E := le_trans (norm_nonneg _) h1
  have key : ∀ x : ℤ, |(x : ℝ)| * |(e₂ * conj e₁).im| ≤ ‖latticePoint e₁ e₂ m‖ * E → |x| ≤ (⌈M * E / d⌉₊ : ℤ) := by
    intro x hx
    have h3 : |(x : ℝ)| * d ≤ M * E := by
      calc |(x : ℝ)| * d ≤ |(x : ℝ)| * |(e₂ * conj e₁).im| := mul_le_mul_of_nonneg_left hdle (abs_nonneg _)
        _ ≤ ‖latticePoint e₁ e₂ m‖ * E := hx
        _ ≤ M * E := mul_le_mul_of_nonneg_right hM hE0
    have h4 : |(x : ℝ)| ≤ M * E / d := by rw [le_div_iff₀ hd]; exact h3
    have h5 : |(x : ℝ)| ≤ (⌈M * E / d⌉₊ : ℝ) := le_trans h4 (Nat.le_ceil _)
    have : ((|x| : ℤ) : ℝ) ≤ ((⌈M * E / d⌉₊ : ℤ) : ℝ) := by push_cast; exact h5
    exact_mod_cast this
  have k1 := key m.1 (le_trans hc.2 (mul_le_mul_of_nonneg_left h2 (norm_nonneg _)))
  have k2 := key m.2 (le_trans hc.1 (mul_le_mul_of_nonneg_left h1 (norm_nonneg _)))
  rw [abs_le] at k1 k2
  simp only [squareBox, Finset.mem_product, Finset.mem_Icc]
  exact ⟨k1, k2⟩

lemma zero_mem_squareBox (N : ℕ) : (0 : ℤ × ℤ) ∈ squareBox N := by
  simp [squareBox]

lemma nonneg_of_isSmoothConvexRamp {ψ : ℝ → ℝ} (hψ : IsSmoothConvexRamp ψ) (t : ℝ) : 0 ≤ ψ t := by
  rcases le_total t 0 with h | h
  · rw [hψ.eq_zero_of_nonpos t h]
  · exact (hψ.nonneg_and_le_self t h).1

lemma le_max_of_isSmoothConvexRamp {ψ : ℝ → ℝ} (hψ : IsSmoothConvexRamp ψ) (t : ℝ) : ψ t ≤ max 0 t := by
  rcases le_total t 0 with h | h
  · rw [hψ.eq_zero_of_nonpos t h]; exact le_max_left _ _
  · exact le_trans (hψ.nonneg_and_le_self t h).2 (le_max_right _ _)

lemma monotone_of_isSmoothConvexRamp {ψ : ℝ → ℝ} (hψ : IsSmoothConvexRamp ψ) : Monotone ψ :=
  monotone_of_deriv_nonneg (hψ.contDiff.differentiable (by simp)) (fun t => (hψ.deriv_nonneg_and_le_one t).1)

lemma logPoleBump_nonneg {ψ : ℝ → ℝ} (hψ : IsSmoothConvexRamp ψ) (R : ℝ) (w : ℂ) : 0 ≤ logPoleBump ψ R w := nonneg_of_isSmoothConvexRamp hψ _

lemma logPoleBump_eq_zero_of_le_norm {ψ : ℝ → ℝ} (hψ : IsSmoothConvexRamp ψ) {R : ℝ} (hR : 0 < R) {w : ℂ} (hw : R ≤ ‖w‖) :
    logPoleBump ψ R w = 0 := by
  unfold logPoleBump
  exact hψ.eq_zero_of_nonpos _ (by linarith [Real.log_le_log hR hw])

lemma logPoleBump_neg (ψ : ℝ → ℝ) (R : ℝ) (w : ℂ) : logPoleBump ψ R (-w) = logPoleBump ψ R w := by
  simp [logPoleBump]

lemma logPoleBump_conj (ψ : ℝ → ℝ) (R : ℝ) (w : ℂ) : logPoleBump ψ R (conj w) = logPoleBump ψ R w := by
  simp [logPoleBump]

lemma contDiffAt_logPoleBump {ψ : ℝ → ℝ} (hψ : IsSmoothConvexRamp ψ) (R : ℝ) {w : ℂ} (hw : w ≠ 0) :
    ContDiffAt ℝ ∞ (logPoleBump ψ R) w := by
  have h1 : ContDiffAt ℝ ∞ (fun y : ℂ => Real.log ‖y‖) w :=
    (contDiffAt_norm ℝ hw).log (norm_ne_zero_iff.mpr hw)
  exact hψ.contDiff.contDiffAt.comp w (contDiffAt_const.sub h1)

lemma logPoleBump_le_of_le_norm {ψ : ℝ → ℝ} (hψ : IsSmoothConvexRamp ψ) {R δ : ℝ} (hδ : 0 < δ) {w : ℂ} (hw : δ ≤ ‖w‖) :
    logPoleBump ψ R w ≤ max 0 (Real.log R - Real.log δ) :=
  le_trans (monotone_of_isSmoothConvexRamp hψ (by linarith [Real.log_le_log hδ hw])) (le_max_of_isSmoothConvexRamp hψ _)

lemma logPoleBump_le_abs_log_sub_log_norm {ψ : ℝ → ℝ} (hψ : IsSmoothConvexRamp ψ) {R : ℝ} {w : ℂ} (hw : w ≠ 0) (hw1 : ‖w‖ ≤ 1) :
    logPoleBump ψ R w ≤ |Real.log R| - Real.log ‖w‖ := by
  have hl : Real.log ‖w‖ ≤ 0 := Real.log_nonpos (norm_nonneg _) hw1
  refine le_trans (le_max_of_isSmoothConvexRamp hψ _) (max_le (by linarith [abs_nonneg (Real.log R)]) ?_)
  linarith [le_abs_self (Real.log R)]

end MonopoleEquations.LatticeLogPoleBumps
