import MonopoleEquations.CuspNeckDensities.QuasiPeriodicStep
open scoped ContDiff Topology Real
open Set Filter
noncomputable section
namespace MonopoleEquations.CollarStretch
open MonopoleEquations.SurfaceDegenerationHypotheses

variable {s₀ P₀ : ℝ}

lemma deriv_periodicCollarStretch_pos (s : ℝ) (hs : 0 < s₀) (hP : s₀ < P₀) {b B : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hA : 0 < P₀ + B + 2 * s) (hB : (P₀ + B + 2 * s) / π * TubeModelGeometry.arctanSinh 24 ≤ B / 2) (u : ℝ) :
    0 < deriv (periodicCollarStretch s₀ P₀ s b B) u := by
  have hX := deriv_periodicCollarStretch_one_pos s hs hP hA hB u
  have hdX : DifferentiableAt ℝ (fun u => periodicCollarStretch s₀ P₀ s 1 B u) u := differentiableAt_of_deriv_ne_zero hX.ne'
  have hd : HasDerivAt (fun u => (1 - b) * u + b * periodicCollarStretch s₀ P₀ s 1 B u) _ u :=
    ((hasDerivAt_id' u).const_mul (1 - b)).add (hdX.hasDerivAt.const_mul b)
  have e : periodicCollarStretch s₀ P₀ s b B = fun u => (1 - b) * u + b * periodicCollarStretch s₀ P₀ s 1 B u :=
    funext (periodicCollarStretch_eq_one_sub_mul_add_mul s₀ P₀ s b B)
  rw [e, hd.deriv]
  rcases hb0.eq_or_lt with h | h
  · subst h; norm_num
  · nlinarith [mul_pos h hX]

lemma contDiff_periodicCollarStretch_smoothTransition (s : ℝ) (hs : 0 < s₀) (hP : s₀ < P₀) :
    ContDiff ℝ ∞ (fun q : (ℝ × ℝ) × ℝ => periodicCollarStretch s₀ P₀ s (Real.smoothTransition q.1.1) q.1.2 q.2) := by
  have e : (fun q : (ℝ × ℝ) × ℝ => periodicCollarStretch s₀ P₀ s (Real.smoothTransition q.1.1) q.1.2 q.2) =
      fun q => (1 - Real.smoothTransition q.1.1) * q.2 +
        Real.smoothTransition q.1.1 * periodicCollarStretch s₀ P₀ s 1 q.1.2 q.2 := funext fun q => periodicCollarStretch_eq_one_sub_mul_add_mul _ _ _ _ _ _
  rw [e]
  have h1 : ContDiff ℝ ∞ (fun q : (ℝ × ℝ) × ℝ => Real.smoothTransition q.1.1) :=
    Real.smoothTransition.contDiff.comp (contDiff_fst.comp contDiff_fst)
  have h2 : ContDiff ℝ ∞ (fun q : (ℝ × ℝ) × ℝ => periodicCollarStretch s₀ P₀ s 1 q.1.2 q.2) :=
    (contDiff_periodicCollarStretch_one s hs hP).comp ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd)
  exact ((contDiff_const.sub h1).mul contDiff_snd).add (h1.mul h2)

lemma periodicCollarStretch_add_int_mul (s : ℝ) (hs : 0 < s₀) (hP : s₀ ≤ P₀) (b B u : ℝ) (j : ℤ) :
    periodicCollarStretch s₀ P₀ s b B (u + j * P₀) = periodicCollarStretch s₀ P₀ s b B u + j * (P₀ + b * B) := by
  rw [periodicCollarStretch_eq_one_sub_mul_add_mul, periodicCollarStretch_eq_one_sub_mul_add_mul _ _ _ b, periodicCollarStretch_one_add_int_mul s hs hP]; ring

end MonopoleEquations.CollarStretch

namespace MonopoleEquations.SurfaceDegenerationHypotheses
open MonopoleEquations.CollarStretch

theorem collarStretchProperties [Fact ExistsSmoothParametricInverse] : CollarStretchFamilyProperties := by
  intro s₀ P₀ s hs hs1 hP hs'
  have hsP : s₀ < P₀ := by linarith
  obtain ⟨γ, hγ⟩ : ∃ γ, γ = TubeModelGeometry.arctanSinh 24 / π := ⟨_, rfl⟩
  have hγ0 : 0 < γ := hγ ▸ div_pos (arctanSinh_pos (by norm_num)) Real.pi_pos
  have hγ1 : γ < 1 / 2 := by
    rw [hγ, div_lt_iff₀ Real.pi_pos]; have := arctanSinh_lt_pi_div_two 24; linarith
  have hd : 0 < 1 / 2 - γ := by linarith
  have hB0 : 0 < (P₀ + 2 * s) * γ / (1 / 2 - γ) := by
    have : 0 < P₀ + 2 * s := by linarith
    positivity
  have hBd : ∀ B, (P₀ + 2 * s) * γ / (1 / 2 - γ) + 1 < B →
      0 < P₀ + B + 2 * s ∧ (P₀ + B + 2 * s) / π * TubeModelGeometry.arctanSinh 24 ≤ B / 2 := by
    intro B hB
    have h1 : (P₀ + 2 * s) * γ / (1 / 2 - γ) < B := by linarith
    rw [div_lt_iff₀ hd] at h1
    have e : (P₀ + B + 2 * s) / π * TubeModelGeometry.arctanSinh 24 = (P₀ + B + 2 * s) * γ := by rw [hγ]; ring
    refine ⟨by linarith, ?_⟩
    rw [e]; nlinarith
  refine ⟨(P₀ + 2 * s) * γ / (1 / 2 - γ) + 1, by linarith, ?_, contDiff_quasiPeriodicStep hs hsP, ?_, ?_⟩
  · refine isSmoothDiffeoFamily_of_deriv_pos_of_surjective _ _ (isOpen_lt continuous_const continuous_snd) (contDiff_periodicCollarStretch_smoothTransition s hs hsP) ?_ ?_
    · intro p hp x
      obtain ⟨hA, hB⟩ := hBd p.2 hp
      exact deriv_periodicCollarStretch_pos s hs hsP (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _) hA hB x
    · intro p hp
      obtain ⟨hA, -⟩ := hBd p.2 hp
      have hp' : (P₀ + 2 * s) * γ / (1 / 2 - γ) + 1 < p.2 := hp
      have hB : 0 < p.2 := by linarith
      have hc : 0 < P₀ + Real.smoothTransition p.1 * p.2 := by
        have := Real.smoothTransition.nonneg p.1
        have : 0 ≤ Real.smoothTransition p.1 * p.2 := by positivity
        linarith
      exact surjective_of_add_int_mul_eq ((contDiff_periodicCollarStretch_smoothTransition s hs hsP).continuous.comp (continuous_const.prodMk continuous_id))
        hc (fun u j => periodicCollarStretch_add_int_mul s hs hsP.le _ _ u j)
  · intro u
    refine ⟨fun j => quasiPeriodicStep_add_int_mul hs hsP.le u j, quasiPeriodicStep_neg hs hsP.le u, fun h => quasiPeriodicStep_eq_of_abs_le hs hsP.le h,
      fun j h1 h2 => quasiPeriodicStep_eq_add_one_of_le_of_le hs hsP.le j h1 h2⟩
  · intro b B hb0 hb1 hB u
    obtain ⟨hA, hB'⟩ := hBd B hB
    refine ⟨deriv_periodicCollarStretch_pos s hs hsP hb0 hb1 hA hB' u, by simp [periodicCollarStretch], ?_, fun j => periodicCollarStretch_add_int_mul s hs hsP.le b B u j,
      ?_, ?_⟩
    · rw [periodicCollarStretch_eq_one_sub_mul_add_mul, periodicCollarStretch_eq_one_sub_mul_add_mul _ _ _ b, periodicCollarStretch_one_neg s hs hsP.le]; ring
    · intro j h1 h2
      rw [periodicCollarStretch_eq_one_sub_mul_add_mul, periodicCollarStretch_one_eq_add_of_le_of_le s hs hsP.le j h1 h2]; ring
    · intro h
      rw [periodicCollarStretch_one_eq_of_abs_sub_le s hs hsP.le 0 (by simp; linarith [abs_nonneg u]), collarStretch_eq_scaledArctanSinh_of_abs_le hs _ _ (by simpa using h)]
      simp [scaledArctanSinh]

instance instFactCollarStretchProperties [Fact ExistsSmoothParametricInverse] : Fact CollarStretchFamilyProperties := ⟨collarStretchProperties⟩

end MonopoleEquations.SurfaceDegenerationHypotheses
