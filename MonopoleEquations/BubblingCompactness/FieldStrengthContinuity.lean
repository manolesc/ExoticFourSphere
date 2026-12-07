import MonopoleEquations.BubblingCompactness.AnnulusIntegralComparison
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace AnnulusIntegralEstimates

variable {r s : ℕ}

theorem continuousOn_coframe {e : Frame} {W : Set RealFourSpace} (he : e.IsSmoothOn W) : ContinuousOn e.coframe W := by
  intro x hx
  obtain ⟨L, hL⟩ := he.isInvertible x hx
  have h1 : ContinuousAt e x := (he.contDiffOn.continuousOn.continuousAt (he.isOpen.mem_nhds hx))
  have h2 : ContinuousAt ContinuousLinearMap.inverse (e x) := by
    rw [← hL]; exact (contDiffAt_map_inverse (n := 0) L).continuousAt
  exact (h2.comp h1).continuousWithinAt

theorem contDiffOn_basisVector {e : Frame} {W : Set RealFourSpace} (he : e.IsSmoothOn W) (i : Fin 4) :
    ContDiffOn ℝ ∞ (e.basisVector i) W :=
  he.contDiffOn.clm_apply contDiffOn_const

theorem continuousOn_directionalDeriv {e : Frame} {W : Set RealFourSpace} (he : e.IsSmoothOn W) {F : Type} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : RealFourSpace → F} (hf : ContDiffOn ℝ ∞ f W) (i : Fin 4) :
    ContinuousOn (e.directionalDeriv i f) W :=
  (hf.continuousOn_fderiv_of_isOpen he.isOpen (by simp)).clm_apply (contDiffOn_basisVector he i).continuousOn

theorem continuousOn_structureCoeff {e : Frame} {W : Set RealFourSpace} (he : e.IsSmoothOn W) (i j k : Fin 4) :
    ContinuousOn (e.structureCoeff i j k) W := by
  have hl : ContinuousOn (fun y => VectorField.lieBracket ℝ (e.basisVector i) (e.basisVector j) y) W := by
    simp only [VectorField.lieBracket]
    exact (continuousOn_directionalDeriv he (contDiffOn_basisVector he j) i).sub (continuousOn_directionalDeriv he (contDiffOn_basisVector he i) j)
  exact (continuous_apply k).comp_continuousOn
    ((PiLp.continuous_ofLp 2 _).comp_continuousOn ((continuousOn_coframe he).clm_apply hl))

theorem continuousOn_fieldStrength {e : Frame} {W : Set RealFourSpace} (he : e.IsSmoothOn W) {A : GaugePotential r s}
    (hA : ContDiffOn ℝ ∞ A W) (m n : Fin 4) : ContinuousOn (fun y => fieldStrength e A y m n) W := by
  have comp : ∀ j, ContDiffOn ℝ ∞ (fun z => A z j) W := fun j =>
    (piLpProj (InfinitesimalGaugeAlgebra r s) j).contDiff.comp_contDiffOn hA
  have cj : ∀ j, ContinuousOn (fun z => A z j) W := fun j => (comp j).continuousOn
  have hbr : ContinuousOn (fun y => InfinitesimalGaugeAlgebra.bracket (A y m) (A y n)) W :=
    (InfinitesimalGaugeAlgebra.bracket.continuous.comp_continuousOn (cj m)).clm_apply (cj n)
  have hs : ContinuousOn (fun y => ∑ k, e.structureCoeff m n k y • A y k) W :=
    continuousOn_finset_sum _ fun k _ => (continuousOn_structureCoeff he m n k).smul (cj k)
  exact (((continuousOn_directionalDeriv he (comp n) m).sub (continuousOn_directionalDeriv he (comp m) n)).add hbr).sub hs

theorem continuousOn_sum_norm_fieldStrength_sq {e : Frame} {W : Set RealFourSpace} (he : e.IsSmoothOn W) {A : GaugePotential r s}
    (hA : ContDiffOn ℝ ∞ A W) : ContinuousOn (fun y => ∑ i, ∑ j, ‖fieldStrength e A y i j‖ ^ 2) W :=
  continuousOn_finset_sum _ fun i _ => continuousOn_finset_sum _ fun j _ =>
    ((continuousOn_fieldStrength he hA i j).norm).pow 2

theorem norm_apply_sq_le_sum_norm_sq (F : CotangentTensor (CotangentTensor (InfinitesimalGaugeAlgebra r s))) (i j : Fin 4) :
    ‖F i j‖ ^ 2 ≤ ∑ a, ∑ b, ‖F a b‖ ^ 2 := by
  have h1 : ‖F i j‖ ^ 2 ≤ ∑ b, ‖F i b‖ ^ 2 :=
    Finset.single_le_sum (f := fun b => ‖F i b‖ ^ 2) (fun b _ => by positivity) (Finset.mem_univ j)
  have h2 : ∑ b, ‖F i b‖ ^ 2 ≤ ∑ a, ∑ b, ‖F a b‖ ^ 2 :=
    Finset.single_le_sum (f := fun a => ∑ b, ‖F a b‖ ^ 2) (fun a _ => by positivity)
      (Finset.mem_univ i)
  linarith

theorem rpow_div_pow_eq_rpow_sub {x : ℝ} (hx : 0 < x) (p : ℝ) (n : ℕ) : x ^ p / x ^ n = x ^ (p - n) := by
  rw [Real.rpow_sub hx, Real.rpow_natCast]

theorem sq_le_of_le_rpow_sum_div_sq {t ρ a b C m₁ m₂ B : ℝ} (hρ : 0 < ρ) (ha : 0 < a) (hb : 0 < b) (ht : 0 ≤ t)
    (hC : 0 ≤ C) (h : t ≤ C * (m₁ * (a / ρ) ^ (1 / 4 : ℝ) + m₂ * (ρ / b) ^ (7 / 4 : ℝ) +
      B * ρ ^ (1 : ℝ)) / ρ ^ 2) :
    t ^ 2 ≤ 3 * C ^ 2 * (m₁ ^ 2 * a ^ (1 / 2 : ℝ) * ρ ^ (-9 / 2 : ℝ) +
      m₂ ^ 2 * b ^ (-7 / 2 : ℝ) * ρ ^ (-1 / 2 : ℝ) + B ^ 2 * ρ ^ (-2 : ℝ)) := by
  set x := m₁ * (a / ρ) ^ (1 / 4 : ℝ)
  set y := m₂ * (ρ / b) ^ (7 / 4 : ℝ)
  set w := B * ρ ^ (1 : ℝ)
  have hrhs : 0 ≤ C * (x + y + w) / ρ ^ 2 := ht.trans h
  have h1 : t ^ 2 ≤ (C * (x + y + w) / ρ ^ 2) ^ 2 := pow_le_pow_left₀ ht h 2
  have h2 : (C * (x + y + w) / ρ ^ 2) ^ 2 = C ^ 2 * (x + y + w) ^ 2 / ρ ^ 4 := by
    field_simp
  have h3 : (x + y + w) ^ 2 ≤ 3 * (x ^ 2 + y ^ 2 + w ^ 2) := add_add_sq_le_three_mul_sq_add_sq_add_sq x y w
  have hx : x ^ 2 / ρ ^ 4 = m₁ ^ 2 * a ^ (1 / 2 : ℝ) * ρ ^ (-9 / 2 : ℝ) := by
    have e1 : ((a / ρ) ^ (1 / 4 : ℝ)) ^ 2 = a ^ (1 / 2 : ℝ) / ρ ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), Real.div_rpow ha.le hρ.le]
      norm_num
    have e2 : ρ ^ (-9 / 2 : ℝ) = 1 / ρ ^ (1 / 2 : ℝ) / ρ ^ 4 := by
      rw [one_div, ← Real.rpow_neg hρ.le, rpow_div_pow_eq_rpow_sub hρ]; norm_num
    simp only [x]; rw [mul_pow, e1, e2]; ring
  have hy : y ^ 2 / ρ ^ 4 = m₂ ^ 2 * b ^ (-7 / 2 : ℝ) * ρ ^ (-1 / 2 : ℝ) := by
    have e1 : ((ρ / b) ^ (7 / 4 : ℝ)) ^ 2 = ρ ^ (7 / 2 : ℝ) * b ^ (-7 / 2 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), Real.div_rpow hρ.le hb.le,
        div_eq_mul_inv, ← Real.rpow_neg hb.le]
      norm_num
    have e2 : ρ ^ (-1 / 2 : ℝ) = ρ ^ (7 / 2 : ℝ) / ρ ^ 4 := by
      rw [rpow_div_pow_eq_rpow_sub hρ]; norm_num
    simp only [y]; rw [mul_pow, e1, e2]; ring
  have hw : w ^ 2 / ρ ^ 4 = B ^ 2 * ρ ^ (-2 : ℝ) := by
    have e2 : ρ ^ (-2 : ℝ) = ρ ^ (2 : ℝ) / ρ ^ 4 := by
      rw [rpow_div_pow_eq_rpow_sub hρ]; norm_num
    simp only [w]; rw [Real.rpow_one, e2, Real.rpow_two]; ring
  have h4 : 3 * C ^ 2 * (x ^ 2 / ρ ^ 4 + y ^ 2 / ρ ^ 4 + w ^ 2 / ρ ^ 4) =
      C ^ 2 * (3 * (x ^ 2 + y ^ 2 + w ^ 2)) / ρ ^ 4 := by ring
  rw [hx, hy, hw] at h4
  rw [h4]
  calc t ^ 2 ≤ C ^ 2 * (x + y + w) ^ 2 / ρ ^ 4 := h2 ▸ h1
    _ ≤ C ^ 2 * (3 * (x ^ 2 + y ^ 2 + w ^ 2)) / ρ ^ 4 := by gcongr

end AnnulusIntegralEstimates
end MonopoleEquations
