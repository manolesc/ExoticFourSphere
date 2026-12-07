import MonopoleEquations.ExponentialDecay.HalfCylinderSolutions
import MonopoleEquations.GaugeRepresentations.GaugeAlgebraAdjointAction
import MonopoleEquations.ExponentialDecay.PeriodicModeGapEigenfunctional
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Complex
noncomputable section
namespace MonopoleEquations
namespace PeriodicModeGap
open PlanarFieldEquations

def basisCoord (α : GaugeAlgebraBasisIndex 2 2) : GaugeAlgebra →L[ℝ] ℝ := EuclideanSpace.proj α

def complexCoord (a : Fin 2) : GaugeAlgebra →L[ℝ] ℂ := (basisCoord (.inl (a, 0))).smulRight (1 : ℂ) + (basisCoord (.inl (a, 2))).smulRight I

def realCoordAsComplex (α : GaugeAlgebraBasisIndex 2 2) : GaugeAlgebra →L[ℝ] ℂ := (basisCoord α).smulRight (1 : ℂ)

theorem complexCoord_apply (a : Fin 2) (ξ : GaugeAlgebra) : complexCoord a ξ = ⟨ξ (.inl (a, 0)), ξ (.inl (a, 2))⟩ := by
  apply Complex.ext <;> simp [complexCoord, basisCoord]

theorem realCoordAsComplex_apply (α : GaugeAlgebraBasisIndex 2 2) (ξ : GaugeAlgebra) : realCoordAsComplex α ξ = (ξ α : ℂ) := by
  simp [realCoordAsComplex, basisCoord]

theorem norm_sq_eq_sum_coord_norm_sq (ξ : GaugeAlgebra) : ‖ξ‖ ^ 2 = ‖complexCoord 0 ξ‖ ^ 2 + ‖complexCoord 1 ξ‖ ^ 2 + ‖realCoordAsComplex (.inl (0, 1)) ξ‖ ^ 2 +
    ‖realCoordAsComplex (.inl (1, 1)) ξ‖ ^ 2 + ‖realCoordAsComplex (.inr 0) ξ‖ ^ 2 + ‖realCoordAsComplex (.inr 1) ξ‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [complexCoord_apply, realCoordAsComplex_apply, Complex.sq_norm, Complex.normSq_apply,
    Complex.ofReal_re, Complex.ofReal_im, Real.norm_eq_abs, sq_abs, Fintype.sum_sum_type,
    Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three]
  ring

theorem torusVector_inl (y : Fin 4 → ℝ) (a : Fin 2) (k : Fin 3) :
    torusVector y (.inl (a, k)) = if k = 1 then (if a = 0 then y 0 else y 1) else 0 := by
  fin_cases a <;> fin_cases k <;> simp [torusVector, InfinitesimalGaugeAlgebra.basisVector]

theorem bracket_torusVector_inl (y : Fin 4 → ℝ) (ξ : GaugeAlgebra) (a : Fin 2) :
    InfinitesimalGaugeAlgebra.bracket (torusVector y) ξ (.inl (a, 0)) = 2 * (if a = 0 then y 0 else y 1) * ξ (.inl (a, 2)) ∧
    InfinitesimalGaugeAlgebra.bracket (torusVector y) ξ (.inl (a, 1)) = 0 ∧
    InfinitesimalGaugeAlgebra.bracket (torusVector y) ξ (.inl (a, 2)) = -(2 * (if a = 0 then y 0 else y 1) * ξ (.inl (a, 0))) := by
  simp only [InfinitesimalGaugeAlgebra.bracket_inl, cross_apply, torusVector_inl]
  refine ⟨?_, ?_, ?_⟩ <;> simp <;> ring_nf

theorem conjImMatrix_imaginaryUnits_one (k l : Fin 3) : conjImMatrix (imaginaryUnits 1) k l = if k = l then (if k = 1 then 1 else -1) else 0 := by
  fin_cases k <;> fin_cases l <;> simp [conjImMatrix, imCoords, imaginaryUnits]

theorem adjointAction_imaginaryUnitGauge_inl (ξ : GaugeAlgebra) (a : Fin 2) (k : Fin 3) :
    InfinitesimalGaugeAlgebra.adjointAction imaginaryUnitGauge ξ (.inl (a, k)) = (if k = 1 then 1 else -1) * ξ (.inl (a, k)) := by
  rw [InfinitesimalGaugeAlgebra.adjointAction_inl]
  have : imaginaryUnitGauge.1 a = imaginaryUnits 1 := by fin_cases a <;> rfl
  rw [this, Fin.sum_univ_three]
  fin_cases k <;> simp [conjImMatrix_imaginaryUnits_one]

theorem adjointAction_imaginaryUnitGauge_inr (ξ : GaugeAlgebra) (b : Fin 2) : InfinitesimalGaugeAlgebra.adjointAction imaginaryUnitGauge ξ (.inr b) = ξ (.inr b) := by
  rw [InfinitesimalGaugeAlgebra.adjointAction_inr]
  have : imaginaryUnitGauge.2 b = 1 := by fin_cases b <;> rfl
  simp [this]

end PeriodicModeGap
open PlanarFieldEquations

open PeriodicModeGap in
theorem higgsSpectralGap_holds : HiggsSpectralGap := by
  intro τ y hy φ ψ hφ hper hψ
  have hψe : ψ = fun θ => deriv φ θ - InfinitesimalGaugeAlgebra.bracket (torusVector y) (φ θ) := funext hψ
  have hψc : ContDiff ℝ 1 ψ := by
    rw [hψe]; exact (contDiff_one_deriv_of_contDiff_two hφ).sub ((InfinitesimalGaugeAlgebra.bracket (torusVector y)).contDiff.comp (hφ.of_le (by norm_num)))
  have c1 : Continuous ψ := hψc.continuous
  have c2 : Continuous (fun θ => deriv ψ θ - InfinitesimalGaugeAlgebra.bracket (torusVector y) (ψ θ)) :=
    (hψc.continuous_deriv le_rfl).sub ((InfinitesimalGaugeAlgebra.bracket (torusVector y)).continuous.comp c1)
  have gR : ∀ a : Fin 2, ∀ j : ℤ, 2 * (j : ℝ) + (2 * (if a = 0 then y 0 else y 1) - 1) = 0 ∨
      1 / 2 ≤ |2 * (j : ℝ) + (2 * (if a = 0 then y 0 else y 1) - 1)| := by
    intro a j
    have hr : ∀ i : Fin 4, i = 0 ∨ i = 1 → 2 * (j : ℝ) + (2 * y i - 1) = 0 ∨
        1 / 2 ≤ |2 * (j : ℝ) + (2 * y i - 1)| := by
      intro i hi
      rcases hy.root_exponents_separated i hi (-j) with h | h
      · left; rw [h]; push_cast; ring
      · right
        have : 2 * (j : ℝ) + (2 * y i - 1) = 2 * y i - (2 * ((-j : ℤ) : ℝ) + 1) := by push_cast; ring
        rw [this]; exact h
    fin_cases a
    · simpa using hr 0 (Or.inl rfl)
    · simpa using hr 1 (Or.inr rfl)
  have sZ : ∀ a : Fin 2, (1 / 2 : ℝ) ^ 2 * ∫ θ in (0 : ℝ)..Real.pi, ‖complexCoord a (ψ θ)‖ ^ 2 ≤
      ∫ θ in (0 : ℝ)..Real.pi, ‖complexCoord a (deriv ψ θ - InfinitesimalGaugeAlgebra.bracket (torusVector y) (ψ θ))‖ ^ 2 := by
    intro a
    refine integral_norm_sq_le_twisted_of_eigenfunctional (complexCoord a) y (2 * (if a = 0 then y 0 else y 1)) 1 φ ψ hφ hper hψ ?_ ?_ (gR a)
    · intro ξ
      obtain ⟨h0, -, h2⟩ := bracket_torusVector_inl y ξ a
      rw [complexCoord_apply, complexCoord_apply, h0, h2]
      apply Complex.ext <;> simp
    · intro ξ
      have e1 : Complex.exp ((1 : ℝ) * Real.pi * I) = -1 := by
        rw [show ((1 : ℝ) : ℂ) * Real.pi * I = Real.pi * I by push_cast; ring]; exact Complex.exp_pi_mul_I
      rw [e1, complexCoord_apply, complexCoord_apply, adjointAction_imaginaryUnitGauge_inl, adjointAction_imaginaryUnitGauge_inl]
      apply Complex.ext <;> simp
  have g0 : ∀ j : ℤ, 2 * (j : ℝ) + ((0 : ℝ) - 0) = 0 ∨ 1 / 2 ≤ |2 * (j : ℝ) + ((0 : ℝ) - 0)| := by
    intro j
    by_cases hj : j = 0
    · left; simp [hj]
    · right
      have : (1 : ℝ) ≤ |(j : ℝ)| := by
        rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hj
      rw [sub_zero, add_zero, abs_mul]; norm_num; linarith
  have sR : ∀ α : GaugeAlgebraBasisIndex 2 2, (∀ ξ, realCoordAsComplex α (InfinitesimalGaugeAlgebra.bracket (torusVector y) ξ) = -(((0 : ℝ) : ℂ) * I) * realCoordAsComplex α ξ) →
      (∀ ξ, realCoordAsComplex α (InfinitesimalGaugeAlgebra.adjointAction imaginaryUnitGauge ξ) = Complex.exp ((0 : ℝ) * Real.pi * I) * realCoordAsComplex α ξ) →
      (1 / 2 : ℝ) ^ 2 * ∫ θ in (0 : ℝ)..Real.pi, ‖realCoordAsComplex α (ψ θ)‖ ^ 2 ≤
      ∫ θ in (0 : ℝ)..Real.pi, ‖realCoordAsComplex α (deriv ψ θ - InfinitesimalGaugeAlgebra.bracket (torusVector y) (ψ θ))‖ ^ 2 := fun α h1 h2 =>
    integral_norm_sq_le_twisted_of_eigenfunctional (realCoordAsComplex α) y 0 0 φ ψ hφ hper hψ h1 h2 g0
  have sJ : ∀ a : Fin 2, (1 / 2 : ℝ) ^ 2 * ∫ θ in (0 : ℝ)..Real.pi, ‖realCoordAsComplex (.inl (a, 1)) (ψ θ)‖ ^ 2 ≤
      ∫ θ in (0 : ℝ)..Real.pi, ‖realCoordAsComplex (.inl (a, 1)) (deriv ψ θ - InfinitesimalGaugeAlgebra.bracket (torusVector y) (ψ θ))‖ ^ 2 := by
    intro a
    refine sR _ (fun ξ => ?_) (fun ξ => ?_)
    · rw [realCoordAsComplex_apply, (bracket_torusVector_inl y ξ a).2.1]; simp
    · rw [realCoordAsComplex_apply, realCoordAsComplex_apply, adjointAction_imaginaryUnitGauge_inl]; simp
  have sU : ∀ b : Fin 2, (1 / 2 : ℝ) ^ 2 * ∫ θ in (0 : ℝ)..Real.pi, ‖realCoordAsComplex (.inr b) (ψ θ)‖ ^ 2 ≤
      ∫ θ in (0 : ℝ)..Real.pi, ‖realCoordAsComplex (.inr b) (deriv ψ θ - InfinitesimalGaugeAlgebra.bracket (torusVector y) (ψ θ))‖ ^ 2 := by
    intro b
    refine sR _ (fun ξ => ?_) (fun ξ => ?_)
    · rw [realCoordAsComplex_apply, InfinitesimalGaugeAlgebra.bracket_inr]; simp
    · rw [realCoordAsComplex_apply, realCoordAsComplex_apply, adjointAction_imaginaryUnitGauge_inr]; simp
  have split : ∀ f : ℝ → GaugeAlgebra, Continuous f → ∫ θ in (0 : ℝ)..Real.pi, ‖f θ‖ ^ 2 =
      (∫ θ in (0 : ℝ)..Real.pi, ‖complexCoord 0 (f θ)‖ ^ 2) + (∫ θ in (0 : ℝ)..Real.pi, ‖complexCoord 1 (f θ)‖ ^ 2) +
      (∫ θ in (0 : ℝ)..Real.pi, ‖realCoordAsComplex (.inl (0, 1)) (f θ)‖ ^ 2) +
      (∫ θ in (0 : ℝ)..Real.pi, ‖realCoordAsComplex (.inl (1, 1)) (f θ)‖ ^ 2) +
      (∫ θ in (0 : ℝ)..Real.pi, ‖realCoordAsComplex (.inr 0) (f θ)‖ ^ 2) +
      (∫ θ in (0 : ℝ)..Real.pi, ‖realCoordAsComplex (.inr 1) (f θ)‖ ^ 2) := by
    intro f hf
    simp_rw [norm_sq_eq_sum_coord_norm_sq]
    have ci : ∀ L : GaugeAlgebra →L[ℝ] ℂ, IntervalIntegrable (fun θ => ‖L (f θ)‖ ^ 2) volume 0 Real.pi :=
      fun L => ((L.continuous.comp hf).norm.pow 2).intervalIntegrable _ _
    rw [intervalIntegral.integral_add _ (ci _), intervalIntegral.integral_add _ (ci _),
      intervalIntegral.integral_add _ (ci _), intervalIntegral.integral_add _ (ci _),
      intervalIntegral.integral_add (ci _) (ci _)]
    all_goals first
      | exact ((ci _).add (ci _))
      | exact (((ci _).add (ci _)).add (ci _))
      | exact ((((ci _).add (ci _)).add (ci _)).add (ci _))
      | exact (((((ci _).add (ci _)).add (ci _)).add (ci _)).add (ci _))
  rw [split ψ c1, split _ c2]
  have := sZ 0; have := sZ 1; have := sJ 0; have := sJ 1; have := sU 0; have := sU 1
  linarith

instance instFactHiggsSpectralGap : Fact HiggsSpectralGap := ⟨higgsSpectralGap_holds⟩

end MonopoleEquations
