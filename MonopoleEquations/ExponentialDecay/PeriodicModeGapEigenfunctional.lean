import MonopoleEquations.ExponentialDecay.HalfCylinderSolutions
import MonopoleEquations.ExponentialDecay.PeriodicModeGapCoefficients
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Complex
noncomputable section
namespace MonopoleEquations
namespace PeriodicModeGap
open PlanarFieldEquations

theorem contDiff_one_deriv_of_contDiff_two {φ : ℝ → GaugeAlgebra} (hφ : ContDiff ℝ 2 φ) : ContDiff ℝ 1 (deriv φ) :=
  by
  have h2 : ContDiff ℝ (1 + 1) φ := hφ
  exact (contDiff_succ_iff_deriv.mp h2).2.2

theorem periodic_deriv {h : ℝ → ℂ} (hp : Function.Periodic h Real.pi) : Function.Periodic (deriv h) Real.pi := by
  intro θ
  have e : (fun x => h (x + Real.pi)) = h := funext hp
  have := deriv_comp_add_const (f := h) (a := Real.pi) (x := θ)
  rw [e] at this
  exact this.symm

theorem integral_norm_sq_le_twisted_of_eigenfunctional (L : GaugeAlgebra →L[ℝ] ℂ) (y : Fin 4 → ℝ) (β e : ℝ) (φ ψ : ℝ → GaugeAlgebra) (hφ : ContDiff ℝ 2 φ)
    (hper : ∀ θ, φ θ = InfinitesimalGaugeAlgebra.adjointAction imaginaryUnitGauge (φ (θ + Real.pi)))
    (hψ : ∀ θ, ψ θ = deriv φ θ - InfinitesimalGaugeAlgebra.bracket (torusVector y) (φ θ))
    (hbr : ∀ ξ, L (InfinitesimalGaugeAlgebra.bracket (torusVector y) ξ) = -((β : ℂ) * I) * L ξ)
    (hAd : ∀ ξ, L (InfinitesimalGaugeAlgebra.adjointAction imaginaryUnitGauge ξ) = Complex.exp (e * Real.pi * I) * L ξ)
    (hgap : ∀ j : ℤ, 2 * (j : ℝ) + (β - e) = 0 ∨ 1 / 2 ≤ |2 * (j : ℝ) + (β - e)|) :
    (1 / 2 : ℝ) ^ 2 * ∫ θ in (0 : ℝ)..Real.pi, ‖L (ψ θ)‖ ^ 2 ≤
      ∫ θ in (0 : ℝ)..Real.pi, ‖L (deriv ψ θ - InfinitesimalGaugeAlgebra.bracket (torusVector y) (ψ θ))‖ ^ 2 := by
  set E : ℝ → ℂ := fun θ => Complex.exp ((θ : ℂ) * ((e : ℂ) * I)) with hE
  have hE1 : ∀ θ, ‖E θ‖ = 1 := by
    intro θ; simp only [hE]; rw [Complex.norm_exp]; simp
  have hEd : ∀ θ, HasDerivAt E (E θ * ((e : ℂ) * I)) θ := by
    intro θ
    have h1 : HasDerivAt (fun x : ℝ => (x : ℂ) * ((e : ℂ) * I)) (1 * ((e : ℂ) * I)) θ :=
      (hasDerivAt_id θ).ofReal_comp.mul_const _
    have h2 := h1.cexp
    rw [one_mul] at h2
    exact h2
  have hEc : ContDiff ℝ 1 E := by
    have : ContDiff ℝ 1 (fun x : ℝ => (x : ℂ) * ((e : ℂ) * I)) :=
      ofRealCLM.contDiff.mul contDiff_const
    exact Complex.contDiff_exp.comp this
  have hψe : ψ = fun θ => deriv φ θ - InfinitesimalGaugeAlgebra.bracket (torusVector y) (φ θ) := funext hψ
  have hd1 := contDiff_one_deriv_of_contDiff_two hφ
  have hψc : ContDiff ℝ 1 ψ := by
    rw [hψe]; exact hd1.sub ((InfinitesimalGaugeAlgebra.bracket (torusVector y)).contDiff.comp (hφ.of_le (by norm_num)))
  have hφd : ∀ θ, HasDerivAt φ (deriv φ θ) θ := fun θ =>
    ((hφ.of_le (by norm_num) : ContDiff ℝ 1 φ).differentiable one_ne_zero θ).hasDerivAt
  have hψd : ∀ θ, HasDerivAt ψ (deriv ψ θ) θ := fun θ => (hψc.differentiable one_ne_zero θ).hasDerivAt
  have hLφ : ∀ θ, HasDerivAt (fun x => L (φ x)) (L (deriv φ θ)) θ := fun θ =>
    L.hasFDerivAt.comp_hasDerivAt θ (hφd θ)
  have hLψ : ∀ θ, HasDerivAt (fun x => L (ψ x)) (L (deriv ψ θ)) θ := fun θ =>
    L.hasFDerivAt.comp_hasDerivAt θ (hψd θ)
  set h : ℝ → ℂ := fun θ => E θ * L (φ θ) with hh
  set G : ℝ → ℂ := fun θ => E θ * L (ψ θ) with hG
  have hhd : ∀ θ, deriv h θ = E θ * ((e : ℂ) * I) * L (φ θ) + E θ * L (deriv φ θ) := fun θ =>
    ((hEd θ).mul (hLφ θ)).deriv
  have hGd : ∀ θ, deriv G θ = E θ * ((e : ℂ) * I) * L (ψ θ) + E θ * L (deriv ψ θ) := fun θ =>
    ((hEd θ).mul (hLψ θ)).deriv
  have hhc : ContDiff ℝ 1 h := hEc.mul (L.contDiff.comp (hφ.of_le (by norm_num)))
  have hGc : ContDiff ℝ 1 G := hEc.mul (L.contDiff.comp hψc)
  have hEπ : ∀ θ, E (θ + Real.pi) = E θ * Complex.exp (e * Real.pi * I) := by
    intro θ; simp only [hE]; rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hhp : Function.Periodic h Real.pi := by
    intro θ
    simp only [hh]
    rw [hEπ, hper θ, hAd, mul_assoc]
  have hLψφ : ∀ θ, L (ψ θ) = L (deriv φ θ) + ((β : ℂ) * I) * L (φ θ) := by
    intro θ; rw [hψ θ, map_sub, hbr]; ring
  have hHG : ∀ θ, G θ = deriv h θ + (((β - e : ℝ) : ℂ) * I) * h θ := by
    intro θ; simp only [hG, hh]; rw [hhd θ, hLψφ θ]; push_cast; ring
  have hGp : Function.Periodic G Real.pi := by
    intro θ
    rw [hHG, hHG, periodic_deriv hhp θ, hhp θ]
  have key := integral_norm_sq_le_integral_twisted_deriv_of_gap h G (β - e) hhc hGc hhp hGp hgap hHG
  have n1 : ∀ θ, ‖G θ‖ ^ 2 = ‖L (ψ θ)‖ ^ 2 := fun θ => by simp only [hG]; rw [norm_mul, hE1, one_mul]
  have n2 : ∀ θ, ‖deriv G θ + (((β - e : ℝ) : ℂ) * I) * G θ‖ ^ 2 =
      ‖L (deriv ψ θ - InfinitesimalGaugeAlgebra.bracket (torusVector y) (ψ θ))‖ ^ 2 := fun θ => by
    rw [hGd θ, map_sub, hbr]
    have : E θ * ((e : ℂ) * I) * L (ψ θ) + E θ * L (deriv ψ θ) + (((β - e : ℝ) : ℂ) * I) * G θ =
        E θ * (L (deriv ψ θ) - -((β : ℂ) * I) * L (ψ θ)) := by
      simp only [hG]; push_cast; ring
    rw [this, norm_mul, hE1, one_mul]
  simp only [n1, n2] at key
  exact key

end PeriodicModeGap
end MonopoleEquations
