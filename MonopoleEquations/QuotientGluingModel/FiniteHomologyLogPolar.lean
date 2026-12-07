import MonopoleEquations.QuotientGluingModel.FibrePushAndNeckRegions
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Homotopy.Product

open scoped ContinuousMap Topology
open Set

noncomputable section
namespace MonopoleEquations
namespace RadialRegionHomology
open FourManifoldQuotient

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

theorem hasFiniteHomology_of_homeomorph [Fact AlternatingRankSumBasicProperties] (e : X ≃ₜ Y) (h : HasFiniteHomology X) : HasFiniteHomology Y := by
  obtain ⟨c, hc⟩ := (Fact.out : AlternatingRankSumBasicProperties).1 X h
  obtain ⟨d, hd, -⟩ := (Fact.out : AlternatingRankSumBasicProperties).2.2.2.1 X Y c e.toHomotopyEquiv hc
  exact ⟨d, hd⟩

theorem hasFiniteHomology_congr_set [Fact AlternatingRankSumBasicProperties] {A B : Set Y} (h : A = B) (hA : HasFiniteHomology ↥A) : HasFiniteHomology ↥B :=
  hasFiniteHomology_of_homeomorph (Homeomorph.setCongr h) hA

theorem hasFiniteHomology_prod_circle [Fact AlternatingRankSumProdCircleZero] (h : HasFiniteHomology X) : HasFiniteHomology (X × Circle) := by
  obtain ⟨d, hd, -⟩ := ((Fact.out : AlternatingRankSumProdCircleZero) X (Or.inl h)).1
  exact ⟨d, hd⟩

theorem nonempty_prod_contractible_homotopyEquiv (Y C : Type) [TopologicalSpace Y] [TopologicalSpace C]
    [ContractibleSpace C] : Nonempty (Y × C ≃ₕ Y) := by
  obtain ⟨c0, ⟨H⟩⟩ := id_nullhomotopic C
  refine ⟨⟨ContinuousMap.fst, ⟨fun y => (y, c0), by fun_prop⟩, ?_, ?_⟩⟩
  · have H2 := ((ContinuousMap.Homotopy.refl (ContinuousMap.id Y)).prodMap H).symm
    refine ⟨?_⟩
    convert H2 using 1 <;> ext <;> rfl
  · exact ContinuousMap.Homotopic.refl _

theorem hasFiniteHomology_prod_contractible [Fact AlternatingRankSumBasicProperties] (C : Type) [TopologicalSpace C] [ContractibleSpace C]
    (h : HasFiniteHomology X) : HasFiniteHomology (X × C) := by
  obtain ⟨e⟩ := nonempty_prod_contractible_homotopyEquiv X C
  obtain ⟨c, hc⟩ := (Fact.out : AlternatingRankSumBasicProperties).1 X h
  obtain ⟨d, hd, -⟩ := (Fact.out : AlternatingRankSumBasicProperties).2.2.2.1 X (X × C) c e.symm hc
  exact ⟨d, hd⟩

theorem hasFiniteHomology_union_of_disjoint_isOpen [Fact AlternatingRankSumBasicProperties] [Fact AlternatingRankSumOpenUnionFormula] {A B : Set Y} (hA : IsOpen A) (hB : IsOpen B)
    (hd : Disjoint A B) (fA : HasFiniteHomology ↥A) (fB : HasFiniteHomology ↥B) : HasFiniteHomology ↥(A ∪ B) := by
  obtain ⟨a, ha⟩ := (Fact.out : AlternatingRankSumBasicProperties).1 _ fA
  obtain ⟨b, hb⟩ := (Fact.out : AlternatingRankSumBasicProperties).1 _ fB
  have he : A ∩ B = ∅ := hd.inter_eq
  have h0 : HasAlternatingRankSum ↥(A ∩ B) 0 := by
    rw [he]; exact (Fact.out : AlternatingRankSumBasicProperties).2.2.2.2.2 _
  obtain ⟨d, hd', -⟩ := ((Fact.out : AlternatingRankSumOpenUnionFormula) Y A B hA hB).1 a b 0 ha hb h0
  exact ⟨d, hd'⟩

theorem hasFiniteHomology_of_eq_empty [Fact AlternatingRankSumBasicProperties] {A : Set Y} (h : A = ∅) : HasFiniteHomology ↥A := by
  subst h
  obtain ⟨d, hd, -⟩ := (Fact.out : AlternatingRankSumBasicProperties).2.2.2.2.2 ↥(∅ : Set Y)
  exact ⟨d, hd⟩

def circleOfNeZero (z : ℂ) (hz : z ≠ 0) : Circle :=
  ⟨z / (‖z‖ : ℂ), by
    show z / (‖z‖ : ℂ) ∈ Metric.sphere (0 : ℂ) 1
    rw [mem_sphere_zero_iff_norm, norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 hz)]⟩

@[simp] theorem coe_circleOfNeZero (z : ℂ) (hz : z ≠ 0) : (circleOfNeZero z hz : ℂ) = z / (‖z‖ : ℂ) := rfl

theorem continuous_circleOfNeZero {f : X → ℂ} (hf : Continuous f) (h : ∀ x, f x ≠ 0) :
    Continuous fun x => circleOfNeZero (f x) (h x) := by
  apply Continuous.subtype_mk
  exact hf.div (Complex.continuous_ofReal.comp (continuous_norm.comp hf))
    (fun x => by simpa using h x)

theorem logNorm_exp_mul_circle (ρ : ℝ) (u : Circle) : logNorm ((Real.exp ρ : ℂ) * u) = ρ := by
  simp [logNorm, Circle.norm_coe]

theorem exp_logNorm_mul_circleOfNeZero (z : ℂ) (hz : z ≠ 0) : (Real.exp (logNorm z) : ℂ) * (circleOfNeZero z hz : ℂ) = z := by
  simp only [logNorm, coe_circleOfNeZero, Real.exp_log (norm_pos_iff.2 hz)]
  field_simp [Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz)]

theorem circleOfNeZero_exp_mul_circle (ρ : ℝ) (u : Circle) (h : (Real.exp ρ : ℂ) * u ≠ 0) :
    circleOfNeZero ((Real.exp ρ : ℂ) * u) h = u := by
  apply Circle.ext
  simp only [coe_circleOfNeZero, norm_mul, Complex.norm_real, Circle.norm_coe, Real.norm_eq_abs, Real.abs_exp, mul_one]
  have : (Real.exp ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.exp_pos ρ).ne'
  field_simp

theorem continuousAt_logNorm {z : ℂ} (hz : z ≠ 0) : ContinuousAt logNorm z :=
  (continuous_norm.continuousAt).log (norm_ne_zero_iff.2 hz)

theorem logNorm_zero : logNorm 0 = 0 := by simp [logNorm]

def scaledLogNorm (s : ℝ) (z : ℂ) : ℝ := logNorm z / s

theorem scaledLogNorm_exp_mul_circle {s : ℝ} (hs : s ≠ 0) (ρ : ℝ) (u : Circle) :
    scaledLogNorm s ((Real.exp (s * ρ) : ℂ) * u) = ρ := by
  rw [scaledLogNorm, logNorm_exp_mul_circle]; field_simp

theorem exp_mul_scaledLogNorm_mul_circleOfNeZero {s : ℝ} (hs : s ≠ 0) (z : ℂ) (hz : z ≠ 0) :
    (Real.exp (s * scaledLogNorm s z) : ℂ) * (circleOfNeZero z hz : ℂ) = z := by
  rw [scaledLogNorm, mul_div_cancel₀ _ hs]; exact exp_logNorm_mul_circleOfNeZero z hz

theorem continuousAt_scaledLogNorm (s : ℝ) {z : ℂ} (hz : z ≠ 0) : ContinuousAt (scaledLogNorm s) z :=
  (continuousAt_logNorm hz).div_const s

theorem scaledLogNorm_circle_mul (s : ℝ) (u : Circle) (z : ℂ) : scaledLogNorm s ((u : ℂ) * z) = scaledLogNorm s z := by
  simp [scaledLogNorm, logNorm, Circle.norm_coe]

end RadialRegionHomology
end MonopoleEquations
