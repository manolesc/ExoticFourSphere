import Mathlib
import MonopoleEquations.GaugeRepresentations.GaugeAlgebraAndRepresentations
open scoped Quaternion RealInnerProductSpace ContDiff
noncomputable section
namespace MonopoleEquations.SmallStabilizerLogarithm
variable {r s : ℕ}

def realPart (h : GaugeAmbientAlgebra r s) : GaugeAmbientAlgebra r s := (fun i => ((h.1 i).re : ℍ), fun j => ((h.2 j).re : ℂ))

def centralOfReal (c : GaugeFactor r s → ℝ) : GaugeAmbientAlgebra r s := (fun i => ((c (Sum.inl i) : ℝ) : ℍ), fun j => ((c (Sum.inr j) : ℝ) : ℂ))

theorem ofGaugeAlgebra_inl (g : GaugeAmbientAlgebra r s) (i : Fin r) (k : Fin 3) :
    InfinitesimalGaugeAlgebra.ofGaugeAlgebra g (Sum.inl (i, k)) = imCoords (g.1 i) k := rfl
theorem ofGaugeAlgebra_inr (g : GaugeAmbientAlgebra r s) (j : Fin s) : InfinitesimalGaugeAlgebra.ofGaugeAlgebra g (Sum.inr j) = (g.2 j).im := rfl
theorem toGaugeAlgebra_fst (ξ : InfinitesimalGaugeAlgebra r s) (i : Fin r) : (InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ).1 i = imaginaryQuaternion fun k => ξ (Sum.inl (i, k)) := rfl
theorem toGaugeAlgebra_snd (ξ : InfinitesimalGaugeAlgebra r s) (j : Fin s) : (InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ).2 j = ⟨0, ξ (Sum.inr j)⟩ := rfl

theorem realPart_mul_eq_mul_realPart (h k : GaugeAmbientAlgebra r s) : realPart h * k = k * realPart h := by
  refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
  · exact Quaternion.coe_commutes _ _
  · exact mul_comm _ _

theorem centralOfReal_mul_eq_mul_centralOfReal (c : GaugeFactor r s → ℝ) (k : GaugeAmbientAlgebra r s) : centralOfReal c * k = k * centralOfReal c := by
  refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
  · exact Quaternion.coe_commutes _ _
  · exact mul_comm _ _

theorem toGaugeAlgebra_ofGaugeAlgebra (h : GaugeAmbientAlgebra r s) : InfinitesimalGaugeAlgebra.toGaugeAlgebra (InfinitesimalGaugeAlgebra.ofGaugeAlgebra h) = h - realPart h := by
  refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
  · show imaginaryQuaternion (fun k => imCoords (h.1 i) k) = h.1 i - ((h.1 i).re : ℍ)
    ext <;> simp [imaginaryQuaternion, imCoords]
  · show (⟨0, (h.2 j).im⟩ : ℂ) = h.2 j - ((h.2 j).re : ℂ)
    apply Complex.ext <;> simp

theorem ofGaugeAlgebra_realPart (h : GaugeAmbientAlgebra r s) : InfinitesimalGaugeAlgebra.ofGaugeAlgebra (realPart h) = 0 := by
  ext (⟨i, k⟩ | j)
  · rw [ofGaugeAlgebra_inl]; fin_cases k <;> simp [imCoords, realPart]
  · rw [ofGaugeAlgebra_inr]; simp [realPart]

theorem realPart_mul_comm (x y : GaugeAmbientAlgebra r s) : realPart (x * y) = realPart (y * x) := by
  refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
  · show (((x.1 i * y.1 i).re : ℝ) : ℍ) = (((y.1 i * x.1 i).re : ℝ) : ℍ)
    congr 1; simp only [Quaternion.re_mul]; ring
  · show (((x.2 j * y.2 j).re : ℝ) : ℂ) = (((y.2 j * x.2 j).re : ℝ) : ℂ)
    rw [mul_comm]

theorem realPart_unitary_conj {K : GaugeAmbientAlgebra r s} (hK : K ∈ unitary (GaugeAmbientAlgebra r s)) (h : GaugeAmbientAlgebra r s) :
    realPart (K * h * star K) = realPart h := by
  rw [realPart_mul_comm, ← mul_assoc, Unitary.star_mul_self_of_mem hK, one_mul]

theorem realPart_sub (x y : GaugeAmbientAlgebra r s) : realPart (x - y) = realPart x - realPart y := by
  refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
  · simp [realPart]
  · simp [realPart]

theorem realPart_centralOfReal_mul (c : GaugeFactor r s → ℝ) (h : GaugeAmbientAlgebra r s) : realPart (centralOfReal c * h) = centralOfReal c * realPart h := by
  refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
  · show (((((c (Sum.inl i) : ℝ) : ℍ) * h.1 i).re : ℝ) : ℍ) = ((c (Sum.inl i) : ℝ) : ℍ) * ((h.1 i).re : ℍ)
    rw [← Quaternion.coe_mul]; congr 1; simp
  · show (((((c (Sum.inr j) : ℝ) : ℂ) * h.2 j).re : ℝ) : ℂ) = ((c (Sum.inr j) : ℝ) : ℂ) * ((h.2 j).re : ℂ)
    rw [← Complex.ofReal_mul]; congr 1; simp

theorem ofGaugeAlgebra_unitary_conj {K : GaugeAmbientAlgebra r s} (hK : K ∈ unitary (GaugeAmbientAlgebra r s)) (h : GaugeAmbientAlgebra r s) :
    InfinitesimalGaugeAlgebra.ofGaugeAlgebra (K * h * star K) = InfinitesimalGaugeAlgebra.adjointAction K (InfinitesimalGaugeAlgebra.ofGaugeAlgebra h) := by
  have e : h = InfinitesimalGaugeAlgebra.toGaugeAlgebra (InfinitesimalGaugeAlgebra.ofGaugeAlgebra h) + realPart h := by rw [toGaugeAlgebra_ofGaugeAlgebra]; abel
  have e2 : K * realPart h * star K = realPart h := by
    rw [← realPart_mul_eq_mul_realPart, mul_assoc, Unitary.mul_star_self_of_mem hK, mul_one]
  show _ = InfinitesimalGaugeAlgebra.ofGaugeAlgebra (K * InfinitesimalGaugeAlgebra.toGaugeAlgebra (InfinitesimalGaugeAlgebra.ofGaugeAlgebra h) * star K)
  conv_lhs => rw [e]
  rw [mul_add, add_mul, map_add, e2, ofGaugeAlgebra_realPart, add_zero]

end MonopoleEquations.SmallStabilizerLogarithm
