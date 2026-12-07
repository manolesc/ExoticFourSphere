import MonopoleEquations.GaugeRepresentations.UnitChargeBlocks
import MonopoleEquations.GaugeRepresentations.ActionKernel
import MonopoleEquations.GaugeRepresentations.QuaternionConjugationRotation
import MonopoleEquations.GaugeRepresentations.GaugeAlgebraAdjointAction
open scoped Quaternion RealInnerProductSpace
noncomputable section
namespace MonopoleEquations
namespace ActionKernelUpToSign

theorem eq_zero_of_crossProduct_eq_zero (v x y : Fin 3 → ℝ) (hx : crossProduct v x = 0) (hy : crossProduct v y = 0)
    (h : crossProduct x y ≠ 0) : v = 0 := by
  have e : ∀ i k, v i * crossProduct x y k = x i * crossProduct v y k - y i * crossProduct v x k -
      (if i = k then ∑ m, x m * crossProduct v y m else 0) := by
    intro i k
    fin_cases i <;> fin_cases k <;> simp [crossProduct, Fin.sum_univ_three] <;> ring
  obtain ⟨k, hk⟩ := Function.ne_iff.1 h
  funext i
  have := e i k
  simp [hx, hy] at this
  rcases this with h' | h'
  · exact h'
  · exact absurd h' hk

theorem crossProduct_imCoords_eq_zero_of_commute (g : ℍ) (x : Fin 3 → ℝ) (h : g * imaginaryQuaternion x = imaginaryQuaternion x * g) :
    crossProduct (imCoords g) x = 0 := by
  have h1 := congrArg (fun q : ℍ => q.imI) h
  have h2 := congrArg (fun q : ℍ => q.imJ) h
  have h3 := congrArg (fun q : ℍ => q.imK) h
  simp [imaginaryQuaternion] at h1 h2 h3
  funext k
  fin_cases k <;> simp [crossProduct, imCoords] <;> linarith

theorem eq_re_of_imCoords_eq_zero (g : ℍ) (h : imCoords g = 0) : g = (g.re : ℍ) := by
  have h1 := congrFun h 0
  have h2 := congrFun h 1
  have h3 := congrFun h 2
  simp [imCoords] at h1 h2 h3
  ext <;> simp [h1, h2, h3]

end ActionKernelUpToSign
open ActionKernelUpToSign ActionKernel QuaternionStarNorm

theorem quaternionCentralizerIsReal : QuaternionCentralizerIsReal := by
  intro g x y hxy hx hy
  exact ⟨g.re, eq_re_of_imCoords_eq_zero g (eq_zero_of_crossProduct_eq_zero _ x y (crossProduct_imCoords_eq_zero_of_commute g x hx) (crossProduct_imCoords_eq_zero_of_commute g y hy) hxy)⟩

namespace ActionKernelUpToSign
open QuaternionStarNorm
theorem eq_re_of_commute_imaginaryUnits (p : ℍ) (h0 : p * imaginaryUnits 0 = imaginaryUnits 0 * p) (h1 : p * imaginaryUnits 1 = imaginaryUnits 1 * p) : p = (p.re : ℍ) := by
  have e0 : imaginaryQuaternion ![1, 0, 0] = imaginaryUnits 0 := by ext <;> simp [imaginaryQuaternion, imaginaryUnits]
  have e1 : imaginaryQuaternion ![0, 1, 0] = imaginaryUnits 1 := by ext <;> simp [imaginaryQuaternion, imaginaryUnits]
  have hc : crossProduct (![1, 0, 0] : Fin 3 → ℝ) ![0, 1, 0] ≠ 0 := by
    intro h; have := congrFun h 2; simp [crossProduct] at this
  rw [← e0] at h0; rw [← e1] at h1
  obtain ⟨c, hc'⟩ := quaternionCentralizerIsReal p _ _ hc h0 h1
  rw [hc']; simp

theorem mul_comm_of_mul_mul_eq_self {M : Type*} [Monoid M] {p x q : M} (h : p * x * q = x) (hq : q * p = 1) :
    p * x = x * p := by
  calc p * x = p * x * (q * p) := by rw [hq, mul_one]
    _ = (p * x * q) * p := by simp only [mul_assoc]
    _ = x * p := by rw [h]

theorem isSign_re_of_norm_eq_one {p : ℍ} (hp : ‖p‖ = 1) (h : p = (p.re : ℍ)) : IsSign p.re := by
  apply isSign_of_mul_self_eq_one
  have := quaternion_norm_sq_eq_coords p
  rw [hp] at this
  have h1 := congrArg (fun q : ℍ => q.imI) h
  have h2 := congrArg (fun q : ℍ => q.imJ) h
  have h3 := congrArg (fun q : ℍ => q.imK) h
  simp at h1 h2 h3
  rw [h1, h2, h3] at this; linarith
end ActionKernelUpToSign

theorem leftRightMulMatrixEqOneIff : LeftRightMulMatrixEqOneIff := by
  intro p p' hp hp'
  constructor
  · intro h
    have key : ∀ n, p * quaternionBasis n * star p' = quaternionBasis n := by
      intro n
      have hc : ∀ m, quaternionCoords (p * quaternionBasis n * star p') m = if m = n then 1 else 0 := fun m => h m n
      rw [eq_sum_quaternionCoords_smul_quaternionBasis (p * quaternionBasis n * star p')]
      simp [hc]
    have q0 : quaternionBasis 0 = 1 := by ext <;> simp [quaternionBasis]
    have q1 : quaternionBasis 1 = imaginaryUnits 0 := by ext <;> simp [quaternionBasis, imaginaryUnits]
    have q2 : quaternionBasis 2 = imaginaryUnits 1 := by ext <;> simp [quaternionBasis, imaginaryUnits]
    have hpp : p * star p' = 1 := by simpa [q0] using key 0
    have hsp' : star p' * p' = 1 := (quaternion_star_mul_self_eq_one_iff_norm p').2 hp'
    have hpe : p = p' := by
      calc p = p * (star p' * p') := by rw [hsp', mul_one]
        _ = (p * star p') * p' := by rw [mul_assoc]
        _ = p' := by rw [hpp, one_mul]
    have k1 := key 1
    have k2 := key 2
    rw [← hpe, q1] at k1
    rw [← hpe, q2] at k2
    rw [← hpe]
    have hsp : star p * p = 1 := (quaternion_star_mul_self_eq_one_iff_norm p).2 hp
    have hr := eq_re_of_commute_imaginaryUnits p (mul_comm_of_mul_mul_eq_self k1 hsp) (mul_comm_of_mul_mul_eq_self k2 hsp)
    exact ⟨p.re, isSign_re_of_norm_eq_one hp hr, hr, hr⟩
  · rintro ⟨e, he, rfl, rfl⟩ m n
    rw [leftRightMulMatrix_ofReal, mul_self_eq_one_of_isSign he]

theorem unitaryCentreAndAdjointKernel : UnitaryCentreAndAdjointKernel := by
  intro r s g hg
  have hu := (mem_unitary_iff g).1 hg
  have step : (∀ a, g.1 a * imaginaryUnits 0 = imaginaryUnits 0 * g.1 a ∧ g.1 a * imaginaryUnits 1 = imaginaryUnits 1 * g.1 a) →
      ∃ e z, (∀ a, IsSign (e a)) ∧ (∀ b, ‖z b‖ = 1) ∧ g = centralElement e z := fun H =>
    ⟨fun a => (g.1 a).re, g.2, fun a => isSign_re_of_norm_eq_one (hu.1 a) (eq_re_of_commute_imaginaryUnits _ (H a).1 (H a).2), hu.2,
      Prod.ext (funext fun a => by simp only [centralElement]; exact eq_re_of_commute_imaginaryUnits _ (H a).1 (H a).2) (by simp [centralElement])⟩
  have cenComm : ∀ (e : Fin r → ℝ) (z : Fin s → ℂ) (h : GaugeAmbientAlgebra r s), centralElement e z * h = h * centralElement e z := by
    intro e z h
    refine Prod.ext (funext fun a => ?_) (funext fun b => ?_)
    · show (e a : ℍ) * h.1 a = h.1 a * (e a : ℍ)
      rw [Quaternion.coe_mul_eq_smul, Quaternion.mul_coe_eq_smul]
    · show z b * h.2 b = h.2 b * z b
      exact mul_comm _ _
  have test : ∀ (a : Fin r) (k : Fin 3), (∀ h : GaugeAmbientAlgebra r s, g * h = h * g) → g.1 a * imaginaryUnits k = imaginaryUnits k * g.1 a := by
    intro a k H
    have := congrArg (fun x : GaugeAmbientAlgebra r s => x.1 a) (H (Pi.single a (imaginaryUnits k), 0))
    simpa using this
  have part1 : (∀ h, g * h = h * g) ↔ ∃ e z, (∀ a, IsSign (e a)) ∧ (∀ b, ‖z b‖ = 1) ∧ g = centralElement e z :=
    ⟨fun H => step fun a => ⟨test a 0 H, test a 1 H⟩, fun ⟨e, z, _, _, he⟩ => by rw [he]; exact cenComm e z⟩
  refine ⟨part1, ?_⟩
  constructor
  · intro hAd
    apply part1.2
    apply step
    intro a
    have conj : ∀ k, g.1 a * imaginaryUnits k * star (g.1 a) = imaginaryUnits k := by
      intro k
      have hs : star ((Pi.single a (imaginaryUnits k), 0) : GaugeAmbientAlgebra r s) = -((Pi.single a (imaginaryUnits k), 0) : GaugeAmbientAlgebra r s) := by
        refine Prod.ext (funext fun b => ?_) (funext fun b => ?_)
        · by_cases hb : b = a
          · subst hb; simp [star_imaginaryUnits]
          · simp [hb]
        · simp
      have e1 := congrArg InfinitesimalGaugeAlgebra.toGaugeAlgebra (congrArg (fun f => f (InfinitesimalGaugeAlgebra.ofGaugeAlgebra ((Pi.single a (imaginaryUnits k), 0) : GaugeAmbientAlgebra r s))) hAd)
      simp only [InfinitesimalGaugeAlgebra.toGaugeAlgebra_adjointAction, ContinuousLinearMap.one_apply, InfinitesimalGaugeAlgebra.toGaugeAlgebra_ofGaugeAlgebra_of_star_eq_neg hs] at e1
      have := congrArg (fun x : GaugeAmbientAlgebra r s => x.1 a) e1
      simpa using this
    have hs := (quaternion_star_mul_self_eq_one_iff_norm (g.1 a)).2 (hu.1 a)
    exact ⟨mul_comm_of_mul_mul_eq_self (conj 0) hs, mul_comm_of_mul_mul_eq_self (conj 1) hs⟩
  · intro H
    ext1 ξ
    apply InfinitesimalGaugeAlgebra.toGaugeAlgebra_injective
    rw [InfinitesimalGaugeAlgebra.toGaugeAlgebra_adjointAction, ContinuousLinearMap.one_apply, H, mul_assoc, Unitary.mul_star_self_of_mem hg, mul_one]

instance instFactLeftRightMulMatrixEqOneIff : Fact LeftRightMulMatrixEqOneIff := ⟨leftRightMulMatrixEqOneIff⟩
instance instFactUnitaryCentreAndAdjointKernel : Fact UnitaryCentreAndAdjointKernel := ⟨unitaryCentreAndAdjointKernel⟩

end MonopoleEquations
