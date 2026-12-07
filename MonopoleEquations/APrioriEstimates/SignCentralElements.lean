import MonopoleEquations.APrioriEstimates.InfinitesimalStabilizerNearOrbit
import MonopoleEquations.APrioriEstimates.GaugeTransformRealPart
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations.NearOrbitStabilizer
open MonopoleEquations

theorem snd_snd_mem_unitary {k : SpinGaugeMonoid 2 2} (hk : k ∈ unitary (SpinGaugeMonoid 2 2)) : k.2.2 ∈ unitary (GaugeAmbientAlgebra 2 2) := by
  rw [Unitary.mem_iff] at hk ⊢
  exact ⟨congrArg (fun k : SpinGaugeMonoid 2 2 => k.2.2) hk.1, congrArg (fun k : SpinGaugeMonoid 2 2 => k.2.2) hk.2⟩

theorem re_mul_comm (p q : ℍ) : (p * q).re = (q * p).re := by
  simp [Quaternion.re_mul]; ring

theorem re_star_mul_mul_eq_of_mem_unitary {k : GaugeAmbientAlgebra 2 2} (hk : k ∈ unitary (GaugeAmbientAlgebra 2 2)) (h : GaugeAmbientAlgebra 2 2) :
    (∀ j, quaternionRe j (star k * h * k) = quaternionRe j h) ∧ ∀ b, circleRe b (star k * h * k) = circleRe b h := by
  have e := Unitary.mul_star_self_of_mem hk
  refine ⟨fun j => ?_, fun b => ?_⟩
  · have ej : k.1 j * star (k.1 j) = 1 := congrFun (congrArg Prod.fst e) j
    simp only [quaternionRe_apply, Prod.fst_mul, Prod.fst_star, Pi.mul_apply, Pi.star_apply]
    rw [re_mul_comm, ← mul_assoc, ej, one_mul]
  · have eb : k.2 b * star (k.2 b) = 1 := congrFun (congrArg Prod.snd e) b
    simp only [circleRe_apply, Prod.snd_mul, Prod.snd_star, Pi.mul_apply, Pi.star_apply]
    rw [mul_comm, ← mul_assoc, eb, one_mul]

theorem sq_eq_one_of_isSign {e : ℝ} (he : IsSign e) : e ^ 2 = 1 := by rcases he with rfl | rfl <;> norm_num

theorem abs_eq_one_of_isSign {e : ℝ} (he : IsSign e) : |e| = 1 := by rcases he with rfl | rfl <;> norm_num

theorem quaternion_eq_of_norm_eq_one_of_re_eq {p : ℍ} (hp : ‖p‖ = 1) {e : ℝ} (he : IsSign e) (h : p.re = e) : p = (e : ℍ) := by
  have hs := quaternion_norm_sq_eq_coords p
  rw [hp, h, sq_eq_one_of_isSign he] at hs
  have h1 : p.imI = 0 := by nlinarith [sq_nonneg p.imI, sq_nonneg p.imJ, sq_nonneg p.imK]
  have h2 : p.imJ = 0 := by nlinarith [sq_nonneg p.imI, sq_nonneg p.imJ, sq_nonneg p.imK]
  have h3 : p.imK = 0 := by nlinarith [sq_nonneg p.imI, sq_nonneg p.imJ, sq_nonneg p.imK]
  ext <;> simp [h, h1, h2, h3]

theorem complex_eq_of_norm_eq_one_of_re_eq {z : ℂ} (hz : ‖z‖ = 1) {e : ℝ} (he : IsSign e) (h : z.re = e) : z = (e : ℂ) := by
  have hs := Complex.sq_norm z
  rw [hz, Complex.normSq_apply, h] at hs
  have he2 := sq_eq_one_of_isSign he
  have h1 : z.im = 0 := by nlinarith [sq_nonneg z.im]
  apply Complex.ext <;> simp [h, h1]

theorem isIneffectiveCentral_centralElement_of_isSign [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary] [Fact BifundamentalDoubletFirstRepKernel] [Fact UnitaryCentreAndAdjointKernel] [Fact LeftRightMulIsDoubleCover] {e₁ e₂ : ℝ} (h₁ : IsSign e₁)
    (h₂ : IsSign e₂) : bifundamentalDoubletFirstRep.IsIneffectiveCentral ((1, 1, centralElement ![e₁, e₂] ![e₁, e₁]) : SpinGaugeMonoid 2 2) := by
  have hV : bifundamentalDoubletFirstRep.IsQuaternionicUnitary := (Fact.out : BifundamentalDoubletFirstRepIsQuaternionicUnitary)
  have hz : centralElement ![e₁, e₂] ![(e₁ : ℂ), e₁] ∈ unitary (GaugeAmbientAlgebra 2 2) := by
    rw [mem_unitary_iff]
    refine ⟨fun a => ?_, fun b => ?_⟩
    · fin_cases a <;> simp [centralElement, Quaternion.norm_coe, abs_eq_one_of_isSign h₁, abs_eq_one_of_isSign h₂]
    · fin_cases b <;> simp [centralElement, Complex.norm_real, abs_eq_one_of_isSign h₁]
  have hsg : ∀ a, IsSign (![e₁, e₂] a) := fun a => by fin_cases a <;> simpa
  have hcen : ∀ h, centralElement ![e₁, e₂] ![(e₁ : ℂ), e₁] * h = h * centralElement ![e₁, e₂] ![(e₁ : ℂ), e₁] :=
    ((Fact.out : UnitaryCentreAndAdjointKernel) 2 2 _ hz).1.2 ⟨_, _, hsg, fun b => by fin_cases b <;> simp [Complex.norm_real, abs_eq_one_of_isSign h₁], rfl⟩
  have hact : bifundamentalDoubletFirstRep.groupAction (centralElement ![e₁, e₂] ![(e₁ : ℂ), e₁]) = 1 :=
    ((Fact.out : BifundamentalDoubletFirstRepKernel) _ hz).2 ⟨e₁, e₂, h₁, h₂, rfl⟩
  have hu := Unitary.mem_iff.1 hz
  refine ⟨?_, fun k => ?_, ?_, ?_, ?_⟩
  · rw [Unitary.mem_iff]
    simp [Prod.ext_iff, hu.1, hu.2]
  · simp [Prod.ext_iff, hcen]
  · exact (Fact.out : LeftRightMulIsDoubleCover).2.1
  · simp [QuaternionicRepresentation.positiveAction, hV.quaternionMul_one, hact]
  · simp [QuaternionicRepresentation.negativeAction, hV.quaternionMul_one, hact]

end MonopoleEquations.NearOrbitStabilizer
