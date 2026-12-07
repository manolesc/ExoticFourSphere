import Mathlib
import MonopoleEquations.RadialAndCylinderGauges.RemovableSingularities
import MonopoleEquations.RadialAndCylinderGauges.UnitQuaternionLoopExtension
import MonopoleEquations.RadialAndCylinderGauges.UnitQuaternionLoopExpFactorization
open scoped Quaternion ContDiff
noncomputable section
namespace MonopoleEquations
namespace UnitQuaternionLoopExtension

lemma quaternion_star_mul_self_eq_one_iff_norm_eq_one (q : ℍ) : (star q * q = 1 ∧ q * star q = 1) ↔ ‖q‖ = 1 := by
  rw [Quaternion.star_mul_self, Quaternion.self_mul_star, and_self, ← Quaternion.coe_one,
    Quaternion.coe_inj, Quaternion.normSq_eq_norm_mul_self]
  constructor
  · intro h; nlinarith [norm_nonneg q]
  · intro h; rw [h, one_mul]

lemma complex_star_mul_self_eq_one_iff_norm_eq_one (z : ℂ) : (star z * z = 1 ∧ z * star z = 1) ↔ ‖z‖ = 1 := by
  rw [mul_comm (star z), and_self, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  constructor
  · intro h
    have h' : ‖z‖ ^ 2 = 1 := by exact_mod_cast h
    nlinarith [norm_nonneg z]
  · intro h; rw [h]; simp

lemma mem_unitary_gaugeAmbientAlgebra_iff (x : GaugeAmbientAlgebra 2 2) :
    x ∈ unitary (GaugeAmbientAlgebra 2 2) ↔ (∀ i, ‖x.1 i‖ = 1) ∧ ∀ j, ‖x.2 j‖ = 1 := by
  rw [Unitary.mem_iff]
  simp only [Prod.ext_iff, funext_iff, Prod.fst_mul, Prod.snd_mul,
    Prod.fst_star, Prod.snd_star, Pi.mul_apply, Pi.star_apply, Prod.fst_one, Prod.snd_one, Pi.one_apply]
  simp only [← quaternion_star_mul_self_eq_one_iff_norm_eq_one, ← complex_star_mul_self_eq_one_iff_norm_eq_one]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩; exact ⟨fun i => ⟨h1 i, h3 i⟩, fun j => ⟨h2 j, h4 j⟩⟩
  · rintro ⟨h1, h2⟩; exact ⟨⟨fun i => (h1 i).1, fun j => (h2 j).1⟩, fun i => (h1 i).2, fun j => (h2 j).2⟩

end UnitQuaternionLoopExtension
open UnitQuaternionLoopExtension PlanarFieldEquations

theorem periodicLoopNullhomotopicModTorus : PeriodicLoopNullhomotopicModTorus := by
  intro l hl hu hper
  have hq : ∀ i : Fin 2, ContDiff ℝ ∞ (fun θ => (l θ).1 i) := fun i =>
    (contDiff_apply ℝ ℍ i).comp (contDiff_fst.comp hl)
  have hc : ∀ j : Fin 2, ContDiff ℝ ∞ (fun θ => (l θ).2 j) := fun j =>
    (contDiff_apply ℝ ℂ j).comp (contDiff_snd.comp hl)
  have hqn : ∀ i θ, ‖(l θ).1 i‖ = 1 := fun i θ => ((mem_unitary_gaugeAmbientAlgebra_iff _).1 (hu θ)).1 i
  have hcn : ∀ j θ, ‖(l θ).2 j‖ = 1 := fun j θ => ((mem_unitary_gaugeAmbientAlgebra_iff _).1 (hu θ)).2 j
  choose Q hQs hQn hQp hQ0 hQ1 using fun i => exists_contDiff_unit_extension_of_periodic _ (hq i) (hqn i) (fun θ => by simp only [hper θ])
  choose a ψ hψs hψp hψe using fun j => exists_contDiff_periodic_exp_mul_exp_eq _ (hc j) (hcn j) (fun θ => by simp only [hper θ])
  have hCs : ∀ j, ContDiff ℝ ∞ (fun w : ℂ =>
      Complex.exp (((Real.smoothTransition w.re * ψ j w.im : ℝ) : ℂ) * Complex.I)) := by
    intro j
    exact Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.comp
      ((Real.smoothTransition.contDiff.comp Complex.reCLM.contDiff).mul
        ((hψs j).comp Complex.imCLM.contDiff))).mul contDiff_const)
  refine ⟨a 0, a 1, fun w => (fun i => Q i w,
    fun j => Complex.exp (((Real.smoothTransition w.re * ψ j w.im : ℝ) : ℂ) * Complex.I)), ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · exact (ContDiff.prodMk (contDiff_pi.2 fun i => hQs i) (contDiff_pi.2 hCs)).contDiffOn
  · intro w _
    rw [mem_unitary_gaugeAmbientAlgebra_iff]
    refine ⟨fun i => hQn i w, fun j => ?_⟩
    rw [Complex.norm_exp_ofReal_mul_I]
  · intro w
    simp only [Prod.mk.injEq]
    refine ⟨funext fun i => hQp i w, funext fun j => ?_⟩
    simp [hψp]
  · intro w hw
    have h0 : Real.smoothTransition w.re = 0 := Real.smoothTransition.zero_of_nonpos hw
    refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
    · simp [hQ0 i w hw]
    · simp [h0]
  · intro w hw
    have h1 : Real.smoothTransition w.re = 1 := Real.smoothTransition.one_of_one_le hw
    refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
    · fin_cases i <;> simp [torusExp, quaternionExpJ, quaternionMk, hQ1 _ w hw] <;> exact mul_one _
    · fin_cases j <;> simp [torusExp, h1] <;> simpa using hψe _ w.im

instance instFactPeriodicLoopNullhomotopicModTorus : Fact PeriodicLoopNullhomotopicModTorus := ⟨periodicLoopNullhomotopicModTorus⟩

end MonopoleEquations
