import MonopoleEquations.BubbleTreeModels.FibredBundleSection
open scoped ContDiff Topology
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations

namespace RealSignOfMulPos

theorem sign_eq_sign_of_mul_pos {a b : ℝ} (h : 0 < a * b) : SignType.sign a = SignType.sign b := by
  rcases pos_and_pos_or_neg_and_neg_of_mul_pos h with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · rw [sign_pos ha, sign_pos hb]
  · rw [sign_neg ha, sign_neg hb]

theorem eq_sign_mul_abs_of_mul_pos {a b : ℝ} (h : 0 < a * b) : a = (SignType.sign b : ℝ) * |a| := by
  rw [← sign_eq_sign_of_mul_pos h, sign_mul_abs]

end RealSignOfMulPos

open RealSignOfMulPos in
theorem localDegreeIntegralFormula_holds : LocalDegreeIntegralFormula := by
  intro r U G x₀ hU hx₀ hG hG0 hdet
  set d₀ := (fderiv ℝ G x₀).det with hd₀
  have hGat : ContDiffAt ℝ ∞ G x₀ := hG.contDiffAt (hU.mem_nhds hx₀)
  have hstrict : HasStrictFDerivAt G
      ((fderiv ℝ G x₀).toContinuousLinearEquivOfDetNeZero hdet : StandardInnerSpace r →L[ℝ] StandardInnerSpace r) x₀ := by
    rw [ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero]
    exact hGat.hasStrictFDerivAt (by simp)
  set e := hstrict.toOpenPartialHomeomorph G with he
  have hecoe : (e : StandardInnerSpace r → StandardInnerSpace r) = G := hstrict.toOpenPartialHomeomorph_coe
  have hcont : ContinuousOn (fun x => (fderiv ℝ G x).det * d₀) U :=
    (ContinuousLinearMap.continuous_det.comp_continuousOn
      (hG.continuousOn_fderiv_of_isOpen hU (by simp))).mul continuousOn_const
  set V := e.source ∩ (U ∩ (fun x => (fderiv ℝ G x).det * d₀) ⁻¹' Ioi 0) with hVdef
  have hV : IsOpen V := e.open_source.inter (hcont.isOpen_inter_preimage hU isOpen_Ioi)
  have hx₀V : x₀ ∈ V :=
    ⟨hstrict.mem_toOpenPartialHomeomorph_source, hx₀, show 0 < d₀ * d₀ from mul_self_pos.2 hdet⟩
  obtain ⟨ρ₁, hρ₁, hball⟩ := Metric.isOpen_iff.1 hV x₀ hx₀V
  refine ⟨ρ₁ / 2, by positivity, fun ρ hρ => ?_⟩
  have hsub : closedBall x₀ ρ ⊆ V :=
    (closedBall_subset_closedBall hρ.2).trans ((closedBall_subset_ball (by linarith)).trans hball)
  have hbsub : ball x₀ ρ ⊆ V := ball_subset_closedBall.trans hsub
  refine ⟨fun x hx => (hsub hx).2.1, ?_⟩
  have himg : IsOpen (G '' ball x₀ ρ) := by
    have := e.isOpen_image_of_subset_source isOpen_ball (fun x hx => (hbsub hx).1)
    rwa [hecoe] at this
  have h0 : (0 : StandardInnerSpace r) ∈ G '' ball x₀ ρ := ⟨x₀, mem_ball_self hρ.1, hG0⟩
  obtain ⟨c, hc, hcb⟩ := Metric.isOpen_iff.1 himg 0 h0
  refine ⟨c, hc, ?_, ?_⟩
  · intro x hx hGx
    refine e.injOn (hsub hx).1 hx₀V.1 ?_
    rw [hecoe, hGx, hG0]
  · intro τ _ hsupp
    have hderiv : ∀ x ∈ ball x₀ ρ, HasFDerivWithinAt G (fderiv ℝ G x) (ball x₀ ρ) x := fun x hx =>
      ((hG.contDiffAt (hU.mem_nhds (hbsub hx).2.1)).differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt
    have hinj : InjOn G (ball x₀ ρ) := by
      have := e.injOn.mono (fun x hx => (hbsub hx).1 : ball x₀ ρ ⊆ e.source)
      rwa [hecoe] at this
    have hcv := integral_image_eq_integral_abs_det_fderiv_smul volume measurableSet_ball hderiv hinj τ
    have hsign : EqOn (fun x => τ (G x) * (fderiv ℝ G x).det)
        (fun x => (SignType.sign d₀ : ℝ) * (|(fderiv ℝ G x).det| • τ (G x))) (ball x₀ ρ) := by
      intro x hx
      have hpos : 0 < (fderiv ℝ G x).det * d₀ := (hbsub hx).2.2
      simp only [smul_eq_mul]
      nth_rewrite 1 [eq_sign_mul_abs_of_mul_pos hpos]
      ring
    rw [setIntegral_congr_fun measurableSet_ball hsign, integral_const_mul, ← hcv,
      setIntegral_eq_integral_of_forall_compl_eq_zero]
    intro v hv
    by_contra h
    exact hv (hcb (hsupp h))

instance instFactLocalDegreeIntegralFormula : Fact LocalDegreeIntegralFormula := ⟨localDegreeIntegralFormula_holds⟩

end MonopoleEquations
