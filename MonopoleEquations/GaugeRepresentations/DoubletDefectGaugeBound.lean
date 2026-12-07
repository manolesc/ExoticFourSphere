import MonopoleEquations.GaugeRepresentations.QuaternionicRepresentationFacts
import MonopoleEquations.GaugeRepresentations.ParallelNormalFormMomentMap
import MonopoleEquations.RadialAndCylinderGauges.DbarEstimatesAndGauges
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open Metric
noncomputable section
namespace MonopoleEquations.PointwiseGaugeDefect
open FirstRepNormalFormClassification PlanarFieldEquations

theorem eq_zero_of_mul_coords_eq_zero_of_orthogonal {y c a0 a1 a2 b0 b1 b2 : ℝ} (hc : c ≠ 0) (h0 : a0 ^ 2 + a1 ^ 2 + a2 ^ 2 = c ^ 2)
    (h1 : b0 ^ 2 + b1 ^ 2 + b2 ^ 2 = c ^ 2) (h01 : a0 * b0 + a1 * b1 + a2 * b2 = 0)
    (e1 : y * a1 = 0) (e2 : y * a2 = 0) (e3 : y * b1 = 0) (e4 : y * b2 = 0) : y = 0 := by
  by_contra hy
  have u1 := (mul_eq_zero.1 e1).resolve_left hy
  have u2 := (mul_eq_zero.1 e2).resolve_left hy
  have u3 := (mul_eq_zero.1 e3).resolve_left hy
  have u4 := (mul_eq_zero.1 e4).resolve_left hy
  subst u1 u2 u3 u4
  have hab : a0 * b0 = 0 := by linarith
  have hc2 : c ^ 2 * c ^ 2 = 0 := by
    calc c ^ 2 * c ^ 2 = (a0 ^ 2 + 0 ^ 2 + 0 ^ 2) * (b0 ^ 2 + 0 ^ 2 + 0 ^ 2) := by rw [h0, h1]
      _ = (a0 * b0) ^ 2 := by ring
      _ = 0 := by rw [hab]; ring
  exact hc (pow_eq_zero_iff two_ne_zero |>.1 (mul_self_eq_zero.1 hc2))

theorem eq_zero_of_infinitesimalAction_firstRepNormalForm_eq_zero {c : ℝ} {d : Fin 2 → Fin 3 → ℝ} (hc : c ≠ 0) (h0 : ∑ k, d 0 k ^ 2 = c ^ 2)
    (h1 : ∑ k, d 1 k ^ 2 = c ^ 2) (h01 : ∑ k, d 0 k * d 1 k = 0) {η : InfinitesimalGaugeAlgebra 2 2}
    (h : bifundamentalDoubletFirstRep.infinitesimalAction η (firstRepNormalForm c d) = 0) : η = 0 := by
  obtain ⟨hR1, hR2⟩ := MonopoleEquations.QuaternionicRepresentationFacts.bifundamentalDoubletFirstRepInfinitesimalActionEq η (firstRepNormalForm c d)
  have x0 := congrArg (fun v => v (.inr 0)) h
  have x1 := congrArg (fun v => v (.inr 1)) h
  simp only [hR2, doubletAction, firstRepNormalForm_inr, PiLp.zero_apply, Quaternion.ext_iff] at x0 x1
  simp [InfinitesimalGaugeAlgebra.spComponent, complexMulMatrix, Fin.sum_univ_two] at x0 x1
  have hx : ∀ j, η (.inl (0, j)) = 0 := by
    intro j; fin_cases j
    · exact x0.1.resolve_left hc
    · exact x0.2.1.resolve_left hc
    · exact x0.2.2.resolve_left hc
  have hφ : η (.inr 1) = 0 := x1.resolve_right hc
  have hs : η.spComponent 0 = 0 := by ext <;> simp [InfinitesimalGaugeAlgebra.spComponent, hx]
  have e : ∀ i, bifundamentalAction 0 (η.spComponent 1) (η (.inr 0)) (fun j => firstRepNormalForm c d (.inl j)) i = 0 := by
    intro i; have := hR1 i; rw [hs, h] at this; simpa using this.symm
  have r := fun a k => Quaternion.ext_iff.1 (e (a, k))
  have r00 := r 0 0
  have r01 := r 0 1
  have r02 := r 0 2
  have r10 := r 1 0
  have r11 := r 1 1
  have r12 := r 1 2
  simp [-mul_eq_zero, bifundamentalAction, firstRepNormalForm_inl, InfinitesimalGaugeAlgebra.spComponent, imCoords, imaginaryUnits, Fin.sum_univ_three, Fin.sum_univ_two, complexMulMatrix,
    Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul] at r00 r01 r02 r10 r11 r12
  simp only [Fin.sum_univ_three] at h0 h1 h01
  obtain ⟨a1, a2, a3⟩ := r00
  obtain ⟨a4, a5, a6⟩ := r01
  obtain ⟨a7, a8, a9⟩ := r02
  obtain ⟨b1, b2, b3⟩ := r10
  obtain ⟨b4, b5, b6⟩ := r11
  obtain ⟨b7, b8, b9⟩ := r12
  have hθ : η (.inr 0) = 0 := by
    by_contra hθ
    have u0 : d 0 0 = 0 := by
      have : η (.inr 0) * d 0 0 = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_left hθ
    have u1 : d 0 1 = 0 := by
      have : η (.inr 0) * d 0 1 = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_left hθ
    have u2 : d 0 2 = 0 := by
      have : η (.inr 0) * d 0 2 = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_left hθ
    rw [u0, u1, u2] at h0
    exact hc (pow_eq_zero_iff two_ne_zero |>.1 (by linarith))
  have y0 : η (.inl (1, 0)) = 0 :=
    eq_zero_of_mul_coords_eq_zero_of_orthogonal (a0 := d 0 0) (a1 := d 0 1) (a2 := d 0 2) (b0 := d 1 0) (b1 := d 1 1) (b2 := d 1 2) hc h0 h1 h01
      (by linarith) (by linarith) (by linarith) (by linarith)
  have y1 : η (.inl (1, 1)) = 0 :=
    eq_zero_of_mul_coords_eq_zero_of_orthogonal (a0 := d 0 1) (a1 := d 0 0) (a2 := d 0 2) (b0 := d 1 1) (b1 := d 1 0) (b2 := d 1 2) hc
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  have y2 : η (.inl (1, 2)) = 0 :=
    eq_zero_of_mul_coords_eq_zero_of_orthogonal (a0 := d 0 2) (a1 := d 0 0) (a2 := d 0 1) (b0 := d 1 2) (b1 := d 1 0) (b2 := d 1 1) hc
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  ext α
  rcases α with ⟨a, k⟩ | b
  · fin_cases a <;> fin_cases k <;> simp [hx, y0, y1, y2]
  · fin_cases b <;> simp [hθ, hφ]

theorem bifundamentalDoubletFirstRep_isQuaternionicUnitary : bifundamentalDoubletFirstRep.IsQuaternionicUnitary := MonopoleEquations.QuaternionicRepresentationFacts.bifundamentalDoubletFirstRepIsQuaternionicUnitary

theorem eq_zero_of_gaugeAction_eq_zero_of_defect_eq_zero {t₀ t' : ℝ} (h₀ : 1 ≤ t₀) (h' : 2 < t') {v : MatterSpace} (hq : doubletFirstDefect t₀ t' v = 0)
    (hn : ‖v‖ ^ 2 = 3) {ξ : GaugeAlgebra} (hξ : infinitesimalRepresentation ξ v = 0) : ξ = 0 := by
  obtain ⟨p, g, c, d, hp, hg, hc0, h0, h1, h01, he⟩ := MonopoleEquations.QuaternionicRepresentationFacts.defectZeroSetNormalForm t₀ t' v h₀ h' hq
  have hrho : bifundamentalDoubletFirstRep.infinitesimalAction (InfinitesimalGaugeAlgebra.adjointAction g ξ) (firstRepNormalForm c d) = 0 := by
    rw [← he, QuaternionicActionDerivative.infinitesimalAction_quaternionMul_apply bifundamentalDoubletFirstRep_isQuaternionicUnitary]
    have := congrArg (fun L => L v) (bifundamentalDoubletFirstRep_isQuaternionicUnitary.groupAction_mul_infinitesimalAction hg ξ)
    simp only [ContinuousLinearMap.mul_apply] at this
    rw [← this]
    change bifundamentalDoubletFirstRep.quaternionMul p (bifundamentalDoubletFirstRep.groupAction g (infinitesimalRepresentation ξ v)) = 0
    rw [hξ, map_zero, map_zero]
  have hc : c ≠ 0 := by
    rintro rfl
    have hd : ∀ a k, d a k = 0 := by
      have z0 := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg (d 0 k))).1 (by rw [h0]; ring)
      have z1 := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg (d 1 k))).1 (by rw [h1]; ring)
      intro a k
      fin_cases a
      · exact pow_eq_zero_iff two_ne_zero |>.1 (z0 k (Finset.mem_univ _))
      · exact pow_eq_zero_iff two_ne_zero |>.1 (z1 k (Finset.mem_univ _))
    have hz : firstRepNormalForm 0 d = 0 := by
      ext i : 1
      rcases i with i | b
      · rw [firstRepNormalForm_inl, hd]; simp
      · fin_cases b <;> simp [firstRepNormalForm_inr]
    rw [hz] at he
    have := congrArg norm he
    rw [bifundamentalDoubletFirstRep_isQuaternionicUnitary.norm_quaternionMul, hp, one_mul, bifundamentalDoubletFirstRep_isQuaternionicUnitary.norm_groupAction hg, norm_zero] at this
    rw [this] at hn; norm_num at hn
  have := eq_zero_of_infinitesimalAction_firstRepNormalForm_eq_zero hc h0 h1 h01 hrho
  have h2 := InfinitesimalGaugeAlgebra.norm_adjointAction_of_mem_unitary hg ξ
  rw [this, norm_zero] at h2
  exact norm_eq_zero.1 h2.symm

theorem doubletFirstDefect_nonneg {t₀ t' : ℝ} (h₀ : 1 ≤ t₀) (h' : 2 < t') (v : MatterSpace) : 0 ≤ doubletFirstDefect t₀ t' v :=
  (MonopoleEquations.QuaternionicRepresentationFacts.doubletFirstMomentNormSqDecomp t₀ t' v).2 h₀ h'.le

theorem continuous_doubletFirstDefect (t₀ t' : ℝ) : Continuous (doubletFirstDefect t₀ t') := by
  have e : doubletFirstDefect t₀ t' = fun v => bifundamentalDoubletFirstRep.weightedMomentMapNormSq (doubletCouplings t₀ t') v - ‖v‖ ^ 4 / 3 := by
    funext v; rw [(MonopoleEquations.QuaternionicRepresentationFacts.doubletFirstMomentNormSqDecomp t₀ t' v).1]; ring
  rw [e]
  exact (bifundamentalDoubletFirstRep.contDiff_weightedMomentMapNormSq _).continuous.sub ((continuous_norm.pow 4).div_const _)

theorem exists_norm_le_norm_gaugeAction_of_defect_le {t₀ t' : ℝ} (h₀ : 1 ≤ t₀) (h' : 2 < t') :
    ∃ c > 0, ∀ v, doubletFirstDefect t₀ t' v + (‖v‖ ^ 2 - 3) ^ 2 / 3 ≤ c → ∀ ξ, c * ‖ξ‖ ≤ ‖infinitesimalRepresentation ξ v‖ := by
  set K : Set (MatterSpace × GaugeAlgebra) := closedBall (0 : MatterSpace) 3 ×ˢ sphere (0 : GaugeAlgebra) 1 with hK
  have hKc : IsCompact K := (isCompact_closedBall _ _).prod (isCompact_sphere _ _)
  set f : MatterSpace × GaugeAlgebra → ℝ := fun x => doubletFirstDefect t₀ t' x.1 + (‖x.1‖ ^ 2 - 3) ^ 2 / 3 + ‖infinitesimalRepresentation x.2 x.1‖ with hf
  have hfc : Continuous f :=
    (((continuous_doubletFirstDefect t₀ t').comp continuous_fst).add
      ((((continuous_norm.comp continuous_fst).pow 2).sub continuous_const).pow 2 |>.div_const _)).add
      ((infinitesimalRepresentation.continuous.comp continuous_snd).clm_apply continuous_fst).norm
  have hne : K.Nonempty := ⟨(0, InfinitesimalGaugeAlgebra.basisVector (.inr 0)), by simp [InfinitesimalGaugeAlgebra.basisVector, hK]⟩
  obtain ⟨x₀, hx₀, hmin⟩ := hKc.exists_isMinOn hne hfc.continuousOn
  have hpos : 0 < f x₀ := by
    have a1 := doubletFirstDefect_nonneg h₀ h' x₀.1
    have a2 : 0 ≤ (‖x₀.1‖ ^ 2 - 3) ^ 2 / 3 := by positivity
    have a3 := norm_nonneg (infinitesimalRepresentation x₀.2 x₀.1)
    refine lt_of_le_of_ne (by simp only [hf]; linarith) fun h0 => ?_
    simp only [hf] at h0
    have b1 : doubletFirstDefect t₀ t' x₀.1 = 0 := by linarith
    have b3 : ‖infinitesimalRepresentation x₀.2 x₀.1‖ = 0 := by linarith
    have b2' : ‖x₀.1‖ ^ 2 = 3 := by
      have : (‖x₀.1‖ ^ 2 - 3) ^ 2 = 0 := by linarith
      have := pow_eq_zero_iff two_ne_zero |>.1 this
      linarith
    have := eq_zero_of_gaugeAction_eq_zero_of_defect_eq_zero h₀ h' b1 b2' (norm_eq_zero.1 b3)
    have hs := hx₀.2
    rw [mem_sphere_zero_iff_norm, this, norm_zero] at hs
    norm_num at hs
  refine ⟨min (f x₀ / 2) 1, by positivity, fun v hv ξ => ?_⟩
  have hm1 := min_le_left (f x₀ / 2) 1
  have hm2 := min_le_right (f x₀ / 2) 1
  have hq0 := doubletFirstDefect_nonneg h₀ h' v
  have hvb : v ∈ closedBall (0 : MatterSpace) 3 := by
    rw [mem_closedBall_zero_iff]
    have hs : (‖v‖ ^ 2 - 3) ^ 2 ≤ 3 := by linarith
    have hnn := norm_nonneg v
    by_contra h3
    push_neg at h3
    have h9 : 9 < ‖v‖ ^ 2 := by nlinarith
    nlinarith
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simp
  have hξn : 0 < ‖ξ‖ := norm_pos_iff.2 hξ
  have hmem : (v, ‖ξ‖⁻¹ • ξ) ∈ K := ⟨hvb, by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hξn.ne']⟩
  have hle : f x₀ ≤ f (v, ‖ξ‖⁻¹ • ξ) := hmin hmem
  have e : f (v, ‖ξ‖⁻¹ • ξ) = doubletFirstDefect t₀ t' v + (‖v‖ ^ 2 - 3) ^ 2 / 3 + ‖ξ‖⁻¹ * ‖infinitesimalRepresentation ξ v‖ := by
    simp only [hf, map_smul, ContinuousLinearMap.smul_apply, norm_smul, norm_inv, norm_norm]
  have key : f x₀ / 2 ≤ ‖ξ‖⁻¹ * ‖infinitesimalRepresentation ξ v‖ := by linarith
  have : f x₀ / 2 * ‖ξ‖ ≤ ‖infinitesimalRepresentation ξ v‖ := by
    have := mul_le_mul_of_nonneg_right key hξn.le
    rwa [mul_comm ‖ξ‖⁻¹, mul_assoc, inv_mul_cancel₀ hξn.ne', mul_one] at this
  nlinarith

end MonopoleEquations.PointwiseGaugeDefect
