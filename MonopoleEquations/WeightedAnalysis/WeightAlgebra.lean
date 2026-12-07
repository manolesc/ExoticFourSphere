import MonopoleEquations.WeightedAnalysis.ScaledJetNormProperties
open scoped Topology ContDiff
open Filter
noncomputable section
namespace MonopoleEquations
namespace WeightCalculus
open WeightedPuncturedPlane

variable [Fact ScaleFunctionsProperties] [Fact ScaledJetCalculus]

theorem exists_scaledJetNormSq_le_sq_of_isWeight {m : ℂ → ℝ} (hm : IsWeight m) (k : ℕ) : ∃ C, 0 ≤ C ∧ ∀ z ∈ originComplement, scaledJetNormSq k m z ≤ C * m z ^ 2 := by
  obtain ⟨C, hC⟩ := hm.scaledJetNormSq_le_sq k
  exact ⟨|C|, abs_nonneg C, fun z hz =>
    (hC z hz).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (sq_nonneg _))⟩

theorem isWeight_one : IsWeight (fun _ => (1:ℝ)) :=
  ⟨contDiffOn_const, fun _ _ => one_pos, fun k => ⟨1, fun z _ => by
    show scaledJetNormSq k (fun _ => (1:ℝ)) z ≤ 1 * 1 ^ 2
    rw [scaledJetNormSq_const]; simp⟩⟩

theorem isWeight_mul {m m' : ℂ → ℝ} (hm : IsWeight m) (hm' : IsWeight m') : IsWeight fun z => m z * m' z := by
  refine ⟨hm.contDiffOn.mul hm'.contDiffOn, fun z hz => mul_pos (hm.pos z hz) (hm'.pos z hz), fun k => ?_⟩
  obtain ⟨C, hC0, hC⟩ := exists_scaledJetNormSq_mul_le k
  obtain ⟨C1, h10, h1⟩ := exists_scaledJetNormSq_le_sq_of_isWeight hm k
  obtain ⟨C2, h20, h2⟩ := exists_scaledJetNormSq_le_sq_of_isWeight hm' k
  refine ⟨C * (C1 * C2), fun z hz => ?_⟩
  show scaledJetNormSq k (fun z => m z * m' z) z ≤ C * (C1 * C2) * (m z * m' z) ^ 2
  calc _ ≤ C * (scaledJetNormSq k m z * scaledJetNormSq k m' z) := hC m m' hm.contDiffOn hm'.contDiffOn z hz
    _ ≤ C * ((C1 * m z ^ 2) * (C2 * m' z ^ 2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul (h1 z hz) (h2 z hz) (scaledJetNormSq_nonneg _ _ _) (by positivity)) hC0
    _ = _ := by ring

theorem isWeight_inv {m : ℂ → ℝ} (hm : IsWeight m) : IsWeight fun z => (m z)⁻¹ := by
  have hsm : ContDiffOn ℝ ∞ (fun z => (m z)⁻¹) originComplement := hm.contDiffOn.inv fun z hz => (hm.pos z hz).ne'
  refine ⟨hsm, fun z hz => inv_pos.2 (hm.pos z hz), fun k => ?_⟩
  obtain ⟨C, hC⟩ := ((Fact.out : ScaledJetCalculus) ℝ ℝ ℝ k).2.2.2.2.2.2 m hm
  refine ⟨C, fun z hz => ?_⟩
  show scaledJetNormSq k (fun z => (m z)⁻¹) z ≤ C * ((m z)⁻¹) ^ 2
  have h : m z ^ 2 * scaledJetNormSq k (fun z => (m z)⁻¹) z ≤ C * scaledJetNormSq k (fun w => m w • (m w)⁻¹) z :=
    (hC (fun z => (m z)⁻¹) hsm z hz).2
  have e : scaledJetNormSq k (fun w => m w • (m w)⁻¹) z = 1 := by
    rw [scaledJetNormSq_congr (g := fun _ => (1:ℝ)) (fun w hw => by
      simp [smul_eq_mul, mul_inv_cancel₀ (hm.pos w hw).ne']) k hz, scaledJetNormSq_const]
    simp
  rw [e] at h
  have hp := hm.pos z hz
  rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  linarith [mul_comm (m z ^ 2) (scaledJetNormSq k (fun z => (m z)⁻¹) z)]

theorem exists_scaledJetNormSq_scaledLogDeriv_le {m : ℂ → ℝ} (hm : IsWeight m) (k : ℕ) : ∃ B, ∀ i, ∀ z ∈ originComplement,
    scaledJetNormSq k (fun z => lengthScale z * fderiv ℝ m z (coordDirection i) / m z) z ≤ B := by
  have hi := isWeight_inv hm
  obtain ⟨Cw, hCw⟩ := ((Fact.out : ScaledJetCalculus) ℝ ℝ ℝ k).2.2.2.2.2.2 _ hi
  obtain ⟨Cd, hCd⟩ := ((Fact.out : ScaledJetCalculus) ℝ ℝ ℝ k).2.2.2.2.2.1
  obtain ⟨C1, h10, h1⟩ := exists_scaledJetNormSq_le_sq_of_isWeight hm (k + 1)
  refine ⟨|Cw| * (|Cd| * C1), fun i z hz => ?_⟩
  have hg : ContDiffOn ℝ ∞ (fun w => lengthScale w • fderiv ℝ m w (coordDirection i)) originComplement :=
    isWeight_lengthScale.contDiffOn.smul ((hm.contDiffOn.fderiv_of_isOpen isOpen_puncturedPlane (by simp)).clm_apply contDiffOn_const)
  have e : scaledJetNormSq k (fun z => lengthScale z * fderiv ℝ m z (coordDirection i) / m z) z =
      scaledJetNormSq k (fun w => (m w)⁻¹ • (lengthScale w • fderiv ℝ m w (coordDirection i))) z := by
    congr 1; funext w; simp only [smul_eq_mul]; ring
  rw [e]
  have a1 : scaledJetNormSq k (fun w => (m w)⁻¹ • (lengthScale w • fderiv ℝ m w (coordDirection i))) z ≤
      Cw * ((m z)⁻¹) ^ 2 * scaledJetNormSq k (fun w => lengthScale w • fderiv ℝ m w (coordDirection i)) z := (hCw _ hg z hz).1
  have a2 : scaledJetNormSq k (fun w => lengthScale w • fderiv ℝ m w (coordDirection i)) z ≤ Cd * scaledJetNormSq (k + 1) m z :=
    (hCd m hm.contDiffOn z hz).2.1 i
  have a3 := h1 z hz
  have hp := hm.pos z hz
  set X := scaledJetNormSq k (fun w => lengthScale w • fderiv ℝ m w (coordDirection i)) z
  have hX0 : 0 ≤ X := scaledJetNormSq_nonneg _ _ _
  have hX : X ≤ |Cd| * (C1 * m z ^ 2) :=
    a2.trans ((mul_le_mul_of_nonneg_right (le_abs_self Cd) (scaledJetNormSq_nonneg _ _ _)).trans
      (mul_le_mul_of_nonneg_left a3 (abs_nonneg _)))
  have hu : ((m z)⁻¹) ^ 2 * m z ^ 2 = 1 := by field_simp
  have hu0 : 0 ≤ ((m z)⁻¹) ^ 2 := sq_nonneg _
  calc _ ≤ Cw * ((m z)⁻¹) ^ 2 * X := a1
    _ ≤ |Cw| * ((m z)⁻¹) ^ 2 * X :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) hu0) hX0
    _ ≤ |Cw| * ((m z)⁻¹) ^ 2 * (|Cd| * (C1 * m z ^ 2)) :=
      mul_le_mul_of_nonneg_left hX (by positivity)
    _ = |Cw| * (|Cd| * C1) * (((m z)⁻¹) ^ 2 * m z ^ 2) := by ring
    _ = _ := by rw [hu, mul_one]

theorem isScaledDerivBounded_zero_scaledLogDeriv {m : ℂ → ℝ} (hm : IsWeight m) (i : Fin 2) :
    IsScaledDerivBounded 0 fun z => lengthScale z * fderiv ℝ m z (coordDirection i) / m z := by
  refine ⟨(isWeight_lengthScale.contDiffOn.mul ((hm.contDiffOn.fderiv_of_isOpen isOpen_puncturedPlane (by simp)).clm_apply
    contDiffOn_const)).div hm.contDiffOn fun z hz => (hm.pos z hz).ne', fun k => ?_⟩
  obtain ⟨B, hB⟩ := exists_scaledJetNormSq_scaledLogDeriv_le hm k
  exact ⟨B, fun z hz => by rw [mul_zero, Real.rpow_zero, mul_one]; exact hB i z hz⟩

theorem exists_scaledJetNormSq_scaledDeriv_log_le {m : ℂ → ℝ} (hm : IsWeight m) (k : ℕ) : ∃ B, ∀ i, ∀ z ∈ originComplement,
    scaledJetNormSq k (fun w => lengthScale w • fderiv ℝ (fun w => Real.log (m w)) w (coordDirection i)) z ≤ B := by
  obtain ⟨B, hB⟩ := exists_scaledJetNormSq_scaledLogDeriv_le hm k
  refine ⟨B, fun i z hz => ?_⟩
  rw [scaledJetNormSq_congr (g := fun z => lengthScale z * fderiv ℝ m z (coordDirection i) / m z) ?_ k hz]
  · exact hB i z hz
  intro w hw
  have hd : DifferentiableAt ℝ m w :=
    (hm.contDiffOn.differentiableOn (by simp) w hw).differentiableAt (isOpen_puncturedPlane.mem_nhds hw)
  simp only
  rw [(hd.hasFDerivAt.log (hm.pos w hw).ne').fderiv]
  simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
  field_simp

theorem exists_scaledJetNormSq_exp_le_sq {ι : Type} (h : ι → ℂ → ℝ) (hs : ∀ a, ContDiffOn ℝ ∞ (h a) originComplement)
    (hb : ∀ k, ∃ B, ∀ i a, ∀ z ∈ originComplement, scaledJetNormSq k (fun w => lengthScale w • fderiv ℝ (h a) w (coordDirection i)) z ≤ B) :
    ∀ k, ∃ C, 0 ≤ C ∧ ∀ a, ∀ z ∈ originComplement,
      scaledJetNormSq k (fun w => Real.exp (h a w)) z ≤ C * Real.exp (h a z) ^ 2 := by
  intro k
  induction k with
  | zero => exact ⟨1, zero_le_one, fun a z hz => by
      rw [scaledJetNormSq_zero, Real.norm_eq_abs, sq_abs, one_mul]⟩
  | succ k ih =>
    obtain ⟨Ck, hCk0, hCk⟩ := ih
    obtain ⟨B, hB⟩ := hb k
    obtain ⟨Cm, hCm0, hCm⟩ := exists_scaledJetNormSq_mul_le k
    obtain ⟨Cd, hCd⟩ := ((Fact.out : ScaledJetCalculus) ℝ ℝ ℝ k).2.2.2.2.2.1
    refine ⟨|Cd| * (1 + 2 * (Cm * (Ck * |B|))), by positivity, fun a z hz => ?_⟩
    have hse : ContDiffOn ℝ ∞ (fun w => Real.exp (h a w)) originComplement := (hs a).exp
    have hT : ∀ i, scaledJetNormSq k (fun w => lengthScale w • fderiv ℝ (fun w => Real.exp (h a w)) w (coordDirection i)) z ≤
        Cm * (Ck * |B|) * Real.exp (h a z) ^ 2 := by
      intro i
      have hg : ContDiffOn ℝ ∞ (fun w => lengthScale w • fderiv ℝ (h a) w (coordDirection i)) originComplement :=
        isWeight_lengthScale.contDiffOn.smul (((hs a).fderiv_of_isOpen isOpen_puncturedPlane (by simp)).clm_apply contDiffOn_const)
      rw [scaledJetNormSq_congr (g := fun w => Real.exp (h a w) * (lengthScale w • fderiv ℝ (h a) w (coordDirection i))) ?_ k hz]
      · have a1 := hCm _ _ hse hg z hz
        have a2 := hCk a z hz
        have a3 := (hB i a z hz).trans (le_abs_self B)
        calc _ ≤ Cm * (scaledJetNormSq k (fun w => Real.exp (h a w)) z *
              scaledJetNormSq k (fun w => lengthScale w • fderiv ℝ (h a) w (coordDirection i)) z) := a1
          _ ≤ Cm * ((Ck * Real.exp (h a z) ^ 2) * |B|) :=
            mul_le_mul_of_nonneg_left (mul_le_mul a2 a3 (scaledJetNormSq_nonneg _ _ _) (by positivity)) hCm0
          _ = _ := by ring
      · intro w hw
        have hd : DifferentiableAt ℝ (h a) w :=
          ((hs a).differentiableOn (by simp) w hw).differentiableAt (isOpen_puncturedPlane.mem_nhds hw)
        simp only
        rw [(hd.hasFDerivAt.exp).fderiv]
        simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
        ring
    have hmain := (hCd _ hse z hz).2.2
    rw [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] at hmain
    have t0 := hT 0
    have t1 := hT 1
    have hX0 : 0 ≤ Real.exp (h a z) ^ 2 +
        (scaledJetNormSq k (fun w => lengthScale w • fderiv ℝ (fun w => Real.exp (h a w)) w (coordDirection 0)) z +
          scaledJetNormSq k (fun w => lengthScale w • fderiv ℝ (fun w => Real.exp (h a w)) w (coordDirection 1)) z) := by
      have := scaledJetNormSq_nonneg k (fun w => lengthScale w • fderiv ℝ (fun w => Real.exp (h a w)) w (coordDirection 0)) z
      have := scaledJetNormSq_nonneg k (fun w => lengthScale w • fderiv ℝ (fun w => Real.exp (h a w)) w (coordDirection 1)) z
      positivity
    calc _ ≤ Cd * _ := hmain
      _ ≤ |Cd| * _ := mul_le_mul_of_nonneg_right (le_abs_self _) hX0
      _ ≤ |Cd| * (Real.exp (h a z) ^ 2 + (Cm * (Ck * |B|) * Real.exp (h a z) ^ 2 +
            Cm * (Ck * |B|) * Real.exp (h a z) ^ 2)) :=
        mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
      _ = _ := by ring

theorem exists_scaledJetNormSq_exp_mul_le_sq {H : ℂ → ℝ} (hH : ContDiffOn ℝ ∞ H originComplement)
    (hb : ∀ k, ∃ B, ∀ i, ∀ z ∈ originComplement, scaledJetNormSq k (fun w => lengthScale w • fderiv ℝ H w (coordDirection i)) z ≤ B) (T : ℝ) (k : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ b : ℝ, |b| ≤ T → ∀ z ∈ originComplement,
      scaledJetNormSq k (fun w => Real.exp (b * H w)) z ≤ C * Real.exp (b * H z) ^ 2 := by
  have hs : ∀ a : {b : ℝ // |b| ≤ T}, ContDiffOn ℝ ∞ (fun w => a.1 * H w) originComplement :=
    fun a => contDiffOn_const.mul hH
  have hb' : ∀ k, ∃ B, ∀ i (a : {b : ℝ // |b| ≤ T}), ∀ z ∈ originComplement,
      scaledJetNormSq k (fun w => lengthScale w • fderiv ℝ (fun w => a.1 * H w) w (coordDirection i)) z ≤ B := by
    intro k
    obtain ⟨B, hB⟩ := hb k
    refine ⟨T ^ 2 * |B|, fun i a z hz => ?_⟩
    have hg : ContDiffOn ℝ ∞ (fun w => lengthScale w • fderiv ℝ H w (coordDirection i)) originComplement :=
      isWeight_lengthScale.contDiffOn.smul ((hH.fderiv_of_isOpen isOpen_puncturedPlane (by simp)).clm_apply contDiffOn_const)
    rw [scaledJetNormSq_congr (g := a.1 • fun w => lengthScale w • fderiv ℝ H w (coordDirection i)) ?_ k hz, scaledJetNormSq_smul hg _ k hz]
    · have h1 : a.1 ^ 2 ≤ T ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) a.2 2
      exact mul_le_mul h1 ((hB i z hz).trans (le_abs_self B)) (scaledJetNormSq_nonneg _ _ _)
        (le_trans (sq_nonneg _) h1)
    · intro w hw
      have hd : DifferentiableAt ℝ H w :=
        (hH.differentiableOn (by simp) w hw).differentiableAt (isOpen_puncturedPlane.mem_nhds hw)
      simp only [Pi.smul_apply]
      rw [fderiv_const_mul hd]
      simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
      ring
  obtain ⟨C, hC0, hC⟩ := exists_scaledJetNormSq_exp_le_sq (fun a : {b : ℝ // |b| ≤ T} => fun w => a.1 * H w) hs hb' k
  exact ⟨C, hC0, fun b hb z hz => hC ⟨b, hb⟩ z hz⟩

theorem isWeight_rpow {m : ℂ → ℝ} (hm : IsWeight m) (a : ℝ) : IsWeight fun z => m z ^ a := by
  have hH : ContDiffOn ℝ ∞ (fun w => Real.log (m w)) originComplement := hm.contDiffOn.log fun w hw => (hm.pos w hw).ne'
  have eq' : ∀ z ∈ originComplement, m z ^ a = Real.exp (a * Real.log (m z)) := fun z hz => by
    rw [Real.rpow_def_of_pos (hm.pos z hz), mul_comm]
  have eq : Set.EqOn (fun z => m z ^ a) (fun z => Real.exp (a * Real.log (m z))) originComplement := eq'
  refine ⟨(contDiffOn_const.mul hH).exp.congr eq', fun z hz => Real.rpow_pos_of_pos (hm.pos z hz) a,
    fun k => ?_⟩
  obtain ⟨C, _, hC⟩ := exists_scaledJetNormSq_exp_mul_le_sq hH (exists_scaledJetNormSq_scaledDeriv_log_le hm) |a| k
  refine ⟨C, fun z hz => ?_⟩
  show scaledJetNormSq k (fun z => m z ^ a) z ≤ C * (m z ^ a) ^ 2
  rw [scaledJetNormSq_congr eq k hz, eq' z hz]
  exact hC a le_rfl z hz

theorem isScaledDerivBounded_of_isWeight {m : ℂ → ℝ} (hm : IsWeight m) (p C : ℝ) (h : ∀ z ∈ originComplement, m z ≤ C * slowWeight z ^ p) :
    IsScaledDerivBounded p m := by
  refine ⟨hm.contDiffOn, fun k => ?_⟩
  obtain ⟨K, hK0, hK⟩ := exists_scaledJetNormSq_le_sq_of_isWeight hm k
  refine ⟨K * C ^ 2, fun z hz => ?_⟩
  have hp := hm.pos z hz
  have h1 := h z hz
  have hr : slowWeight z ^ (2 * p) = (slowWeight z ^ p) ^ 2 := by
    rw [mul_comm 2 p, Real.rpow_mul (slowWeight_pos z).le, Real.rpow_two]
  rw [hr]
  have h2 : m z ^ 2 ≤ C ^ 2 * (slowWeight z ^ p) ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ hp.le h1 2
  calc scaledJetNormSq k m z ≤ K * m z ^ 2 := hK z hz
    _ ≤ K * (C ^ 2 * (slowWeight z ^ p) ^ 2) := mul_le_mul_of_nonneg_left h2 hK0
    _ = _ := by ring

theorem isWeight_lengthScale_two_mul : IsWeight fun z => lengthScale (2 * z) := by
  have hmap : Set.MapsTo (fun z : ℂ => 2 * z) originComplement originComplement := fun z hz => two_mul_mem_puncturedPlane hz
  refine ⟨isWeight_lengthScale.contDiffOn.comp (contDiffOn_const.mul contDiffOn_id) hmap, fun z _ => lengthScale_pos _,
    fun k => ?_⟩
  obtain ⟨C, hC0, hC⟩ := exists_scaledJetNormSq_le_sq_of_isWeight isWeight_lengthScale k
  refine ⟨4 ^ k * C, fun z hz => ?_⟩
  show scaledJetNormSq k (fun z => lengthScale (2 * z)) z ≤ 4 ^ k * C * lengthScale (2 * z) ^ 2
  calc _ ≤ 4 ^ k * scaledJetNormSq k lengthScale (2 * z) := scaledJetNormSq_comp_two_mul_le isWeight_lengthScale.contDiffOn k hz
    _ ≤ 4 ^ k * (C * lengthScale (2 * z) ^ 2) :=
      mul_le_mul_of_nonneg_left (hC _ (two_mul_mem_puncturedPlane hz)) (by positivity)
    _ = _ := by ring

end WeightCalculus
end MonopoleEquations
