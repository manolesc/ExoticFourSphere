import MonopoleEquations.WeightedAnalysis.WeightedScaleEstimates
import MonopoleEquations.WeightedAnalysis.BilinearFamilyPartialDerivatives
open scoped Topology RealInnerProductSpace ContDiff
open Filter Set MeasureTheory
noncomputable section
namespace MonopoleEquations
namespace SmoothFamilyBilinearOperator
open WeightedPuncturedPlane

section
variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]

noncomputable def paramDeriv (β : ℝ → ℂ → A) : ℝ → ℂ → A := fun t z => deriv (fun s => β s z) t
noncomputable def iteratedParamDeriv (β : ℝ → ℂ → A) : ℕ → ℝ → ℂ → A
  | 0 => β
  | n + 1 => paramDeriv (iteratedParamDeriv β n)
def jointMap (β : ℝ → ℂ → A) : ℝ × ℂ → A := fun q => β q.1 q.2
def IsJointlySmooth (β : ℝ → ℂ → A) : Prop := ContDiffOn ℝ ∞ (jointMap β) (univ ×ˢ originComplement)

variable {β : ℝ → ℂ → A}

theorem paramDeriv_eq_derivFst_jointMap (hβ : IsJointlySmooth β) {z : ℂ} (hz : z ∈ originComplement) (t : ℝ) : paramDeriv β t z = derivFst (jointMap β) (t, z) :=
  (hasDerivAt_apply_prodMk_fst (differentiableAt_of_contDiffOn_univ_prod hβ isOpen_puncturedPlane (p := (t, z)) hz)).deriv

theorem IsJointlySmooth.hasDerivAt (hβ : IsJointlySmooth β) {z : ℂ} (hz : z ∈ originComplement) (t : ℝ) :
    HasDerivAt (fun s => β s z) (paramDeriv β t z) t := by
  rw [paramDeriv_eq_derivFst_jointMap hβ hz]; exact hasDerivAt_apply_prodMk_fst (differentiableAt_of_contDiffOn_univ_prod hβ isOpen_puncturedPlane (p := (t, z)) hz)

theorem IsJointlySmooth.deriv_param (hβ : IsJointlySmooth β) : IsJointlySmooth (paramDeriv β) :=
  (contDiffOn_derivFst hβ isOpen_puncturedPlane).congr fun q hq => paramDeriv_eq_derivFst_jointMap hβ hq.2 q.1

theorem IsJointlySmooth.contDiffOn_slice (hβ : IsJointlySmooth β) (t : ℝ) : ContDiffOn ℝ ∞ (β t) originComplement :=
  hβ.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun y hy => mem_univ_prod_of_snd_mem (p := (t, y)) hy

theorem IsJointlySmooth.contDiffAt_slice (hβ : IsJointlySmooth β) (t : ℝ) {z : ℂ} (hz : z ∈ originComplement) : ContDiffAt ℝ ∞ (β t) z :=
  (hβ.contDiffOn_slice t).contDiffAt (isOpen_puncturedPlane.mem_nhds hz)

theorem isScaledDerivBoundedFamily_paramDeriv {p : ℝ} (h : IsScaledDerivBoundedFamily p β) : IsScaledDerivBoundedFamily p (paramDeriv β) := by
  refine ⟨IsJointlySmooth.deriv_param h.contDiffOn, fun i k T => ?_⟩
  obtain ⟨C, hC⟩ := h.scaledJetNormSq_iteratedDeriv_le (i + 1) k T
  refine ⟨C, fun t ht z hz => ?_⟩
  have := hC t ht z hz
  simp only [iteratedDeriv_succ'] at this
  exact this

theorem isScaledDerivBoundedFamily_iteratedParamDeriv {p : ℝ} (h : IsScaledDerivBoundedFamily p β) (n : ℕ) : IsScaledDerivBoundedFamily p (iteratedParamDeriv β n) := by
  induction n with
  | zero => exact h
  | succ n ih => exact isScaledDerivBoundedFamily_paramDeriv ih

theorem exists_scaledJetNormSq_paramDeriv_paramDeriv_le {p : ℝ} (h : IsScaledDerivBoundedFamily p β) (k : ℕ) (T : ℝ) :
    ∃ C, ∀ s, |s| ≤ T → ∀ z ∈ originComplement, scaledJetNormSq k (paramDeriv (paramDeriv β) s) z ≤ C * slowWeight z ^ (2 * p) := by
  obtain ⟨C, hC⟩ := (isScaledDerivBoundedFamily_paramDeriv (isScaledDerivBoundedFamily_paramDeriv h)).scaledJetNormSq_iteratedDeriv_le 0 k T
  refine ⟨C, fun s hs z hz => ?_⟩
  have := hC s hs z hz
  simp only [iteratedDeriv_zero] at this
  exact this

theorem hasDerivAt_iteratedFDeriv_paramDeriv (hβ : IsJointlySmooth β) {z : ℂ} (hz : z ∈ originComplement) (j : ℕ) (s : ℝ) :
    HasDerivAt (fun s => iteratedFDeriv ℝ j (β s) z) (iteratedFDeriv ℝ j (paramDeriv β s) z) s := by
  have h := hasDerivAt_iteratedFDerivSnd hβ isOpen_puncturedPlane j z hz s
  have e : iteratedFDerivSnd (derivFst (jointMap β)) j (s, z) = iteratedFDeriv ℝ j (paramDeriv β s) z := by
    unfold iteratedFDerivSnd
    have he : (fun y => derivFst (jointMap β) (s, y)) =ᶠ[𝓝 z] paramDeriv β s :=
      Filter.eventually_of_mem (isOpen_puncturedPlane.mem_nhds hz) fun y hy => (paramDeriv_eq_derivFst_jointMap hβ hy s).symm
    exact (he.iteratedFDeriv ℝ j).eq_of_nhds
  rw [e] at h
  exact h

theorem lengthScale_pos (z : ℂ) : 0 < lengthScale z := Real.exp_pos _

theorem scaledJetNormSq_nonneg (k : ℕ) (f : ℂ → A) (z : ℂ) : 0 ≤ scaledJetNormSq k f z :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem sq_mul_norm_iteratedFDeriv_le_scaledJetNormSq {k j : ℕ} (hj : j ≤ k) (f : ℂ → A) (z : ℂ) :
    (lengthScale z ^ j * ‖iteratedFDeriv ℝ j f z‖) ^ 2 ≤ scaledJetNormSq k f z :=
  Finset.single_le_sum (f := fun j => (lengthScale z ^ j * ‖iteratedFDeriv ℝ j f z‖) ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))

noncomputable def familyLinearizationError (β : ℝ → ℂ → A) (t h : ℝ) : ℂ → A := fun w => β (t + h) w - β t w - h • paramDeriv β t w

theorem scaledJetNormSq_familyLinearizationError_le (hβ : IsJointlySmooth β) {k : ℕ} {t B : ℝ} {z : ℂ} (hz : z ∈ originComplement)
    (hB : ∀ s ∈ Icc (t - 1) (t + 1), scaledJetNormSq k (paramDeriv (paramDeriv β) s) z ≤ B) (h : ℝ) (hh : |h| ≤ 1) :
    scaledJetNormSq k (familyLinearizationError β t h) z ≤ (k + 1) * B * h ^ 4 := by
  have hB0 : 0 ≤ B := (scaledJetNormSq_nonneg k _ z).trans (hB t ⟨by linarith, by linarith⟩)
  have hl := lengthScale_pos z
  unfold scaledJetNormSq
  calc ∑ j ∈ Finset.range (k + 1), (lengthScale z ^ j * ‖iteratedFDeriv ℝ j (familyLinearizationError β t h) z‖) ^ 2
      ≤ ∑ j ∈ Finset.range (k + 1), B * h ^ 4 := Finset.sum_le_sum fun j hj => ?_
    _ = (k + 1) * B * h ^ 4 := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
  have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hlj : 0 < lengthScale z ^ j := pow_pos hl j
  have hd := hβ.deriv_param
  have ha := hβ.contDiffAt_slice (t + h) hz
  have hb := hβ.contDiffAt_slice t hz
  have hc := hd.contDiffAt_slice t hz
  have e : iteratedFDeriv ℝ j (familyLinearizationError β t h) z = iteratedFDeriv ℝ j (β (t + h)) z -
      iteratedFDeriv ℝ j (β t) z - h • iteratedFDeriv ℝ j (paramDeriv β t) z := by
    unfold familyLinearizationError
    rw [fun_iteratedFDeriv_sub_apply ((ha.sub hb).of_le (natCast_le_infty j))
      ((hc.const_smul h).of_le (natCast_le_infty j)),
      fun_iteratedFDeriv_sub_apply (ha.of_le (natCast_le_infty j)) (hb.of_le (natCast_le_infty j)),
      iteratedFDeriv_const_smul_apply' (hc.of_le (natCast_le_infty j))]
  have hM : ∀ s ∈ Icc (t - 1) (t + 1), ‖iteratedFDeriv ℝ j (paramDeriv (paramDeriv β) s) z‖ ≤ √B / lengthScale z ^ j := by
    intro s hs
    rw [le_div_iff₀ hlj, mul_comm]
    exact Real.le_sqrt_of_sq_le ((sq_mul_norm_iteratedFDeriv_le_scaledJetNormSq hjk _ z).trans (hB s hs))
  have hT := norm_sub_sub_smul_le_mul_sq (φ := fun s => iteratedFDeriv ℝ j (β s) z)
    (φ1 := fun s => iteratedFDeriv ℝ j (paramDeriv β s) z) (φ2 := fun s => iteratedFDeriv ℝ j (paramDeriv (paramDeriv β) s) z)
    (fun s => hasDerivAt_iteratedFDeriv_paramDeriv hβ hz j s) (fun s => hasDerivAt_iteratedFDeriv_paramDeriv hd hz j s) hM h hh
  rw [e]
  have h1 : lengthScale z ^ j * ‖iteratedFDeriv ℝ j (β (t + h)) z - iteratedFDeriv ℝ j (β t) z -
      h • iteratedFDeriv ℝ j (paramDeriv β t) z‖ ≤ √B * h ^ 2 := by
    calc _ ≤ lengthScale z ^ j * (√B / lengthScale z ^ j * h ^ 2) := mul_le_mul_of_nonneg_left hT hlj.le
      _ = √B * h ^ 2 := by field_simp
  calc _ ≤ (√B * h ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
    _ = B * h ^ 4 := by rw [mul_pow, Real.sq_sqrt hB0]; ring
end

end SmoothFamilyBilinearOperator
end MonopoleEquations
