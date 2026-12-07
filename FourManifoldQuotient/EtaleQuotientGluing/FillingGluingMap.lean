import FourManifoldQuotient.EtaleQuotientGluing.LocalDiffeomorphCover
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

open scoped Manifold ContDiff Topology
open Set Metric Filter

namespace FourManifoldQuotient.FillingConstruction

theorem norm_mul_phase (z : ℂ) : (‖z‖ : ℂ) * (phase z : ℂ) = z := by
  simp [phase, Circle.coe_exp]

theorem phase_ofReal_mul {r : ℝ} (hr : 0 < r) (c : Circle) : phase ((r : ℂ) * c) = c := by
  rw [phase, Complex.arg_real_mul _ hr, Circle.exp_arg]

theorem phase_eq_mul_phase_div {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) : phase z = phase w * phase (z / w) := by
  have h1 : z = ((‖w‖ * ‖z / w‖ : ℝ) : ℂ) * ((phase w * phase (z / w) : Circle) : ℂ) := by
    have : z = w * (z / w) := by field_simp
    conv_lhs => rw [this, ← norm_mul_phase (z / w), ← norm_mul_phase w]
    push_cast
    simp only [norm_mul_phase]
    linear_combination (-(‖z / w‖ : ℂ) * (phase (z / w) : ℂ)) * norm_mul_phase w
      - w * norm_mul_phase (z / w)
  conv_lhs => rw [h1]
  exact phase_ofReal_mul (mul_pos (norm_pos_iff.2 hw) (norm_pos_iff.2 (div_ne_zero hz hw))) _

theorem contMDiffAt_phase {w : ℂ} (hw : w ≠ 0) : ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 1) ∞ phase w := by
  have h1 : ContDiffAt ℝ ∞ (fun z : ℂ => Complex.arg (z / w)) w := by
    have h2 : ContDiffAt ℝ ∞ Complex.log (w / w) :=
      (Complex.contDiffAt_log (by simp [hw])).restrict_scalars ℝ
    have h3 : ContDiffAt ℝ ∞ (fun z : ℂ => z / w) w := contDiffAt_id.div_const w
    have h4 := Complex.imCLM.contDiff.contDiffAt.comp w (ContDiffAt.comp (f := fun z : ℂ => z / w) w h2 h3)
    simpa [Function.comp_def, Complex.log_im] using h4
  have h5 : ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 1) ∞ (fun z : ℂ => phase w * phase (z / w)) w :=
    contMDiffAt_const.mul (contMDiff_circleExp.contMDiffAt.comp w h1.contMDiffAt)
  refine h5.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ne.mem_nhds hw] with z hz using phase_eq_mul_phase_div hz hw

theorem contMDiff_zpow (n : ℤ) : ContMDiff (𝓡 1) (𝓡 1) ∞ (fun c : Circle => c ^ n) := by
  cases n with
  | ofNat n => simpa using contMDiff_pow (I := 𝓡 1) (G := Circle) (n := ∞) n
  | negSucc n => simpa using (contMDiff_pow (I := 𝓡 1) (G := Circle) (n := ∞) (n + 1)).inv

theorem norm_fillingGluingMap_snd (A : Matrix (Fin 2) (Fin 2) ℤ) (p : CircleProdCircle × ℂ) : ‖(fillingGluingMap A p).2‖ = ‖p.2‖ := by
  simp only [fillingGluingMap, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, norm_norm]

theorem fillingGluingMap_snd_ne_zero (A : Matrix (Fin 2) (Fin 2) ℤ) {p : CircleProdCircle × ℂ} (h : p.2 ≠ 0) :
    (fillingGluingMap A p).2 ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_fillingGluingMap_snd, norm_ne_zero_iff]; exact h

theorem fillingGluingMap_one (p : CircleProdCircle × ℂ) : fillingGluingMap 1 p = p := by
  simp [fillingGluingMap, norm_mul_phase]

theorem fillingGluingMap_fillingGluingMap (A B : Matrix (Fin 2) (Fin 2) ℤ) {p : CircleProdCircle × ℂ} (h : p.2 ≠ 0) :
    fillingGluingMap B (fillingGluingMap A p) = fillingGluingMap (B * A) p := by
  have h1 : phase (fillingGluingMap A p).2 = p.1.2 ^ A 1 0 * phase p.2 ^ A 1 1 := phase_ofReal_mul (norm_pos_iff.2 h) _
  have key : ∀ (s c : Circle) (i : Fin 2), (s ^ A 0 0 * c ^ A 0 1) ^ B i 0 *
      (s ^ A 1 0 * c ^ A 1 1) ^ B i 1 = s ^ (B * A) i 0 * c ^ (B * A) i 1 := by
    intro s c i
    simp only [Matrix.mul_apply, Fin.sum_univ_two, mul_zpow, ← zpow_mul, zpow_add]
    rw [mul_comm (A 0 0), mul_comm (A 0 1), mul_comm (A 1 0), mul_comm (A 1 1), mul_mul_mul_comm]
  rw [fillingGluingMap, h1, norm_fillingGluingMap_snd, ← show _ = fillingGluingMap (B * A) p from rfl]
  simp only [fillingGluingMap, key]

theorem contMDiffAt_fillingGluingMap (A : Matrix (Fin 2) (Fin 2) ℤ) {p : CircleProdCircle × ℂ} (h : p.2 ≠ 0) :
    ContMDiffAt modelWithCornersTorusComplex modelWithCornersTorusComplex ∞ (fillingGluingMap A) p := by
  have h0 : ∀ m n : ℤ, ContMDiffAt modelWithCornersTorusComplex (𝓡 1) ∞ (fun p : CircleProdCircle × ℂ => p.1.2 ^ m * phase p.2 ^ n) p :=
    fun m n => ((contMDiff_zpow m).contMDiffAt.comp p (contMDiffAt_snd.comp p contMDiffAt_fst)).mul
      ((contMDiff_zpow n).contMDiffAt.comp p ((contMDiffAt_phase h).comp p contMDiffAt_snd))
  have : Fact (Module.finrank ℝ ℂ = 1 + 1) := Complex.finrank_real_complex_fact
  have h1 : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (fun c : Circle => (c : ℂ)) := contMDiff_coe_sphere
  have h2 : ContDiffAt ℝ ∞ (fun z : ℂ => (‖z‖ : ℂ)) p.2 :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp p.2 (contDiffAt_norm ℝ h)
  have h3 : ContMDiffAt modelWithCornersTorusComplex 𝓘(ℝ, ℂ × ℂ) ∞ (fun p : CircleProdCircle × ℂ => ((‖p.2‖ : ℂ),
      ((p.1.2 ^ A 1 0 * phase p.2 ^ A 1 1 : Circle) : ℂ))) p :=
    (h2.contMDiffAt.comp p contMDiffAt_snd).prodMk_space (h1.contMDiffAt.comp p (h0 _ _))
  have h4 : ContDiff ℝ ∞ (fun q : ℂ × ℂ => q.1 * q.2) := contDiff_fst.mul contDiff_snd
  exact ((contMDiffAt_fst.comp p contMDiffAt_fst).prodMk (h0 _ _)).prodMk
    (h4.contMDiff.contMDiffAt.comp p h3)

theorem isOpen_snd_ne_zero : IsOpen {p : CircleProdCircle × ℂ | p.2 ≠ 0} := isOpen_ne.preimage continuous_snd

theorem isLocalDiffeomorphAt_fillingGluingMap {A B : Matrix (Fin 2) (Fin 2) ℤ} (h1 : B * A = 1) (h2 : A * B = 1) {p : CircleProdCircle × ℂ}
    (h : p.2 ≠ 0) : IsLocalDiffeomorphAt modelWithCornersTorusComplex modelWithCornersTorusComplex ∞ (fillingGluingMap A) p :=
  isLocalDiffeomorphAt_of_invOn (g := fillingGluingMap B) isOpen_snd_ne_zero isOpen_snd_ne_zero (fun _ h => fillingGluingMap_snd_ne_zero A h) (fun _ h => fillingGluingMap_snd_ne_zero B h)
    (fun _ h => by rw [fillingGluingMap_fillingGluingMap _ _ h, h1, fillingGluingMap_one])
    (fun _ h => by rw [fillingGluingMap_fillingGluingMap _ _ h, h2, fillingGluingMap_one])
    (fun _ h => (contMDiffAt_fillingGluingMap A h).contMDiffWithinAt)
    (fun _ h => (contMDiffAt_fillingGluingMap B h).contMDiffWithinAt) h

theorem exists_mul_eq_one_of_det_eq_one_or_neg_one {A : Matrix (Fin 2) (Fin 2) ℤ} (h : A.det = 1 ∨ A.det = -1) :
    ∃ B : Matrix (Fin 2) (Fin 2) ℤ, B * A = 1 ∧ A * B = 1 := by
  have : IsUnit A.det := Int.isUnit_iff.2 h
  exact ⟨A⁻¹, Matrix.nonsing_inv_mul A this, Matrix.mul_nonsing_inv A this⟩

theorem isLocalDiffeomorphAt_sq [Fact LocalDiffeomorphCriteria] {z : ℂ} (hz : z ≠ 0) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun z : ℂ => z ^ 2) z := by
  refine (Fact.out : LocalDiffeomorphCriteria).1 ℂ ℂ _ z
    (Eventually.of_forall fun v => contDiffAt_id.pow 2) ?_
  have h := ((hasDerivAt_pow 2 z).hasFDerivAt.restrictScalars ℝ).fderiv
  rw [h]
  constructor
  · intro a b e
    simpa [hz] using e
  · intro b
    exact ⟨b / (2 * z), by simp; field_simp⟩

theorem isLocalDiffeomorphAt_id_prod_sq [Fact LocalDiffeomorphCriteria] {p : CircleProdCircle × ℂ} (hz : p.2 ≠ 0) :
    IsLocalDiffeomorphAt modelWithCornersTorusComplex modelWithCornersTorusComplex ∞ (fun p : CircleProdCircle × ℂ => (p.1, p.2 ^ 2)) p := by
  obtain ⟨Φ, hx, he⟩ := isLocalDiffeomorphAt_sq hz
  have h : IsLocalDiffeomorphAt modelWithCornersTorusComplex modelWithCornersTorusComplex ∞ (fun p : CircleProdCircle × ℂ => (p.1, Φ p.2)) p :=
    isLocalDiffeomorphAt_of_invOn (g := fun p => (p.1, Φ.symm p.2)) (S := Prod.snd ⁻¹' Φ.source)
      (T := Prod.snd ⁻¹' Φ.target) (Φ.open_source.preimage continuous_snd)
      (Φ.open_target.preimage continuous_snd) (fun _ h => Φ.map_source h)
      (fun _ h => Φ.map_target h) (fun q h => congrArg (Prod.mk q.1) (Φ.left_inv h))
      (fun q h => congrArg (Prod.mk q.1) (Φ.right_inv h))
      (contMDiffOn_fst.prodMk (Φ.contMDiffOn_toFun.comp contMDiffOn_snd fun _ h => h))
      (contMDiffOn_fst.prodMk (Φ.contMDiffOn_invFun.comp contMDiffOn_snd fun _ h => h)) hx
  refine isLocalDiffeomorphAt_of_eventuallyEq h ?_
  filter_upwards [(Φ.open_source.preimage continuous_snd).mem_nhds hx] with q hq
  exact Prod.ext rfl (he hq)

end FourManifoldQuotient.FillingConstruction
