import MonopoleEquations.RadialAndCylinderGauges.CylinderCoverGluing
open scoped Quaternion ContDiff
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations
namespace GluedLoopGauge
local instance instStarModuleRealQuaternion : StarModule ℝ ℍ := ⟨fun c q => by ext <;> simp⟩

theorem contDiffOn_star {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → GaugeAmbientAlgebra 2 2} {s : Set E}
    (hf : ContDiffOn ℝ ∞ f s) : ContDiffOn ℝ ∞ (fun w => star (f w)) s :=
  (starL' ℝ : GaugeAmbientAlgebra 2 2 ≃L[ℝ] GaugeAmbientAlgebra 2 2).contDiff.comp_contDiffOn hf

theorem contDiff_star {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → GaugeAmbientAlgebra 2 2}
    (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (fun w => star (f w)) :=
  (starL' ℝ : GaugeAmbientAlgebra 2 2 ≃L[ℝ] GaugeAmbientAlgebra 2 2).contDiff.comp hf

theorem contDiff_ofReal_im : ContDiff ℝ ∞ (fun w : ℂ => ((w.im : ℝ) : ℂ)) :=
  Complex.ofRealCLM.contDiff.comp Complex.imCLM.contDiff

theorem contDiff_re : ContDiff ℝ ∞ (fun w : ℂ => w.re) := Complex.reCLM.contDiff

def smoothClampRe (S s : ℝ) : ℝ := S + 1 + (s - (S + 1)) * Real.smoothTransition (s - (S + 2))

theorem contDiff_smoothClampRe (S : ℝ) : ContDiff ℝ ∞ (smoothClampRe S) := by
  unfold smoothClampRe
  exact contDiff_const.add ((contDiff_id.sub contDiff_const).mul
    ((Real.smoothTransition.contDiff (n := ⊤)).comp (contDiff_id.sub contDiff_const)))

theorem smoothClampRe_of_le (S s : ℝ) (hs : s ≤ S + 2) : smoothClampRe S s = S + 1 := by
  unfold smoothClampRe; rw [Real.smoothTransition.zero_of_nonpos (by linarith)]; ring

theorem smoothClampRe_of_ge (S s : ℝ) (hs : S + 3 ≤ s) : smoothClampRe S s = s := by
  unfold smoothClampRe; rw [Real.smoothTransition.one_of_one_le (by linarith)]; ring

theorem lt_smoothClampRe (S s : ℝ) : S < smoothClampRe S s := by
  rcases le_or_gt s (S + 2) with h | h
  · rw [smoothClampRe_of_le S s h]; linarith
  · unfold smoothClampRe
    have := Real.smoothTransition.nonneg (s - (S + 2))
    nlinarith

def withRe (x : ℝ) (w : ℂ) : ℂ := (x : ℂ) + (w.im : ℂ) * Complex.I

@[simp] theorem withRe_re (x : ℝ) (w : ℂ) : (withRe x w).re = x := by simp [withRe]
@[simp] theorem withRe_im (x : ℝ) (w : ℂ) : (withRe x w).im = w.im := by simp [withRe]

@[simp] theorem add_piMulI_re (w : ℂ) : (w + piMulI).re = w.re := by simp [piMulI]
@[simp] theorem add_piMulI_im (w : ℂ) : (w + piMulI).im = w.im + Real.pi := by simp [piMulI]

theorem withRe_add_piMulI (x : ℝ) (w : ℂ) : withRe x (w + piMulI) = withRe x w + piMulI := by
  apply Complex.ext <;> simp

def gluedLoop (S : ℝ) (L l' : ℂ → GaugeAmbientAlgebra 2 2) (w : ℂ) : GaugeAmbientAlgebra 2 2 :=
  L (w - ((S - 1 : ℝ) : ℂ)) * star (l' (withRe (S + 1) w)) * l' (withRe (smoothClampRe S w.re) w)

section
variable (S : ℝ) (L l' : ℂ → GaugeAmbientAlgebra 2 2)
  (hsm : ContDiffOn ℝ ∞ l' {w | S < w.re}) (hu : ∀ w : ℂ, S < w.re → l' w ∈ unitary (GaugeAmbientAlgebra 2 2))
  (hper : ∀ w : ℂ, S < w.re → l' (w + piMulI) = l' w)
  (hL : IsSmoothUnitaryGauge Set.univ L) (hLper : ∀ w, L (w + piMulI) = L w) (hL0 : ∀ w : ℂ, w.re ≤ 0 → L w = 1)
  (hL1 : ∀ w : ℂ, 1 ≤ w.re → L w = l' (withRe (S + 1) w))
include hsm hu hper hL hLper hL0 hL1

theorem isSmoothUnitaryGauge_gluedLoop : IsSmoothUnitaryGauge Set.univ (gluedLoop S L l') := by
  have h1 : ContDiff ℝ ∞ (fun w => L (w - ((S - 1 : ℝ) : ℂ))) :=
    (contDiffOn_univ.mp hL.contDiffOn).comp (contDiff_id.sub contDiff_const)
  have h2 : ContDiff ℝ ∞ (fun w => l' (withRe (S + 1) w)) :=
    hsm.comp_contDiff (contDiff_const.add (contDiff_ofReal_im.mul contDiff_const)) (fun w => by
      show S < (withRe (S + 1) w).re
      rw [withRe_re]; linarith)
  have h3 : ContDiff ℝ ∞ (fun w => l' (withRe (smoothClampRe S w.re) w)) :=
    hsm.comp_contDiff ((Complex.ofRealCLM.contDiff.comp ((contDiff_smoothClampRe S).comp contDiff_re)).add
      (contDiff_ofReal_im.mul contDiff_const)) (fun w => by
      show S < (withRe (smoothClampRe S w.re) w).re
      rw [withRe_re]; exact lt_smoothClampRe S _)
  refine ⟨((h1.mul (contDiff_star h2)).mul h3).contDiffOn, fun w _ => ?_⟩
  exact mul_mem (mul_mem (hL.mem_unitary _ trivial) (Unitary.star_mem (hu _ (by rw [withRe_re]; linarith))))
    (hu _ (by rw [withRe_re]; exact lt_smoothClampRe S _))

theorem gluedLoop_add_piMulI (w : ℂ) : gluedLoop S L l' (w + piMulI) = gluedLoop S L l' w := by
  unfold gluedLoop
  have e1 : w + piMulI - ((S - 1 : ℝ) : ℂ) = (w - ((S - 1 : ℝ) : ℂ)) + piMulI := by ring
  rw [e1, hLper, add_piMulI_re, withRe_add_piMulI, withRe_add_piMulI, hper _ (by rw [withRe_re]; linarith),
    hper _ (by rw [withRe_re]; exact lt_smoothClampRe S _)]

theorem gluedLoop_eq_one_of_re_le (w : ℂ) (hw : w.re ≤ S - 1) : gluedLoop S L l' w = 1 := by
  unfold gluedLoop
  rw [hL0 _ (by simp only [Complex.sub_re, Complex.ofReal_re]; linarith), smoothClampRe_of_le S _ (by linarith), one_mul,
    Unitary.star_mul_self_of_mem (hu _ (by rw [withRe_re]; linarith))]

theorem gluedLoop_eq_of_le_re (w : ℂ) (hw : S + 3 ≤ w.re) : gluedLoop S L l' w = l' w := by
  unfold gluedLoop
  rw [hL1 _ (by simp only [Complex.sub_re, Complex.ofReal_re]; linarith), smoothClampRe_of_ge S _ hw]
  have e1 : withRe (S + 1) (w - ((S - 1 : ℝ) : ℂ)) = withRe (S + 1) w := by simp [withRe]
  have e2 : withRe w.re w = w := by apply Complex.ext <;> simp
  rw [e1, Unitary.mul_star_self_of_mem (hu _ (by rw [withRe_re]; linarith)), one_mul, e2]
end

end GluedLoopGauge
end MonopoleEquations
