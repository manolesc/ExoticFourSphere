import MonopoleEquations.RadialAndCylinderGauges.GluedLoop
open scoped Quaternion ContDiff
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations
namespace GluedLoopGauge

section
variable {n E h A B : GaugeAmbientAlgebra 2 2}

theorem unitary_star_mul_mul_cancel (hu : A ∈ unitary (GaugeAmbientAlgebra 2 2)) (Z : GaugeAmbientAlgebra 2 2) : star A * (A * Z) = Z := by
  rw [← mul_assoc, Unitary.star_mul_self_of_mem hu, one_mul]
theorem unitary_mul_star_mul_cancel (hu : A ∈ unitary (GaugeAmbientAlgebra 2 2)) (Z : GaugeAmbientAlgebra 2 2) : A * (star A * Z) = Z := by
  rw [← mul_assoc, Unitary.mul_star_self_of_mem hu, one_mul]
theorem mul_left_comm_of_commute (h : A * B = B * A) (Z : GaugeAmbientAlgebra 2 2) : A * (B * Z) = B * (A * Z) := by
  rw [← mul_assoc, h, mul_assoc]
theorem star_mul_comm_of_commute_of_unitary (hu : A ∈ unitary (GaugeAmbientAlgebra 2 2)) (h : A * B = B * A) : star A * B = B * star A := by
  calc star A * B = star A * (B * A) * star A := by
        rw [mul_assoc (star A) (B * A), mul_assoc B, Unitary.mul_star_self_of_mem hu, mul_one]
    _ = star A * (A * B) * star A := by rw [h]
    _ = B * star A := by rw [← mul_assoc, Unitary.star_mul_self_of_mem hu, one_mul]
theorem star_mul_star_comm_of_commute (h : A * B = B * A) : star A * star B = star B * star A := by
  rw [← star_mul, ← star_mul, h]

theorem eq_of_mul_eq_central_star_mul {γ k k' : GaugeAmbientAlgebra 2 2} (hn : n ∈ unitary (GaugeAmbientAlgebra 2 2)) (hγc : ∀ g, γ * g = g * γ)
    (hγγ : γ * γ = 1) (H : k * h = γ * star n * k') : k' = n * k * (γ * h) := by
  have e : k * (γ * h) = γ * (k * h) := by rw [← mul_assoc, ← hγc, mul_assoc]
  rw [mul_assoc n, e, H, ← mul_assoc γ, ← mul_assoc γ, hγγ, one_mul, ← mul_assoc,
    Unitary.mul_star_self_of_mem hn, one_mul]

theorem mul_eq_central_star_mul_of_eq {γ k k' : GaugeAmbientAlgebra 2 2} (hn : n ∈ unitary (GaugeAmbientAlgebra 2 2)) (hγc : ∀ g, γ * g = g * γ)
    (hγγ : γ * γ = 1) (H : k' = n * k * (γ * h)) : k * h = γ * star n * k' := by
  rw [H]
  simp only [mul_assoc, unitary_star_mul_mul_cancel hn]
  rw [← mul_assoc k γ h, ← hγc k, mul_assoc, ← mul_assoc γ γ, hγγ, one_mul]

theorem mul_star_mul_eq_conj_of_unitary_right (hh : h ∈ unitary (GaugeAmbientAlgebra 2 2)) (A B : GaugeAmbientAlgebra 2 2) :
    n * A * h * star (n * B * h) = n * (A * star B) * star n := by
  simp only [star_mul, mul_assoc, unitary_mul_star_mul_cancel hh]

theorem star_mul_conj_mul_eq_of_commute (hn : n ∈ unitary (GaugeAmbientAlgebra 2 2)) (hc : n * E = E * n) (M : GaugeAmbientAlgebra 2 2) :
    star (E * n) * (n * M * star n) * (E * n) = star E * M * E := by
  have c1 : ∀ Z, star n * (E * Z) = E * (star n * Z) := mul_left_comm_of_commute (star_mul_comm_of_commute_of_unitary hn hc)
  have c2 : ∀ Z, star n * (star E * Z) = star E * (star n * Z) := mul_left_comm_of_commute (star_mul_star_comm_of_commute hc)
  simp only [star_mul, mul_assoc, unitary_star_mul_mul_cancel hn, c1, c2, Unitary.star_mul_self_of_mem hn, mul_one]

theorem conj_mul_mul_eq_mul_conj_mul_of_commute (hn : n ∈ unitary (GaugeAmbientAlgebra 2 2)) (hc : n * E = E * n) (G Ty p h' : GaugeAmbientAlgebra 2 2) :
    E * n * G * star (E * n) * (n * (Ty * p) * h') = n * (E * G * star E * (Ty * p)) * h' := by
  have c2 : ∀ Z, star n * (star E * Z) = star E * (star n * Z) := mul_left_comm_of_commute (star_mul_star_comm_of_commute hc)
  have c4 : ∀ Z, n * (E * Z) = E * (n * Z) := mul_left_comm_of_commute hc
  simp only [star_mul, mul_assoc, unitary_star_mul_mul_cancel hn, c2, c4]
theorem iterate_mul_eq_mul_pow_three_of_commute (n K h' : GaugeAmbientAlgebra 2 2) (hc : h' ^ 3 * K = K * h' ^ 3) :
    n * (n * (n * K * h') * h') * h' = n * (n * (n * h' ^ 3)) * K := by
  rw [pow_three] at hc ⊢; simp only [mul_assoc] at hc ⊢; rw [hc]
end

def torusHalfVector : Fin 4 → ℝ := ![1 / 2, 1 / 2, 0, 0]

theorem quaternionExpJ_zero : quaternionExpJ 0 = 1 := by ext <;> simp [quaternionExpJ]

theorem torusExp_last_coords_mul_comm (c d θ : ℝ) (g : GaugeAmbientAlgebra 2 2) : torusExp ![0, 0, c, d] θ * g = g * torusExp ![0, 0, c, d] θ := by
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · fin_cases i <;> simp [torusExp, quaternionExpJ_zero]
  · simp [torusExp, mul_comm]

theorem contDiff_torusExp_im {y : Fin 4 → ℝ} (hy : ContDiff ℝ ∞ (torusExp y)) : ContDiff ℝ ∞ (fun w : ℂ => torusExp y w.im) :=
  hy.comp Complex.imCLM.contDiff

theorem re_ofReal_add_ofReal_mul_I (x θ : ℝ) : ((x : ℂ) + (θ : ℂ) * Complex.I).re = x := by simp
theorem ofReal_add_mul_I_add_pi (x θ : ℝ) : ((x : ℂ) + ((θ + Real.pi : ℝ) : ℂ) * Complex.I) = ((x : ℂ) + (θ : ℂ) * Complex.I) + piMulI := by
  simp only [piMulI]; push_cast; ring

def farGaugeInTorusFrame (y0 : Fin 4 → ℝ) (p : GaugeAmbientAlgebra 2 2) (k₀ : ℂ → GaugeAmbientAlgebra 2 2) (w : ℂ) : GaugeAmbientAlgebra 2 2 :=
  star (torusExp torusHalfVector w.im) * (k₀ w * star (torusExp y0 w.im * p)) * torusExp torusHalfVector w.im
def farGaugeLatticeShifted (y0 : Fin 4 → ℝ) (p : GaugeAmbientAlgebra 2 2) (k₀ : ℂ → GaugeAmbientAlgebra 2 2) (a b : ℤ) (w : ℂ) : GaugeAmbientAlgebra 2 2 :=
  farGaugeInTorusFrame y0 p k₀ w * star (torusExp ![0, 0, 2 * (a : ℝ), 2 * (b : ℝ)] w.im)
def gluedGauge (S : ℝ) (L lp : ℂ → GaugeAmbientAlgebra 2 2) (y : Fin 4 → ℝ) (p : GaugeAmbientAlgebra 2 2) (w : ℂ) : GaugeAmbientAlgebra 2 2 :=
  torusExp torusHalfVector w.im * gluedLoop S L lp w * star (torusExp torusHalfVector w.im) * (torusExp y w.im * p)

end GluedLoopGauge
open GluedLoopGauge

theorem torusGaugeGluing_holds [Fact TypeClassificationProperties] [Fact ActionKernelProperties] [Fact PeriodicLoopNullhomotopicModTorus] [Fact FrameChangeActionProperties] : TorusGaugeGluing := by
  intro h γ S k₀ hh hγ hh3 hk₀ hrel
  obtain ⟨hT1, hT2, -, -, hT5, hT6, -⟩ := (Fact.out : TypeClassificationProperties)
  obtain ⟨-, -, hG, -, hεc, hεε, -, -, -, -, -, -, -, hnE, -⟩ := (Fact.out : ActionKernelProperties)
  obtain ⟨-, -, -, -, -, -, -, -, hnU, htU, htadd, htn, -⟩ := (Fact.out : FrameChangeActionProperties)
  obtain ⟨hγc, hγγ, hγs, hγmul, -⟩ := hG γ hγ
  have hγU : γ ∈ unitary (GaugeAmbientAlgebra 2 2) := hγ.1
  have hh'U : γ * h ∈ unitary (GaugeAmbientAlgebra 2 2) := mul_mem hγU hh
  have hh3c : ∀ g, h ^ 3 * g = g * h ^ 3 := by
    intro g
    have hX := (hG _ hh3).1
    calc h ^ 3 * g = h ^ 3 * centralInvolution * (centralInvolution * g) := by rw [← mul_assoc, mul_assoc (h ^ 3), hεε, mul_one]
      _ = h ^ 3 * centralInvolution * (g * centralInvolution) := by rw [hεc g]
      _ = g * (h ^ 3 * centralInvolution) * centralInvolution := by rw [← mul_assoc, hX]
      _ = g * h ^ 3 := by rw [mul_assoc g, mul_assoc (h ^ 3), hεε, mul_one]
  have hC : (γ * h) ^ 3 = γ * h ^ 3 := by
    rw [(Commute.mul_pow (hγc h) 3)]
    congr 1
    rw [pow_succ, sq, hγγ, one_mul]
  have hCc : ∀ g, (γ * h) ^ 3 * g = g * (γ * h) ^ 3 := by
    intro g; rw [hC, mul_assoc, hh3c, ← mul_assoc, hγc, mul_assoc]
  obtain ⟨p, hpU, y0, hAlc, hp⟩ := hT1 (γ * h) hh'U
  have hconj : ∀ X : GaugeAmbientAlgebra 2 2, (p * X * star p) ^ 3 = p * X ^ 3 * star p := by
    intro X; simp only [pow_three, mul_assoc, unitary_star_mul_mul_cancel hpU]
  have hpow : typeIsotropy y0 ^ 3 = (γ * h) ^ 3 := by
    rw [← hp, hconj, ← hCc p, mul_assoc, Unitary.mul_star_self_of_mem hpU, mul_one]
  have hy0TT : y0 ∈ allTypes := by
    rw [← (hT2 y0).2.1 hAlc, hpow, hC, mul_assoc]
    exact (hγmul _ hh3).1
  have cn : ∀ y θ, imaginaryUnitGauge * torusExp y θ = torusExp y θ * imaginaryUnitGauge := fun y θ => (htn y θ).symm
  have hEπ : ∀ θ, torusExp torusHalfVector (θ + Real.pi) = torusExp torusHalfVector θ * imaginaryUnitGauge := by
    intro θ; rw [htadd, hnE]; rfl
  have hk₀π : ∀ w : ℂ, S < w.re → k₀ (w + piMulI) = imaginaryUnitGauge * k₀ w * (γ * h) :=
    fun w hw => eq_of_mul_eq_central_star_mul hnU hγc hγγ (hrel w hw)
  have hTπ : ∀ y', typeIsotropy y' = typeIsotropy y0 → torusExp y' Real.pi * p = imaginaryUnitGauge * (p * (γ * h)) := by
    intro y' hy'
    have e1 : torusExp y' Real.pi = imaginaryUnitGauge * typeIsotropy y' := by
      rw [typeIsotropy, ← mul_assoc, cn, mul_assoc, Unitary.mul_star_self_of_mem hnU, mul_one]
    rw [e1, hy', ← hp]
    simp only [mul_assoc, Unitary.star_mul_self_of_mem hpU, mul_one]
  have hkiπ : ∀ y', typeIsotropy y' = typeIsotropy y0 → ∀ θ, torusExp y' (θ + Real.pi) * p = imaginaryUnitGauge * (torusExp y' θ * p) * (γ * h) := by
    intro y' hy' θ
    rw [htadd, mul_assoc, hTπ y' hy', ← mul_assoc, ← cn]
    simp only [mul_assoc]
  have hEcd : ContDiff ℝ ∞ (fun w : ℂ => torusExp torusHalfVector w.im) := contDiff_torusExp_im (hT6 torusHalfVector).1
  have hl0cd : ContDiffOn ℝ ∞ (farGaugeInTorusFrame y0 p k₀) {w | S < w.re} :=
    ((contDiffOn_star hEcd.contDiffOn).mul (hk₀.contDiffOn.mul (contDiffOn_star ((contDiff_torusExp_im (hT6 y0).1).mul
      contDiff_const).contDiffOn))).mul hEcd.contDiffOn
  have hl0u : ∀ w : ℂ, S < w.re → farGaugeInTorusFrame y0 p k₀ w ∈ unitary (GaugeAmbientAlgebra 2 2) := fun w hw =>
    mul_mem (mul_mem (Unitary.star_mem (htU _ _)) (mul_mem (hk₀.mem_unitary w hw)
      (Unitary.star_mem (mul_mem (htU _ _) hpU)))) (htU _ _)
  have hl0per : ∀ w : ℂ, S < w.re → farGaugeInTorusFrame y0 p k₀ (w + piMulI) = farGaugeInTorusFrame y0 p k₀ w := by
    intro w hw
    unfold farGaugeInTorusFrame
    rw [add_piMulI_im, hEπ, hk₀π w hw, hkiπ y0 rfl, mul_star_mul_eq_conj_of_unitary_right hh'U, star_mul_conj_mul_eq_of_commute hnU (cn _ _)]
  obtain ⟨a, b, L, hL, hLper, hL0, hL1⟩ := (Fact.out : PeriodicLoopNullhomotopicModTorus)
    (fun θ => farGaugeInTorusFrame y0 p k₀ (((S + 1 : ℝ) : ℂ) + (θ : ℂ) * Complex.I))
    (hl0cd.comp_contDiff (contDiff_const.add (Complex.ofRealCLM.contDiff.mul contDiff_const))
      (fun θ => by
        show S < (((S + 1 : ℝ) : ℂ) + (θ : ℂ) * Complex.I).re
        rw [re_ofReal_add_ofReal_mul_I]; linarith))
    (fun θ => hl0u _ (by rw [re_ofReal_add_ofReal_mul_I]; linarith))
    (fun θ => by
      show farGaugeInTorusFrame y0 p k₀ (((S + 1 : ℝ) : ℂ) + ((θ + Real.pi : ℝ) : ℂ) * Complex.I) = _
      rw [ofReal_add_mul_I_add_pi, hl0per _ (by rw [re_ofReal_add_ofReal_mul_I]; linarith)])
  set y := evenLatticeShift y0 a b with hydef
  have hyY : typeIsotropy y = typeIsotropy y0 := ((hT2 y0).2.2 a b).1
  have hyTT : y ∈ allTypes := ((hT2 y0).2.2 a b).2.1 hy0TT
  have hyT : ∀ θ, torusExp y θ = torusExp ![0, 0, 2 * (a : ℝ), 2 * (b : ℝ)] θ * torusExp y0 θ :=
    ((hT2 y0).2.2 a b).2.2
  have hTπ1 : torusExp ![0, 0, 2 * (a : ℝ), 2 * (b : ℝ)] Real.pi = 1 := by
    have e := (hTπ y hyY).trans (hTπ y0 rfl).symm
    rw [hyT] at e
    calc torusExp ![0, 0, 2 * (a : ℝ), 2 * (b : ℝ)] Real.pi
        = torusExp ![0, 0, 2 * (a : ℝ), 2 * (b : ℝ)] Real.pi * torusExp y0 Real.pi * p * star p *
          star (torusExp y0 Real.pi) := by
          simp only [mul_assoc, unitary_mul_star_mul_cancel hpU, Unitary.mul_star_self_of_mem (htU _ _), mul_one]
      _ = torusExp y0 Real.pi * p * star p * star (torusExp y0 Real.pi) := by rw [e]
      _ = 1 := by simp only [mul_assoc, unitary_mul_star_mul_cancel hpU, Unitary.mul_star_self_of_mem (htU _ _)]
  have hsm : ContDiffOn ℝ ∞ (farGaugeLatticeShifted y0 p k₀ a b) {w | S < w.re} :=
    hl0cd.mul (contDiffOn_star (contDiff_torusExp_im (hT6 _).1).contDiffOn)
  have hu : ∀ w : ℂ, S < w.re → farGaugeLatticeShifted y0 p k₀ a b w ∈ unitary (GaugeAmbientAlgebra 2 2) := fun w hw =>
    mul_mem (hl0u w hw) (Unitary.star_mem (htU _ _))
  have hper : ∀ w : ℂ, S < w.re → farGaugeLatticeShifted y0 p k₀ a b (w + piMulI) = farGaugeLatticeShifted y0 p k₀ a b w := by
    intro w hw
    unfold farGaugeLatticeShifted
    rw [hl0per w hw, add_piMulI_im, htadd, hTπ1, mul_one]
  have hL1' : ∀ w : ℂ, 1 ≤ w.re → L w = farGaugeLatticeShifted y0 p k₀ a b (withRe (S + 1) w) := by
    intro w hw
    have e := hL1 w hw
    unfold farGaugeLatticeShifted
    rw [withRe_im]
    change L w * _ = farGaugeInTorusFrame y0 p k₀ (withRe (S + 1) w) at e
    rw [← e, mul_assoc, Unitary.mul_star_self_of_mem (htU _ _), mul_one]
  have gI := isSmoothUnitaryGauge_gluedLoop S L _ hsm hu hper hL hLper hL0 hL1'
  have kπ : ∀ w, gluedGauge S L (farGaugeLatticeShifted y0 p k₀ a b) y p (w + piMulI) = imaginaryUnitGauge * gluedGauge S L (farGaugeLatticeShifted y0 p k₀ a b) y p w * (γ * h) := by
    intro w
    unfold gluedGauge
    rw [add_piMulI_im, hEπ, gluedLoop_add_piMulI S L _ hsm hu hper hL hLper hL0 hL1' w, hkiπ y hyY, conj_mul_mul_eq_mul_conj_mul_of_commute hnU (cn _ _)]
  refine ⟨y, hyTT, p, hpU, gluedGauge S L (farGaugeLatticeShifted y0 p k₀ a b) y p, ⟨?_, fun w _ => ?_⟩, fun w _ => ?_, fun w hw => ?_,
    fun w hw => ?_, fun w => ?_⟩
  · exact (((hEcd.mul (contDiffOn_univ.mp gI.contDiffOn)).mul (contDiff_star hEcd)).mul
      ((contDiff_torusExp_im (hT6 y).1).mul contDiff_const)).contDiffOn
  · exact mul_mem (mul_mem (mul_mem (htU _ _) (gI.mem_unitary w trivial)) (Unitary.star_mem (htU _ _)))
      (mul_mem (htU _ _) hpU)
  · exact mul_eq_central_star_mul_of_eq hnU hγc hγγ (kπ w)
  · unfold gluedGauge
    rw [gluedLoop_eq_one_of_re_le S L _ hsm hu hper hL hLper hL0 hL1' w hw, mul_one, Unitary.mul_star_self_of_mem (htU _ _),
      one_mul]
    rfl
  · unfold gluedGauge
    rw [gluedLoop_eq_of_le_re S L _ hsm hu hper hL hLper hL0 hL1' w hw]
    unfold farGaugeLatticeShifted farGaugeInTorusFrame
    rw [hyT]
    have cT : ∀ Z, star (torusExp ![0, 0, 2 * (a : ℝ), 2 * (b : ℝ)] w.im) * (star (torusExp torusHalfVector w.im) * Z) =
        star (torusExp torusHalfVector w.im) * (star (torusExp ![0, 0, 2 * (a : ℝ), 2 * (b : ℝ)] w.im) * Z) :=
      mul_left_comm_of_commute (star_mul_comm_of_commute_of_unitary (htU _ _) (torusExp_last_coords_mul_comm _ _ _ _))
    simp only [star_mul, mul_assoc, unitary_mul_star_mul_cancel (htU torusHalfVector w.im), cT, unitary_star_mul_mul_cancel (htU ![0, 0, 2 * (a : ℝ), 2 * (b : ℝ)] w.im),
      unitary_star_mul_mul_cancel (htU y0 w.im), Unitary.star_mul_self_of_mem hpU, mul_one]
  · have hneg : ∀ θ, torusExp (-y) θ = star (torusExp y θ) := by
      intro θ
      rw [(hT5 y y θ).2.1, show -y = (-1 : ℝ) • y by simp, (hT5 y y θ).2.2, neg_one_mul]
    have hHn : typeIsotropy y * imaginaryUnitGauge = imaginaryUnitGauge * typeIsotropy y := by
      rw [typeIsotropy, mul_assoc, Unitary.star_mul_self_of_mem hnU, mul_one, ← mul_assoc, cn, mul_assoc,
        Unitary.mul_star_self_of_mem hnU, mul_one]
    have e1 : torusExp y Real.pi = imaginaryUnitGauge * typeIsotropy y := by
      rw [typeIsotropy, ← mul_assoc, cn, mul_assoc, Unitary.mul_star_self_of_mem hnU, mul_one]
    have h3π : torusExp y (3 * Real.pi) = imaginaryUnitGauge * (imaginaryUnitGauge * (imaginaryUnitGauge * (γ * h) ^ 3)) := by
      have e3 : 3 * Real.pi = Real.pi + Real.pi + Real.pi := by ring
      rw [e3, htadd, htadd, e1, ← hpow, ← hyY, pow_three]
      simp only [mul_assoc, mul_left_comm_of_commute hHn]
    have hk3 : gluedGauge S L (farGaugeLatticeShifted y0 p k₀ a b) y p (w + 3 * piMulI) =
        torusExp y (3 * Real.pi) * gluedGauge S L (farGaugeLatticeShifted y0 p k₀ a b) y p w := by
      have e : w + 3 * piMulI = w + piMulI + piMulI + piMulI := by ring
      rw [e, kπ, kπ, kπ, h3π, iterate_mul_eq_mul_pow_three_of_commute imaginaryUnitGauge _ (γ * h) (hCc _)]
    have him3 : (w + 3 * piMulI).im = w.im + 3 * Real.pi := by simp [piMulI]
    show torusExp (-y) (w + 3 * piMulI).im * gluedGauge S L (farGaugeLatticeShifted y0 p k₀ a b) y p (w + 3 * piMulI) =
      torusExp (-y) w.im * gluedGauge S L (farGaugeLatticeShifted y0 p k₀ a b) y p w
    rw [hk3, him3, hneg, hneg, show w.im + 3 * Real.pi = 3 * Real.pi + w.im by ring, htadd, star_mul,
      mul_assoc, unitary_star_mul_mul_cancel (htU _ _)]

instance instFactTorusGaugeGluing [Fact TypeClassificationProperties] [Fact ActionKernelProperties] [Fact PeriodicLoopNullhomotopicModTorus]
    [Fact FrameChangeActionProperties] : Fact TorusGaugeGluing := ⟨torusGaugeGluing_holds⟩
end MonopoleEquations
