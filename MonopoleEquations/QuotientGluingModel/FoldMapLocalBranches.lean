import MonopoleEquations.QuotientGluingModel.HorizontalDeckFoldExistence
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
open scoped Manifold ContDiff Topology ComplexConjugate Real
open Set Metric Complex FourManifoldQuotient MonopoleEquations.BubbleGluing
noncomputable section
namespace MonopoleEquations.FoldMapLocalBranches

variable (g : GluingData)

def localLogRe (p : ComplexTwoSpace) (s : ℝ) (u : ComplexTwoSpace) : ℝ := s + (Complex.log (u.2 / p.2)).re

def localLogArg (p : ComplexTwoSpace) (θ : ℝ) (u : ComplexTwoSpace) : ℝ := θ + (Complex.log (u.2 / p.2)).im

def foldRadialCoord (σ Θ : ℝ) (j : ℤ) : ℝ := (areaCoordHomeomorph g).symm (-g.areaCoord σ - g.twists.angularTwist Θ + j)

def foldLocalBranch (p : ComplexTwoSpace) (s θ : ℝ) (j : ℤ) (u : ComplexTwoSpace) : ComplexTwoSpace :=
  ((-1) ^ j * foldPhaseFactor g (localLogRe p s u) (localLogArg p θ u) / conj u.1,
    exp ((foldRadialCoord g (localLogRe p s u) (localLogArg p θ u) j : ℂ) + (localLogArg p θ u : ℂ) * I))

lemma areaCoord_foldRadialCoord (σ Θ : ℝ) (j : ℤ) : g.areaCoord (foldRadialCoord g σ Θ j) = -g.areaCoord σ - g.twists.angularTwist Θ + j := areaCoord_areaCoordHomeomorph_symm g _

lemma snd_eq_exp_localLogRe_add_localLogArg_mul_I {p u : ComplexTwoSpace} {s θ : ℝ} (hp : p.2 = exp (s + θ * I)) (hu : u.2 ≠ 0) :
    u.2 = exp ((localLogRe p s u : ℂ) + (localLogArg p θ u : ℂ) * I) := by
  have hp2 : p.2 ≠ 0 := hp ▸ exp_ne_zero _
  have he := Complex.exp_log (div_ne_zero hu hp2)
  unfold localLogRe localLogArg
  generalize Complex.log (u.2 / p.2) = z at he ⊢
  push_cast
  rw [show (s : ℂ) + z.re + ((θ : ℂ) + z.im) * I = (s + θ * I) + (z.re + z.im * I) by ring,
    exp_add, ← hp, re_add_im, he]
  field_simp

lemma horizontalDeckFoldRel_foldLocalBranch {p u : ComplexTwoSpace} {s θ : ℝ} (j : ℤ) (hp : p.2 = exp (s + θ * I))
    (hu : u.2 ≠ 0) : g.HorizontalDeckFoldRel u (foldLocalBranch g p s θ j u) :=
  ⟨localLogRe p s u, foldRadialCoord g (localLogRe p s u) (localLogArg p θ u) j, localLogArg p θ u, j, snd_eq_exp_localLogRe_add_localLogArg_mul_I hp hu, rfl, areaCoord_foldRadialCoord g _ _ _, rfl⟩

lemma foldRadialCoord_eq_of_areaCoord_eq {s s' θ : ℝ} {j : ℤ} (h3 : g.areaCoord s' = -g.areaCoord s - g.twists.angularTwist θ + j) :
    foldRadialCoord g s θ j = s' := areaCoordHomeomorph_symm_eq_of_areaCoord_eq g h3

lemma foldLocalBranch_self_eq {p p' : ComplexTwoSpace} {s s' θ : ℝ} {j : ℤ} (h1 : p.2 = exp (s + θ * I))
    (h2 : p'.2 = exp (s' + θ * I)) (h3 : g.areaCoord s' = -g.areaCoord s - g.twists.angularTwist θ + j)
    (h4 : p'.1 = (-1) ^ j * foldPhaseFactor g s θ / conj p.1) : foldLocalBranch g p s θ j p = p' := by
  have hp2 : p.2 ≠ 0 := h1 ▸ exp_ne_zero _
  have hl : Complex.log (p.2 / p.2) = 0 := by rw [div_self hp2, log_one]
  have hs : localLogRe p s p = s := by simp [localLogRe, hl]
  have hθ : localLogArg p θ p = θ := by simp [localLogArg, hl]
  refine Prod.ext ?_ ?_
  · show (-1) ^ j * foldPhaseFactor g (localLogRe p s p) (localLogArg p θ p) / conj p.1 = p'.1; rw [hs, hθ, h4]
  · show exp ((foldRadialCoord g (localLogRe p s p) (localLogArg p θ p) j : ℂ) + (localLogArg p θ p : ℂ) * I) = p'.2
    rw [hs, hθ, foldRadialCoord_eq_of_areaCoord_eq g h3, h2]

lemma foldLocalBranch_foldLocalBranch {p p' v : ComplexTwoSpace} {s s' θ : ℝ} {j : ℤ} (h1 : p.2 = exp (s + θ * I))
    (h2 : p'.2 = exp (s' + θ * I)) (hv : v.2 ≠ 0) :
    foldLocalBranch g p' s' θ j (foldLocalBranch g p s θ j v) = v := by
  set σ := localLogRe p s v
  set Θ := localLogArg p θ v
  set σ' := foldRadialCoord g σ Θ j
  have hw2 : (foldLocalBranch g p s θ j v).2 = exp ((σ' : ℂ) + (Θ : ℂ) * I) := rfl
  have hw1 : (foldLocalBranch g p s θ j v).1 = (-1) ^ j * foldPhaseFactor g σ Θ / conj v.1 := rfl
  have hq : (foldLocalBranch g p s θ j v).2 / p'.2 = exp (((σ' - s' : ℝ) : ℂ) + ((Θ - θ : ℝ) : ℂ) * I) := by
    rw [hw2, h2, ← exp_sub]; congr 1; push_cast; ring
  have him : Θ - θ = (Complex.log (v.2 / p.2)).im := by simp only [Θ, localLogArg]; ring
  have hlog : Complex.log ((foldLocalBranch g p s θ j v).2 / p'.2) = ((σ' - s' : ℝ) : ℂ) + ((Θ - θ : ℝ) : ℂ) * I := by
    rw [hq, log_exp]
    · simp only [add_im, ofReal_im, mul_im, I_re, I_im, ofReal_re, mul_zero, mul_one, zero_add]
      rw [him, log_im]; linarith [neg_pi_lt_arg (v.2 / p.2)]
    · simp only [add_im, ofReal_im, mul_im, I_re, I_im, ofReal_re, mul_zero, mul_one, zero_add]
      rw [him, log_im]; linarith [arg_le_pi (v.2 / p.2)]
  have hs2 : localLogRe p' s' (foldLocalBranch g p s θ j v) = σ' := by
    simp only [localLogRe, hlog, add_re, ofReal_re, mul_re, I_re, I_im, ofReal_im, mul_zero, mul_one,
      sub_zero]; ring
  have hθ2 : localLogArg p' θ (foldLocalBranch g p s θ j v) = Θ := by
    simp only [localLogArg, hlog, add_im, ofReal_re, mul_im, I_re, I_im, ofReal_im, mul_zero, mul_one,
      zero_add]; ring
  have hS' := areaCoord_foldRadialCoord g σ Θ j
  refine Prod.ext ?_ ?_
  · show (-1) ^ j * foldPhaseFactor g (localLogRe p' s' (foldLocalBranch g p s θ j v)) (localLogArg p' θ (foldLocalBranch g p s θ j v)) /
      conj (foldLocalBranch g p s θ j v).1 = v.1
    rw [hs2, hθ2, hw1]; exact foldPhaseFactor_div_conj_div_conj_of_areaCoord_eq g σ σ' Θ j hS' v.1
  · show exp ((foldRadialCoord g (localLogRe p' s' (foldLocalBranch g p s θ j v)) (localLogArg p' θ (foldLocalBranch g p s θ j v)) j : ℂ) +
      (localLogArg p' θ (foldLocalBranch g p s θ j v) : ℂ) * I) = v.2
    have hback : foldRadialCoord g σ' Θ j = σ := by
      apply foldRadialCoord_eq_of_areaCoord_eq g; rw [hS']; ring
    rw [hs2, hθ2, hback]; exact (snd_eq_exp_localLogRe_add_localLogArg_mul_I h1 hv).symm

lemma contDiffAt_foldLocalBranch {p v : ComplexTwoSpace} (s θ : ℝ) (j : ℤ) (hp2 : p.2 ≠ 0) (hv1 : v.1 ≠ 0)
    (hv : v.2 / p.2 ∈ slitPlane) : ContDiffAt ℝ ∞ (foldLocalBranch g p s θ j) v := by
  have hL : ContDiffAt ℝ ∞ (fun u : ComplexTwoSpace => Complex.log (u.2 / p.2)) v :=
    ((Complex.contDiffAt_log hv).restrict_scalars ℝ).comp v (contDiffAt_snd.div_const p.2)
  have hsig : ContDiffAt ℝ ∞ (localLogRe p s) v :=
    contDiffAt_const.add (Complex.reCLM.contDiff.contDiffAt.comp v hL)
  have hTh : ContDiffAt ℝ ∞ (localLogArg p θ) v :=
    contDiffAt_const.add (Complex.imCLM.contDiff.contDiffAt.comp v hL)
  have hSs : ContDiffAt ℝ ∞ (fun u => g.areaCoord (localLogRe p s u)) v := g.contDiff_areaCoord.contDiffAt.comp v hsig
  have hg : ContDiffAt ℝ ∞ (fun u => g.twists.angularTwist (localLogArg p θ u)) v := g.twists.contDiff_angularTwist.contDiffAt.comp v hTh
  have hb1 : ContDiffAt ℝ ∞ (fun u => g.twists.areaTwist (-g.areaCoord (localLogRe p s u) - g.twists.angularTwist (localLogArg p θ u))) v :=
    g.twists.contDiff_areaTwist.contDiffAt.comp v (hSs.neg.sub hg)
  have hb2 : ContDiffAt ℝ ∞ (fun u => g.twists.areaTwist (g.areaCoord (localLogRe p s u))) v :=
    g.twists.contDiff_areaTwist.contDiffAt.comp v hSs
  have hA : ContDiffAt ℝ ∞ (fun u => ((g.twists.areaTwist (-g.areaCoord (localLogRe p s u) - g.twists.angularTwist (localLogArg p θ u)) -
      g.twists.areaTwist (g.areaCoord (localLogRe p s u)) : ℝ) : ℂ)) v :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp v (hb1.sub hb2)
  have hE : ContDiffAt ℝ ∞ (fun u => foldPhaseFactor g (localLogRe p s u) (localLogArg p θ u)) v :=
    ((contDiffAt_const.mul hA).mul contDiffAt_const).cexp
  have hfst : ContDiffAt ℝ ∞ (fun u : ComplexTwoSpace => u.1) v := contDiffAt_fst
  have hinv0 : ContDiffAt ℝ ∞ (fun u : ComplexTwoSpace => ((Complex.conjCLE : ℂ →L[ℝ] ℂ) u.1)⁻¹) v :=
    ((Complex.conjCLE : ℂ →L[ℝ] ℂ).contDiff.contDiffAt.comp v hfst).inv (by simpa using hv1)
  have hinv : ContDiffAt ℝ ∞ (fun u : ComplexTwoSpace => (conj u.1)⁻¹) v := by
    have : (fun u : ComplexTwoSpace => (conj u.1)⁻¹) = fun u => ((Complex.conjCLE : ℂ →L[ℝ] ℂ) u.1)⁻¹ := by
      funext u; simp
    rw [this]; exact hinv0
  have hsig'r : ContDiffAt ℝ ∞ (fun u => foldRadialCoord g (localLogRe p s u) (localLogArg p θ u) j) v :=
    (contDiff_areaCoordHomeomorph_symm g).contDiffAt.comp v ((hSs.neg.sub hg).add contDiffAt_const)
  have hsig' : ContDiffAt ℝ ∞ (fun u => ((foldRadialCoord g (localLogRe p s u) (localLogArg p θ u) j : ℝ) : ℂ)) v :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp v hsig'r
  have hTh' : ContDiffAt ℝ ∞ (fun u => ((localLogArg p θ u : ℝ) : ℂ)) v :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp v hTh
  have hfun : foldLocalBranch g p s θ j = fun u => ((-1) ^ j * foldPhaseFactor g (localLogRe p s u) (localLogArg p θ u) * (conj u.1)⁻¹,
      exp ((foldRadialCoord g (localLogRe p s u) (localLogArg p θ u) j : ℂ) + (localLogArg p θ u : ℂ) * I)) := by
    funext u; simp only [foldLocalBranch, div_eq_mul_inv]
  rw [hfun]
  exact ((contDiffAt_const.mul hE).mul hinv).prodMk (hsig'.add (hTh'.mul contDiffAt_const)).cexp

lemma eventually_fst_ne_zero_and_div_mem_slitPlane {p : ComplexTwoSpace} (hp1 : p.1 ≠ 0) (hp2 : p.2 ≠ 0) :
    ∀ᶠ v in 𝓝 p, v.1 ≠ 0 ∧ v.2 / p.2 ∈ slitPlane :=
  (continuous_fst.continuousAt.eventually_ne hp1).and
    ((continuous_snd.div_const p.2).continuousAt.eventually_mem
      (Complex.isOpen_slitPlane.mem_nhds (by rw [div_self hp2]; exact one_mem_slitPlane)))

lemma exists_isSmoothLocalDiffeomorphAt_horizontalDeckFoldRel (hL : LocalDiffeomorphCriteria) {p p' : ComplexTwoSpace} (hp1 : p.1 ≠ 0) (h : g.HorizontalDeckFoldRel p p') :
    ∃ φ : ComplexTwoSpace → ComplexTwoSpace, IsSmoothLocalDiffeomorphAt φ p ∧ φ p = p' ∧ ∀ᶠ u in 𝓝 p, g.HorizontalDeckFoldRel u (φ u) := by
  obtain ⟨s, s', θ, j, h1, h2, h3, h4⟩ := h
  have h4' : p'.1 = (-1) ^ j * foldPhaseFactor g s θ / conj p.1 := h4
  have hp2 : p.2 ≠ 0 := h1 ▸ exp_ne_zero _
  have hp'2 : p'.2 ≠ 0 := h2 ▸ exp_ne_zero _
  have hp'1 : p'.1 ≠ 0 := by
    rw [h4', ← norm_pos_iff, norm_neg_one_zpow_mul_foldPhaseFactor_div_conj]; exact inv_pos.mpr (norm_pos_iff.mpr hp1)
  have hself := foldLocalBranch_self_eq g h1 h2 h3 h4'
  have hne2 : ∀ {q u : ComplexTwoSpace}, u.2 / q.2 ∈ slitPlane → u.2 ≠ 0 := fun hu =>
    (div_ne_zero_iff.mp (slitPlane_ne_zero hu)).1
  refine ⟨foldLocalBranch g p s θ j, ?_, hself, ?_⟩
  · refine hL.2.1 _ (foldLocalBranch g p' s' θ j) p ?_ ?_
    · filter_upwards [eventually_fst_ne_zero_and_div_mem_slitPlane hp1 hp2] with v hv
      exact ⟨contDiffAt_foldLocalBranch g s θ j hp2 hv.1 hv.2, foldLocalBranch_foldLocalBranch g h1 h2 (hne2 hv.2)⟩
    · rw [hself]
      filter_upwards [eventually_fst_ne_zero_and_div_mem_slitPlane hp'1 hp'2] with v hv
      exact contDiffAt_foldLocalBranch g s' θ j hp'2 hv.1 hv.2
  · filter_upwards [eventually_fst_ne_zero_and_div_mem_slitPlane hp1 hp2] with u hu
    exact horizontalDeckFoldRel_foldLocalBranch g j h1 (hne2 hu.2)

end MonopoleEquations.FoldMapLocalBranches
