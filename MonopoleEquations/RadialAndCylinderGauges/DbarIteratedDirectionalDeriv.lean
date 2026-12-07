import MonopoleEquations.RadialAndCylinderGauges.IteratedDirectionalDeriv
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Filter Metric
noncomputable section
namespace MonopoleEquations
namespace LocalDbarEstimates
open PlanarFieldEquations

section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma norm_apply_of_isOrthogonalComplexStructure {J : E →L[ℝ] E} (hJ : IsOrthogonalComplexStructure J) (v : E) : ‖J v‖ = ‖v‖ := by
  have h : ‖J v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, hJ.2, hJ.1, inner_neg_right, neg_neg]
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h

lemma norm_dbar_le {J : E →L[ℝ] E} (hJ : IsOrthogonalComplexStructure J) (u : ℂ → E) (z : ℂ) : ‖dbar J u z‖ ≤ ‖derivAlongReal u z‖ + ‖derivAlongImag u z‖ := by
  unfold dbar
  exact (norm_sub_le _ _).trans (by rw [norm_apply_of_isOrthogonalComplexStructure hJ])

lemma fderiv_fderiv_apply_eq {g : ℂ → E} {z : ℂ} (hg : ContDiffAt ℝ ∞ g z) (v w : ℂ) :
    fderiv ℝ (fun y => fderiv ℝ g y v) z w = fderiv ℝ (fderiv ℝ g) z w v := by
  have hd : DifferentiableAt ℝ (fderiv ℝ g) z :=
    (hg.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero
  rw [fderiv_clm_apply hd (differentiableAt_const v)]
  simp

lemma dbar_fderiv_apply_comm (J : E →L[ℝ] E) {g : ℂ → E} {z : ℂ} (hg : ContDiffAt ℝ ∞ g z) (v : ℂ) :
    dbar J (fun y => fderiv ℝ g y v) z = fderiv ℝ (dbar J g) z v := by
  have hd : DifferentiableAt ℝ (fderiv ℝ g) z :=
    (hg.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero
  have hs := hg.isSymmSndFDerivAt (by simp only [minSmoothness_of_isRCLikeNormedField]; decide)
  let L : (ℂ →L[ℝ] E) →L[ℝ] E :=
    ContinuousLinearMap.apply ℝ E 1 - J.comp (ContinuousLinearMap.apply ℝ E Complex.I)
  have e1 : dbar J g = fun y => L (fderiv ℝ g y) := by
    funext y; simp [L, dbar, derivAlongReal, derivAlongImag]
  have e2 : fderiv ℝ (dbar J g) z = L.comp (fderiv ℝ (fderiv ℝ g) z) := by
    rw [e1]; exact (L.hasFDerivAt.comp z hd.hasFDerivAt).fderiv
  rw [e2]
  simp only [dbar, derivAlongReal, derivAlongImag, fderiv_fderiv_apply_eq hg, L, ContinuousLinearMap.comp_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.apply_apply]
  rw [hs 1 v, hs Complex.I v]

lemma derivAlongReal_iteratedDirectionalDeriv (f : ℂ → E) (k : ℕ) (w : Fin k → Bool) : derivAlongReal (iteratedDirectionalDeriv k w f) = iteratedDirectionalDeriv (k + 1) (Fin.cons false w) f := by
  funext z; simp [iteratedDirectionalDeriv, derivAlongReal, basisOneI]

lemma derivAlongImag_iteratedDirectionalDeriv (f : ℂ → E) (k : ℕ) (w : Fin k → Bool) : derivAlongImag (iteratedDirectionalDeriv k w f) = iteratedDirectionalDeriv (k + 1) (Fin.cons true w) f := by
  funext z; simp [iteratedDirectionalDeriv, derivAlongImag, basisOneI]

lemma norm_dbar_iteratedDirectionalDeriv_le {J : E →L[ℝ] E} (hJ : IsOrthogonalComplexStructure J) {f : ℂ → E} {U : Set ℂ} (hf : ContDiffOn ℝ ∞ f U)
    (hU : IsOpen U) (k : ℕ) (w : Fin k → Bool) {z : ℂ} (hz : z ∈ U) :
    ‖dbar J (iteratedDirectionalDeriv k w f) z‖ ≤ 2 * iteratedFDerivNorm (k + 1) f z := by
  refine (norm_dbar_le hJ _ z).trans ?_
  rw [derivAlongReal_iteratedDirectionalDeriv, derivAlongImag_iteratedDirectionalDeriv]
  linarith [norm_iteratedDirectionalDeriv_le hf hU (k + 1) (Fin.cons false w) hz, norm_iteratedDirectionalDeriv_le hf hU (k + 1) (Fin.cons true w) hz]

lemma norm_dbar_dbar_iteratedDirectionalDeriv_le {J : E →L[ℝ] E} (hJ : IsOrthogonalComplexStructure J) {f : ℂ → E} {U : Set ℂ} (hf : ContDiffOn ℝ ∞ f U)
    (hU : IsOpen U) (k : ℕ) (w : Fin k → Bool) {z : ℂ} (hz : z ∈ U) :
    ‖dbar J (dbar J (iteratedDirectionalDeriv k w f)) z‖ ≤ 4 * iteratedFDerivNorm (k + 2) f z := by
  have hg := contDiffAt_of_contDiffOn_of_isOpen (contDiffOn_iteratedDirectionalDeriv hf hU k w) hU hz
  refine (norm_dbar_le hJ _ z).trans ?_
  have h1 : derivAlongReal (dbar J (iteratedDirectionalDeriv k w f)) z = dbar J (derivAlongReal (iteratedDirectionalDeriv k w f)) z := (dbar_fderiv_apply_comm J hg 1).symm
  have h2 : derivAlongImag (dbar J (iteratedDirectionalDeriv k w f)) z = dbar J (derivAlongImag (iteratedDirectionalDeriv k w f)) z := (dbar_fderiv_apply_comm J hg Complex.I).symm
  rw [h1, h2, derivAlongReal_iteratedDirectionalDeriv, derivAlongImag_iteratedDirectionalDeriv]
  linarith [norm_dbar_iteratedDirectionalDeriv_le hJ hf hU (k + 1) (Fin.cons false w) hz, norm_dbar_iteratedDirectionalDeriv_le hJ hf hU (k + 1) (Fin.cons true w) hz]

lemma dbar_iteratedDirectionalDeriv_comm (J : E →L[ℝ] E) {g : ℂ → E} {U : Set ℂ} (hg : ContDiffOn ℝ ∞ g U) (hU : IsOpen U) :
    ∀ (k : ℕ) (w : Fin k → Bool), ∀ z ∈ U, dbar J (iteratedDirectionalDeriv k w g) z = iteratedDirectionalDeriv k w (dbar J g) z := by
  intro k
  induction k with
  | zero => intro w z _; rfl
  | succ k ih =>
    intro w z hz
    show dbar J (fun y => fderiv ℝ (iteratedDirectionalDeriv k (Fin.tail w) g) y (basisOneI (w 0))) z =
      fderiv ℝ (iteratedDirectionalDeriv k (Fin.tail w) (dbar J g)) z (basisOneI (w 0))
    rw [dbar_fderiv_apply_comm J (contDiffAt_of_contDiffOn_of_isOpen (contDiffOn_iteratedDirectionalDeriv hg hU k _) hU hz)]
    have h1 : dbar J (iteratedDirectionalDeriv k (Fin.tail w) g) =ᶠ[𝓝 z] iteratedDirectionalDeriv k (Fin.tail w) (dbar J g) :=
      Filter.eventually_of_mem (hU.mem_nhds hz) (fun y hy => ih (Fin.tail w) y hy)
    rw [h1.fderiv_eq]

lemma iteratedFDerivNorm_apply_add_le {f s : ℂ → E} {Z : ℂ → E →L[ℝ] E} {U : Set ℂ} (hf : ContDiffOn ℝ ∞ f U)
    (hs : ContDiffOn ℝ ∞ s U) (hZ : ContDiffOn ℝ ∞ Z U) (hU : IsOpen U) (k : ℕ) (K : ℝ)
    (hK : ∀ i ≤ k, ∀ z ∈ U, iteratedFDerivNorm i Z z ≤ K) {z : ℂ} (hz : z ∈ U) :
    iteratedFDerivNorm k (fun y => Z y (f y) + s y) z ≤
      ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * (K * iteratedFDerivNorm (k - i) f z) + iteratedFDerivNorm k s z := by
  have hZf : ContDiffOn ℝ ∞ (fun y => Z y (f y)) U := hZ.clm_apply hf
  have hk : ((k : ℕ∞ω)) ≤ ∞ := by
    rw [show ((∞ : ℕ∞ω)) = ((⊤ : ℕ∞) : ℕ∞ω) from rfl]; exact_mod_cast le_top
  have e : iteratedFDeriv ℝ k (fun y => Z y (f y) + s y) z =
      iteratedFDeriv ℝ k (fun y => Z y (f y)) z + iteratedFDeriv ℝ k s z :=
    iteratedFDeriv_add_apply ((contDiffAt_of_contDiffOn_of_isOpen hZf hU hz).of_le hk) ((contDiffAt_of_contDiffOn_of_isOpen hs hU hz).of_le hk)
  have L := norm_iteratedFDerivWithin_clm_apply hZ hf hU.uniqueDiffOn hz hk
  rw [iteratedFDerivWithin_of_isOpen k hU hz] at L
  rw [iteratedFDerivNorm, e]
  refine (norm_add_le _ _).trans (add_le_add (L.trans (le_of_eq_of_le (Finset.sum_congr rfl
    (fun i _ => by rw [iteratedFDerivWithin_of_isOpen i hU hz, iteratedFDerivWithin_of_isOpen (k - i) hU hz]))
    (Finset.sum_le_sum (fun i hi => ?_)))) le_rfl)
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)) (Nat.cast_nonneg _)
  exact hK i (by simpa [Nat.lt_succ_iff] using hi) z hz

end
end LocalDbarEstimates
end MonopoleEquations
