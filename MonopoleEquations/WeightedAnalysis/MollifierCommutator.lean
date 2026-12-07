import MonopoleEquations.WeightedAnalysis.MollificationConvergence
open scoped Topology RealInnerProductSpace ContDiff
open Filter MeasureTheory Metric
noncomputable section
namespace MonopoleEquations
open WeightedPuncturedPlane
namespace WeightedMollification

variable {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] {σ : W →L[ℝ] W}
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [FiniteDimensional ℝ W'] {σ' : W' →L[ℝ] W'}

def invLengthScaleSmul (B : ℂ → W →L[ℝ] W') (z : ℂ) : W →L[ℝ] W' := (lengthScale z)⁻¹ • B z
omit [FiniteDimensional ℝ W] [FiniteDimensional ℝ W'] in
theorem contDiffOn_invLengthScaleSmul [Fact ScaleFunctionsProperties] {B : ℂ → W →L[ℝ] W'} (hB : IsScaledDerivBounded 0 B) : ContDiffOn ℝ ∞ (invLengthScaleSmul B) originComplement :=
  ((Fact.out : ScaleFunctionsProperties).2.2.2.2.2.1.contDiffOn.inv fun z _ => (lengthScale_pos z).ne').smul hB.contDiffOn
omit [FiniteDimensional ℝ W] [FiniteDimensional ℝ W'] in
theorem isSmoothSupportedIn_invLengthScaleSmul_apply [Fact ScaleFunctionsProperties] {B : ℂ → W →L[ℝ] W'} (hB : IsScaledDerivBounded 0 B) {K : Set ℂ} (hK : K ⊆ originComplement) {g : ℂ → W}
    (hg : IsSmoothSupportedIn K g) : IsSmoothSupportedIn K fun w => invLengthScaleSmul B w (g w) :=
  isSmoothSupportedIn_of_zeros_subset hg hK le_rfl ((contDiffOn_invLengthScaleSmul hB).clm_apply hg.1.contDiffOn) fun z hz => by simp [hz]
omit [FiniteDimensional ℝ W] in
theorem fderiv_cutoff_smul_apply [Fact CutoffProperties] (n : ℕ) {f : ℂ → W} (hf : ContDiffOn ℝ ∞ f originComplement) {z : ℂ} (hz : z ∈ originComplement) (v : ℂ) :
    fderiv ℝ (fun w => exhaustionCutoff n w • f w) z v = exhaustionCutoff n z • fderiv ℝ f z v + fderiv ℝ (exhaustionCutoff n) z v • f z := by
  rw [fderiv_fun_smul ((isSmoothSupportedIn_tsupport_cutoff n).1.differentiable (by simp) z)
    ((hf.contDiffAt (isOpen_puncturedPlane.mem_nhds hz)).differentiableAt (by simp))]
  simp

theorem commutator_mollifier_apply_eq [Fact ScaleFunctionsProperties] [Fact WeightClassProperties] [Fact CutoffProperties] [Fact FlatConvolutionProperties] {P : rapidEquivariantSubmodule σ →ₗ[ℝ] rapidEquivariantSubmodule σ'}
    {γ : Fin 2 → W →L[ℝ] W'} {B : ℂ → W →L[ℝ] W'} (hP : RepresentsFirstOrderOperator P γ B) (hB : IsScaledDerivBounded 0 B) {n : ℕ} {ε : ℝ} (hε : 0 < ε)
    {J : rapidEquivariantSubmodule σ →ₗ[ℝ] rapidEquivariantSubmodule σ} {J' : rapidEquivariantSubmodule σ' →ₗ[ℝ] rapidEquivariantSubmodule σ'} (hJ : IsWeightedMollifier J (exhaustionCutoff n) (exhaustionCutoff n) ε)
    (hJ' : IsWeightedMollifier J' (fun z => exhaustionCutoff n z * (slowWeight z * lengthScale z)) (fun z => exhaustionCutoff n z * (slowWeight z * lengthScale z)⁻¹) ε) (u : rapidEquivariantSubmodule σ)
    {z : ℂ} (hz : z ∈ originComplement) : (P (J u) - J' (P u)).1 z =
      (slowWeight z * lengthScale z) • cutoffDerivTerm γ n (mollify ε fun w => exhaustionCutoff n w • u.1 w) z +
      exhaustionCutoff n z • ((slowWeight z * lengthScale z) • mollify ε (cutoffDerivTerm γ n u.1) z + (slowWeight z * lengthScale z) •
        (invLengthScaleSmul B z (mollify ε (fun w => exhaustionCutoff n w • u.1 w) z) - mollify ε (fun w => invLengthScaleSmul B w (exhaustionCutoff n w • u.1 w)) z)) := by
  have hK := tsupport_cutoff_subset_puncturedPlane n
  have hg := isSmoothSupportedIn_smul (isSmoothSupportedIn_tsupport_cutoff n) hK (contDiffOn_val u)
  set g : ℂ → W := fun w => exhaustionCutoff n w • u.1 w with hgd
  have hD : ∀ i, IsSmoothSupportedIn (tsupport (exhaustionCutoff n)) fun w => γ i (fderiv ℝ g w (coordDirection i)) := fun i =>
    isSmoothSupportedIn_of_zeros_subset (isSmoothSupportedIn_fderiv hg (coordDirection i)) hK le_rfl
      ((γ i).contDiff.comp_contDiffOn (isSmoothSupportedIn_fderiv hg (coordDirection i)).1.contDiffOn) fun w hw => by simp only [hw, map_zero]
  have hI : IsSmoothSupportedIn _ fun w => (exhaustionCutoff n w * (slowWeight w * lengthScale w)⁻¹) • (P u).1 w :=
    isSmoothSupportedIn_smul (isSmoothSupportedIn_mul (isSmoothSupportedIn_tsupport_cutoff n) hK (isWeight_slowWeight_mul_lengthScale.contDiffOn.inv fun z hz => (isWeight_slowWeight_mul_lengthScale.pos z hz).ne')) hK (contDiffOn_val (P u))
  have hE := isSmoothSupportedIn_cutoffDerivTerm γ n (contDiffOn_val u)
  have hH := isSmoothSupportedIn_invLengthScaleSmul_apply hB hK hg
  have e : (fun w => (exhaustionCutoff n w * (slowWeight w * lengthScale w)⁻¹) • (P u).1 w) + cutoffDerivTerm γ n u.1 =
      ((fun w => γ 0 (fderiv ℝ g w (coordDirection 0))) + fun w => γ 1 (fderiv ℝ g w (coordDirection 1))) + fun w => invLengthScaleSmul B w (g w) := by
    funext w
    by_cases hw : w ∈ originComplement
    · have h1 := (lengthScale_pos w).ne'
      have h2 := (slowWeight_pos w).ne'
      simp only [Pi.add_apply, hP u w hw, firstOrderOperator, cutoffDerivTerm, invLengthScaleSmul, hgd, fderiv_cutoff_smul_apply n (contDiffOn_val u) hw, Fin.sum_univ_two, map_add,
        map_smul, smul_apply]
      match_scalars <;> field_simp
    · have hw' : w ∉ tsupport (exhaustionCutoff n) := fun h => hw (hK h)
      simp only [Pi.add_apply, eq_zero_of_isSmoothSupportedIn_of_not_mem hI hw', eq_zero_of_isSmoothSupportedIn_of_not_mem hE hw', eq_zero_of_isSmoothSupportedIn_of_not_mem hH hw', eq_zero_of_isSmoothSupportedIn_of_not_mem (hD _) hw', add_zero]
  have e2 := congrFun (congrArg (mollify ε) e) z
  rw [mollify_add hε hI hE, mollify_add hε (isSmoothSupportedIn_add (hD 0) (hD 1)) hH, mollify_add hε (hD 0) (hD 1)] at e2
  have hdv := (((Fact.out : FlatConvolutionProperties) W ε hε _).1 _ hg).2.1 z
  simp only [Pi.add_apply, mollify_comp_continuousLinearMap hε (isSmoothSupportedIn_fderiv hg _), ← hdv] at e2
  have e3 := eq_sub_of_add_eq e2
  have h1 := (lengthScale_pos z).ne'
  change _ = _ + _ • (_ + _ • (_ - mollify ε (fun w => invLengthScaleSmul B w (g w)) z))
  generalize mollify ε (fun w => invLengthScaleSmul B w (g w)) z = X at e3 ⊢
  rw [Submodule.coe_sub, Pi.sub_apply, hP _ z hz, hJ', hJ]
  unfold weightedMollify
  simp only [e3, firstOrderOperator, cutoffDerivTerm, invLengthScaleSmul, ← hgd, fderiv_cutoff_smul_apply n (isSmoothSupportedIn_cthickening_mollify hε hg).1.contDiffOn hz, Fin.sum_univ_two, map_add,
    map_smul, smul_apply]
  match_scalars <;> field_simp <;> ring

theorem weightedNormSq_commutator_mollifier_le [Fact ScaleFunctionsProperties] [Fact ScaledDerivBoundedCalculus] [Fact ScaledJetCalculus] [Fact WeightClassProperties] [Fact CutoffProperties] [Fact FlatConvolutionProperties] [Fact MollifierWeightedBound]
    {P : rapidEquivariantSubmodule σ →ₗ[ℝ] rapidEquivariantSubmodule σ'} {γ : Fin 2 → W →L[ℝ] W'} {B : ℂ → W →L[ℝ] W'} (hP : RepresentsFirstOrderOperator P γ B) (hB : IsScaledDerivBounded 0 B)
    (p : ℝ) (k : ℕ) : ∃ C, ∀ (n : ℕ) (ε : ℝ), IsAdmissibleRadius n ε → ∀ (J : rapidEquivariantSubmodule σ →ₗ[ℝ] rapidEquivariantSubmodule σ) (J' : rapidEquivariantSubmodule σ' →ₗ[ℝ] rapidEquivariantSubmodule σ'),
    IsWeightedMollifier J (exhaustionCutoff n) (exhaustionCutoff n) ε →
    IsWeightedMollifier J' (fun z => exhaustionCutoff n z * (slowWeight z * lengthScale z)) (fun z => exhaustionCutoff n z * (slowWeight z * lengthScale z)⁻¹) ε →
    (∀ f : ℂ → W, IsSmoothSupportedIn (tsupport (exhaustionCutoff n)) f → weightedNormSq p k (fun z => (slowWeight z * lengthScale z) • (invLengthScaleSmul B z (mollify ε f z) -
      mollify ε (fun w => invLengthScaleSmul B w (f w)) z)) ≤ weightedNormSq p k f) →
    ∀ u, weightedNormSq p k (P (J u) - J' (P u)).1 ≤ C * weightedNormSq p k u.1 := by
  obtain ⟨C1, p1, h1⟩ := weightedNormSq_smul_cutoffDerivTerm_le γ p k
  obtain ⟨C2, p2, h2⟩ := weightedNormSq_smul_mollify_le W (Fact.out : WeightClassProperties).1 p k
  obtain ⟨C3, p3, h3⟩ := weightedNormSq_cutoff_smul_le W p k
  obtain ⟨C4, p4, h4⟩ := weightedNormSq_cutoff_smul_le W' p k
  obtain ⟨C5, p5, h5⟩ := weightedNormSq_smul_mollify_le W' isWeight_slowWeight_mul_lengthScale p k
  refine ⟨2 * (C1 * (C2 * C3)) + 2 * (C4 * (2 * (C5 * C1) + 2 * C3)), fun n ε hε J J' hJ hJ' hc u => ?_⟩
  have hK := tsupport_cutoff_subset_puncturedPlane n
  have hg := isSmoothSupportedIn_smul (isSmoothSupportedIn_tsupport_cutoff n) hK (contDiffOn_val u)
  have hE := isSmoothSupportedIn_cutoffDerivTerm γ n (contDiffOn_val u)
  have hG := isSmoothSupportedIn_cthickening_mollify hε.1 hg
  have hH := isSmoothSupportedIn_cthickening_mollify hε.1 (isSmoothSupportedIn_invLengthScaleSmul_apply hB hK hg)
  have r1 : IsRapidlyDecaying fun z => (slowWeight z * lengthScale z) • cutoffDerivTerm γ n (mollify ε fun w => exhaustionCutoff n w • u.1 w) z :=
    isRapidlyDecaying_of_zeros_subset (isSmoothSupportedIn_cutoffDerivTerm γ n hG.1.contDiffOn) hK (isWeight_slowWeight_mul_lengthScale.contDiffOn.smul (isSmoothSupportedIn_cutoffDerivTerm γ n hG.1.contDiffOn).1.contDiffOn)
      fun z hz => by simp [hz]
  have r2 := isRapidlyDecaying_smul_mollify hε isWeight_slowWeight_mul_lengthScale.contDiffOn hE
  have r3 : IsRapidlyDecaying fun z => (slowWeight z * lengthScale z) •
      (invLengthScaleSmul B z (mollify ε (fun w => exhaustionCutoff n w • u.1 w) z) - mollify ε (fun w => invLengthScaleSmul B w (exhaustionCutoff n w • u.1 w)) z) :=
    isRapidlyDecaying_of_zeros_subset (K := cthickening ε (tsupport (exhaustionCutoff n)))
      (h := fun z => invLengthScaleSmul B z (mollify ε (fun w => exhaustionCutoff n w • u.1 w) z) +
        (-1 : ℝ) • mollify ε (fun w => invLengthScaleSmul B w (exhaustionCutoff n w • u.1 w)) z)
      (isSmoothSupportedIn_add (isSmoothSupportedIn_invLengthScaleSmul_apply hB hε.2.1 hG) (isSmoothSupportedIn_of_zeros_subset hH hε.2.1 le_rfl (hH.1.contDiffOn.const_smul _) fun z hz => by
        simp only [hz, smul_zero])) hε.2.1
      (isWeight_slowWeight_mul_lengthScale.contDiffOn.smul ((isSmoothSupportedIn_invLengthScaleSmul_apply hB hε.2.1 hG).1.contDiffOn.sub hH.1.contDiffOn))
      fun z hz => by rw [neg_one_smul, ← sub_eq_add_neg] at hz; simp only [hz, smul_zero]
  have r4 : IsRapidlyDecaying (_ + _) := fun q => (r2 q).add (r3 q)
  have r5 := isRapidlyDecaying_of_isSmoothSupportedIn (isSmoothSupportedIn_smul (isSmoothSupportedIn_tsupport_cutoff n) hK (r4 0).contDiffOn) hK
  refine (weightedNormSq_congr (fun z hz => commutator_mollifier_apply_eq hP hB hε.1 hJ hJ' u hz) p k).trans_le ((weightedNormSq_add_le r1 r5 p k).trans ?_)
  have a0 := h3 n _ u.2.1
  have a1 := h1 n _ (isRapidlyDecaying_of_isSmoothSupportedIn hG hε.2.1)
  have a2 := h2 n ε hε _ hg
  simp only [one_smul] at a2
  have a3 := h4 n _ r4
  have a4 := weightedNormSq_add_le r2 r3 p k
  have a5 := h5 n ε hε _ hE
  have a6 := h1 n _ u.2.1
  have a7 := hc _ hg
  have b1 := a1.trans (mul_le_mul_of_nonneg_left (a2.trans (mul_le_mul_of_nonneg_left a0 p2)) p1)
  have b2 := a5.trans (mul_le_mul_of_nonneg_left a6 p5)
  have b3 := a3.trans (mul_le_mul_of_nonneg_left (a4.trans (add_le_add
    (mul_le_mul_of_nonneg_left b2 zero_le_two) (mul_le_mul_of_nonneg_left (a7.trans a0) zero_le_two))) p4)
  refine (add_le_add (mul_le_mul_of_nonneg_left b1 zero_le_two)
    (mul_le_mul_of_nonneg_left b3 zero_le_two)).trans (le_of_eq ?_)
  ring

theorem exists_isAdmissibleRadius_commutator_le [Fact ScaleFunctionsProperties] [Fact WeightClassProperties] [Fact CutoffProperties] [Fact ExistsAdmissibleThickening] [Fact MollifierCommutatorSmall] {B : ℂ → W →L[ℝ] W'}
    (hB : IsScaledDerivBounded 0 B) (n : ℕ) : ∃ ε η : ℝ, IsAdmissibleRadius n ε ∧ 0 < η ∧ (∀ z ∈ tsupport (exhaustionCutoff n), η ≤ lengthScale z) ∧
    (ε / η) ^ 2 * weightedNormSq 0 0 (exhaustionCutoff n) ≤ 1 / (n + 1) ∧ ∀ k ≤ n, ∀ f : ℂ → W, IsSmoothSupportedIn (tsupport (exhaustionCutoff n)) f →
      weightedNormSq k k (fun z => (slowWeight z * lengthScale z) • (invLengthScaleSmul B z (mollify ε f z) - mollify ε (fun w => invLengthScaleSmul B w (f w)) z)) ≤ weightedNormSq k k f := by
  have hc := (isSmoothSupportedIn_tsupport_cutoff n).2.1.isCompact
  obtain ⟨η, hη, h1, h2⟩ := (Fact.out : ExistsAdmissibleThickening) _ hc (tsupport_cutoff_subset_puncturedPlane n)
  choose e he hC using fun k : ℕ => (Fact.out : MollifierCommutatorSmall) W W' _ (invLengthScaleSmul B) _ _ k k hc (tsupport_cutoff_subset_puncturedPlane n) (contDiffOn_invLengthScaleSmul hB) isWeight_slowWeight_mul_lengthScale
    (Fact.out : WeightClassProperties).1 1 one_pos
  have hI := weightedNormSq_nonneg 0 0 (exhaustionCutoff n)
  set I := weightedNormSq 0 0 (exhaustionCutoff n)
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε ∧ ε ≤ η ∧ (ε / η) ^ 2 * I < 1 / (n + 1) ∧
      ∀ k ∈ Finset.range (n + 1), ε ≤ e k := by
    refine Eventually.and self_mem_nhdsWithin (Eventually.filter_mono nhdsWithin_le_nhds ?_)
    refine (eventually_le_nhds hη).and (Eventually.and ?_ ?_)
    · have : Continuous fun ε : ℝ => (ε / η) ^ 2 * I := by fun_prop
      exact (this.tendsto' 0 0 (by simp)).eventually (gt_mem_nhds (by positivity))
    · exact (Finset.eventually_all _).2 fun k _ => eventually_le_nhds (he k)
  obtain ⟨ε, e0, e1, e2, e3⟩ := hev.exists
  have hs := cthickening_mono e1 (tsupport (exhaustionCutoff n))
  refine ⟨ε, η, ⟨e0, hs.trans h1, fun z hz => e1.trans (h2 z (hs hz))⟩, hη, fun z hz => ?_, e2.le,
    fun k hk f hf => ?_⟩
  · have := h2 z (self_subset_cthickening _ hz)
    have := lengthScale_pos z
    linarith
  · simpa using hC k ε e0 (e3 k (Finset.mem_range.2 (by omega))) f hf
end WeightedMollification
end MonopoleEquations
