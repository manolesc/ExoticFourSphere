import MonopoleEquations.WeightedAnalysis.MollificationCutoffEstimates
open scoped Topology RealInnerProductSpace ContDiff
open Filter MeasureTheory Metric
noncomputable section
namespace MonopoleEquations
open WeightedPuncturedPlane
namespace WeightedMollification

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] {σ : W →L[ℝ] W}

def weightedMollify (h h' : ℂ → ℝ) (ε : ℝ) (f : ℂ → W) (z : ℂ) : W := h z • mollify ε (fun w => h' w • f w) z
def IsWeightedMollifier (J : rapidEquivariantSubmodule σ →ₗ[ℝ] rapidEquivariantSubmodule σ) (h h' : ℂ → ℝ) (ε : ℝ) : Prop := ∀ u, (J u).1 = weightedMollify h h' ε u.1
theorem contDiffOn_val (u : rapidEquivariantSubmodule σ) : ContDiffOn ℝ ∞ u.1 originComplement := (u.2.1 0).contDiffOn
theorem isSmoothSupportedIn_cthickening_mollify [Fact FlatConvolutionProperties] {ε : ℝ} (hε : 0 < ε) {K : Set ℂ} {f : ℂ → W} (hf : IsSmoothSupportedIn K f) :
    IsSmoothSupportedIn (cthickening ε K) (mollify ε f) := (((Fact.out : FlatConvolutionProperties) W ε hε K).1 f hf).1
theorem mollify_add [Fact FlatConvolutionProperties] {ε : ℝ} (hε : 0 < ε) {K : Set ℂ} {f g : ℂ → W} (hf : IsSmoothSupportedIn K f) (hg : IsSmoothSupportedIn K g) :
    mollify ε (f + g) = mollify ε f + mollify ε g := ((((Fact.out : FlatConvolutionProperties) W ε hε K).1 f hf).2.2.2.2.2.2.1 g hg).1
theorem mollify_comp_continuousLinearMap [Fact FlatConvolutionProperties] {W' : Type} [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [FiniteDimensional ℝ W']
    {ε : ℝ} (hε : 0 < ε) {K : Set ℂ} {f : ℂ → W} (hf : IsSmoothSupportedIn K f) (L : W →L[ℝ] W') (z : ℂ) :
    mollify ε (fun w => L (f w)) z = L (mollify ε f z) :=
  (((Fact.out : FlatConvolutionProperties) W ε hε K).1 f hf).2.2.2.2.2.2.2 W' L z
theorem isSmoothSupportedIn_weightedMollify [Fact FlatConvolutionProperties] {ε : ℝ} (hε : 0 < ε) {K : Set ℂ} (hK : K ⊆ originComplement) {h h' : ℂ → ℝ} (hh : IsSmoothSupportedIn K h)
    (hh' : IsSmoothSupportedIn K h') {f : ℂ → W} (hf : ContDiffOn ℝ ∞ f originComplement) : IsSmoothSupportedIn K (weightedMollify h h' ε f) :=
  isSmoothSupportedIn_smul hh hK (isSmoothSupportedIn_cthickening_mollify hε (isSmoothSupportedIn_smul hh' hK hf)).1.contDiffOn

theorem exists_isWeightedMollifier [Fact ScaleFunctionsProperties] [Fact ScaledDerivBoundedCalculus] [Fact FlatConvolutionProperties] (σ : W →L[ℝ] W) {ε : ℝ} (hε : 0 < ε) {K : Set ℂ}
    (hK : K ⊆ originComplement) {h h' : ℂ → ℝ} (hh : IsSmoothSupportedIn K h) (hh' : IsSmoothSupportedIn K h') (e : ∀ z, h (-z) = h z)
    (e' : ∀ z, h' (-z) = h' z) : ∃ J : rapidEquivariantSubmodule σ →ₗ[ℝ] rapidEquivariantSubmodule σ, IsWeightedMollifier J h h' ε := by
  have hm : ∀ u : rapidEquivariantSubmodule σ, weightedMollify h h' ε u.1 ∈ rapidEquivariantSubmodule σ := fun u => by
    have hc := isSmoothSupportedIn_weightedMollify hε hK hh hh' (contDiffOn_val u)
    refine ⟨isRapidlyDecaying_of_isSmoothSupportedIn hc hK, eq_zero_of_isSmoothSupportedIn_of_not_mem hc fun h0 => hK h0 rfl, fun z => ?_⟩
    have hg := isSmoothSupportedIn_smul hh' hK (contDiffOn_val u)
    have h2 : (fun w => h' w • u.1 w) = fun w => σ ((fun w => h' w • u.1 w) (-w)) := by
      funext w; simp only [map_smul, e', ← u.2.2.2 w]
    have h3 : mollify ε (fun w => σ (h' w • u.1 w)) (-z) = mollify ε (fun w => h' w • u.1 w) z := by
      unfold mollify
      rw [← integral_neg_eq_self]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      have := congrFun h2 (z - y)
      simp only [] at this ⊢
      rw [(((Fact.out : FlatConvolutionProperties) W ε hε K).2.2.1 y).2.1, this]
      congr 3 <;> ring_nf
    simp only [weightedMollify, map_smul, e, ← mollify_comp_continuousLinearMap hε hg σ, ← h3]
  refine ⟨⟨⟨fun u => ⟨_, hm u⟩, fun u v => Subtype.ext ?_⟩, fun c u => Subtype.ext ?_⟩, fun u => rfl⟩
  · funext z
    have := mollify_add hε (isSmoothSupportedIn_smul hh' hK (contDiffOn_val u)) (isSmoothSupportedIn_smul hh' hK (contDiffOn_val v))
    simp only [weightedMollify, Submodule.coe_add, Pi.add_apply, ← smul_add]
    rw [← Pi.add_apply (mollify ε _), ← this]
    congr 2; funext w; simp
  · funext z
    have := (((Fact.out : FlatConvolutionProperties) W ε hε K).1 _ (isSmoothSupportedIn_smul hh' hK (contDiffOn_val u))).2.2.2.2.2.1 c
    simp only [weightedMollify, Submodule.coe_smul, Pi.smul_apply, RingHom.id_apply]
    rw [smul_comm c, ← Pi.smul_apply c (mollify ε _), ← this]
    congr 2; funext w; simp [smul_comm c]

theorem contDiffOn_lengthScale_sq [Fact ScaleFunctionsProperties] : ContDiffOn ℝ ∞ (fun z => lengthScale z ^ 2) originComplement :=
  (Fact.out : ScaleFunctionsProperties).2.2.2.2.2.1.contDiffOn.pow 2
theorem contDiffOn_inv_lengthScale_sq [Fact ScaleFunctionsProperties] : ContDiffOn ℝ ∞ (fun z => (lengthScale z ^ 2)⁻¹) originComplement :=
  contDiffOn_lengthScale_sq.inv fun z _ => (pow_pos (lengthScale_pos z) 2).ne'

theorem inner_zero_apply_eq_of_isWeightedMollifier_adjoint [Fact ScaleFunctionsProperties] [Fact FlatConvolutionProperties] {s : InnerProductScale (rapidEquivariantSubmodule σ)} (hs : IsStandardScale s) {ε : ℝ} (hε : 0 < ε) {K : Set ℂ}
    (hK : K ⊆ originComplement) {h h' : ℂ → ℝ} (hh : IsSmoothSupportedIn K h) (hh' : IsSmoothSupportedIn K h') {J Js : rapidEquivariantSubmodule σ →ₗ[ℝ] rapidEquivariantSubmodule σ} (hJ : IsWeightedMollifier J h h' ε)
    (hJs : IsWeightedMollifier Js (fun z => h' z * lengthScale z ^ 2) (fun z => h z * (lengthScale z ^ 2)⁻¹) ε) (u v : rapidEquivariantSubmodule σ) :
    s.innerForm 0 (J u) v = s.innerForm 0 u (Js v) := by
  rw [hs.inner_zero_eq_integral, hs.inner_zero_eq_integral, hJ, hJs]
  have := ((((Fact.out : FlatConvolutionProperties) W ε hε K).1 _ (isSmoothSupportedIn_smul hh' hK (contDiffOn_val u))).2.2.2.2.2.2.1 _
    (isSmoothSupportedIn_smul (isSmoothSupportedIn_mul hh hK contDiffOn_inv_lengthScale_sq) hK (contDiffOn_val v))).2
  convert this using 3 with z z
  · simp only [weightedMollify, real_inner_smul_left, real_inner_smul_right]; ring
  · have := (lengthScale_pos z).ne'
    simp only [weightedMollify, real_inner_smul_left, real_inner_smul_right]; field_simp

theorem weightedNormIntegrand_zero_zero {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] (f : ℂ → A) (z : ℂ) :
    weightedNormIntegrand 0 0 f z = ‖f z‖ ^ 2 / lengthScale z ^ 2 := by simp [weightedNormIntegrand, scaledJetNormSq_zero]

theorem isBoundedLinear_zero_of_isWeightedMollifier [Fact ScaleFunctionsProperties] [Fact ScaledDerivBoundedCalculus] [Fact ScaledJetCalculus] [Fact FlatConvolutionProperties] {s : InnerProductScale (rapidEquivariantSubmodule σ)} (hs : IsStandardScale s) {ε : ℝ}
    (hε : 0 < ε) {K : Set ℂ} (hK : K ⊆ originComplement) {h h' : ℂ → ℝ} (hh : IsSmoothSupportedIn K h) (hh' : IsSmoothSupportedIn K h')
    {J : rapidEquivariantSubmodule σ →ₗ[ℝ] rapidEquivariantSubmodule σ} (hJ : IsWeightedMollifier J h h' ε) (k : ℕ) : s.IsBoundedLinear s 0 k J := by
  obtain ⟨C, h0, hC⟩ := exists_scaledJetNormSq_smul_le W k
  choose D hD using ((Fact.out : FlatConvolutionProperties) W ε hε K).2.1
  obtain ⟨M, hM⟩ := hh'.1.continuous.bounded_above_of_compact_support hh'.2.1
  set E := ∑ j ∈ Finset.range (k + 1), |D j|
  have hE : 0 ≤ E := Finset.sum_nonneg fun _ _ => abs_nonneg _
  obtain ⟨F, hF⟩ := levelNorm_le_of_weightedNormSq_le hs hs 0 k (C * E * M ^ 2 * weightedNormSq k k h)
  refine ⟨F, fun u => hF u _ ?_⟩
  have hg := isSmoothSupportedIn_smul hh' hK (contDiffOn_val u)
  have h1 : ∫ w, ‖h' w • u.1 w‖ ^ 2 ≤ M ^ 2 * weightedNormSq 0 0 u.1 := by
    unfold weightedNormSq
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
      ((integrable_weightedNormIntegrand u.2.1 0 0).const_mul _) (Eventually.of_forall fun z => ?_)
    simp only [weightedNormIntegrand_zero_zero, norm_smul, mul_pow]
    have hl : lengthScale z ^ 2 ≤ 1 := pow_le_one₀ (lengthScale_pos z).le ((Fact.out : ScaleFunctionsProperties).2.2.1 z).2.1
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hM z) 2)
      (le_div_self (sq_nonneg _) (pow_pos (lengthScale_pos z) 2) hl) (sq_nonneg _) (sq_nonneg _)
  have h2 : ∀ z, scaledJetNormSq k (mollify ε fun w => h' w • u.1 w) z ≤ E * (M ^ 2 * weightedNormSq 0 0 u.1) := fun z => by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => ?_
    have hl : (lengthScale z ^ j) ^ 2 ≤ 1 := pow_le_one₀ (pow_pos (lengthScale_pos z) j).le
      (pow_le_one₀ (lengthScale_pos z).le ((Fact.out : ScaleFunctionsProperties).2.2.1 z).2.1)
    rw [mul_pow]
    refine (mul_le_of_le_one_left (sq_nonneg _) hl).trans ((hD j _ hg z).trans ?_)
    exact (mul_le_mul_of_nonneg_right (le_abs_self _) (integral_nonneg fun _ => sq_nonneg _)).trans
      (mul_le_mul_of_nonneg_left h1 (abs_nonneg _))
  have h3 := weightedNormSq_le_of_scaledJetNormSq_le (f := weightedMollify h h' ε u.1) (isRapidlyDecaying_of_isSmoothSupportedIn hh hK) k (k := k) (C := C * (E * (M ^ 2 * weightedNormSq 0 0 u.1)))
    fun z hz => (hC h _ hh.1.contDiffOn (isSmoothSupportedIn_cthickening_mollify hε hg).1.contDiffOn z hz).trans (by
      have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h2 z) (scaledJetNormSq_nonneg k h z)) h0
      linarith)
  rw [hJ, Nat.cast_zero]
  linarith

def IsAdmissibleRadius (n : ℕ) (ε : ℝ) : Prop := 0 < ε ∧ cthickening ε (tsupport (exhaustionCutoff n)) ⊆ originComplement ∧
  ∀ z ∈ cthickening ε (tsupport (exhaustionCutoff n)), ε ≤ lengthScale z / 8

theorem weightedNormSq_smul_mollify_le [Fact ScaleFunctionsProperties] [Fact MollifierWeightedBound] [Fact CutoffProperties] (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] {m : ℂ → ℝ} (hm : IsWeight m) (p : ℝ) (k : ℕ) : ∃ C, 0 ≤ C ∧ ∀ n ε, IsAdmissibleRadius n ε →
    ∀ f : ℂ → W, IsSmoothSupportedIn (tsupport (exhaustionCutoff n)) f →
    weightedNormSq p k (fun z => m z • mollify ε f z) ≤ C * weightedNormSq p k fun z => m z • f z := by
  obtain ⟨C, hC⟩ := (Fact.out : MollifierWeightedBound) W m p k hm
  exact ⟨|C|, abs_nonneg C, fun n ε h f hf => (hC _ ε h.1 (isSmoothSupportedIn_tsupport_cutoff n).2.1.isCompact h.2.1 h.2.2 f hf).trans
    (mul_le_mul_of_nonneg_right (le_abs_self C) (weightedNormSq_nonneg _ _ _))⟩
theorem isRapidlyDecaying_smul_mollify [Fact ScaleFunctionsProperties] [Fact ScaledDerivBoundedCalculus] [Fact FlatConvolutionProperties] {n : ℕ} {ε : ℝ} (h : IsAdmissibleRadius n ε) {m : ℂ → ℝ}
    (hm : ContDiffOn ℝ ∞ m originComplement) {f : ℂ → W} (hf : IsSmoothSupportedIn (tsupport (exhaustionCutoff n)) f) : IsRapidlyDecaying fun z => m z • mollify ε f z :=
  isRapidlyDecaying_of_zeros_subset (isSmoothSupportedIn_cthickening_mollify h.1 hf) h.2.1 (hm.smul (isSmoothSupportedIn_cthickening_mollify h.1 hf).1.contDiffOn) fun z hz => by simp [hz]

theorem exists_uniform_levelNorm_le_of_isWeightedMollifier [Fact ScaleFunctionsProperties] [Fact ScaledDerivBoundedCalculus] [Fact ScaledJetCalculus] [Fact CutoffProperties] [Fact FlatConvolutionProperties] [Fact MollifierWeightedBound]
    {s : InnerProductScale (rapidEquivariantSubmodule σ)} (hs : IsStandardScale s) {ε : ℕ → ℝ} (hε : ∀ n, IsAdmissibleRadius n (ε n)) {m : ℂ → ℝ} (hm : IsWeight m)
    {J : ℕ → rapidEquivariantSubmodule σ →ₗ[ℝ] rapidEquivariantSubmodule σ}
    (hJ : ∀ n, IsWeightedMollifier (J n) (fun z => exhaustionCutoff n z * m z) (fun z => exhaustionCutoff n z * (m z)⁻¹) (ε n)) (k : ℕ) :
    ∃ C, ∀ n u, s.levelNorm k (J n u) ≤ C * s.levelNorm k u := by
  obtain ⟨C, h0, hC⟩ := weightedNormSq_cutoff_smul_le W k k
  obtain ⟨D, h1, hD⟩ := weightedNormSq_smul_mollify_le W hm k k
  obtain ⟨F, hF⟩ := levelNorm_le_of_weightedNormSq_le hs hs k k (C * D * C)
  refine ⟨F, fun n u => hF u _ ?_⟩
  have hg : IsSmoothSupportedIn _ fun z => (exhaustionCutoff n z * (m z)⁻¹) • u.1 z :=
    isSmoothSupportedIn_smul (isSmoothSupportedIn_mul (isSmoothSupportedIn_tsupport_cutoff n) (tsupport_cutoff_subset_puncturedPlane n) (hm.contDiffOn.inv fun z hz => (hm.pos z hz).ne')) (tsupport_cutoff_subset_puncturedPlane n) (contDiffOn_val u)
  have h2 := hC n _ (isRapidlyDecaying_smul_mollify (hε n) hm.contDiffOn hg)
  have h3 := hD n _ (hε n) _ hg
  have h4 := hC n _ u.2.1
  rw [weightedNormSq_congr (f := fun z => m z • (exhaustionCutoff n z * (m z)⁻¹) • u.1 z) (g := fun w => exhaustionCutoff n w • u.1 w) (fun z hz => by
    have := (hm.pos z hz).ne'
    simp only [smul_smul]; congr 1; field_simp)] at h3
  have h5 : (J n u).1 = fun w => exhaustionCutoff n w • m w • mollify (ε n) (fun z => (exhaustionCutoff n z * (m z)⁻¹) • u.1 z) w := by
    rw [hJ]; funext w; simp only [weightedMollify, smul_smul]
  rw [h5]
  calc _ ≤ _ := h2
    _ ≤ C * _ := mul_le_mul_of_nonneg_left h3 h0
    _ ≤ C * (D * _) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h4 h1) h0
    _ = _ := by ring
end WeightedMollification
end MonopoleEquations
