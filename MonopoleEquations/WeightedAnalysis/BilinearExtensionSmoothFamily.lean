import MonopoleEquations.WeightedAnalysis.BilinearOperatorLevelNormBound
open scoped Topology RealInnerProductSpace ContDiff
open Filter Set MeasureTheory
noncomputable section
namespace MonopoleEquations
namespace SmoothFamilyBilinearOperator
open WeightedPuncturedPlane

section
variable {S S' S'' : Type} [AddCommGroup S] [Module ℝ S] [AddCommGroup S'] [Module ℝ S']
  [AddCommGroup S''] [Module ℝ S'']

theorem norm_toCompletedLevel (hE : ContinuousExtensionProperties) (σ : InnerProductScale S) (k : ℕ) (u : S) : ‖σ.toCompletedLevel k u‖ = σ.levelNorm k u :=
  (hE S σ S σ k k).1 u

theorem denseRange_toCompletedLevel (hE : ContinuousExtensionProperties) (σ : InnerProductScale S) (k : ℕ) : DenseRange (σ.toCompletedLevel k) :=
  (hE S σ S σ k k).2.2.1

theorem bilinearExtension_toCompletedLevel (hE : ContinuousExtensionProperties) (σ : InnerProductScale S) (σ' : InnerProductScale S') (σ'' : InnerProductScale S'') (i j k : ℕ)
    (Q : S →ₗ[ℝ] S' →ₗ[ℝ] S'') (hQ : σ.IsBoundedBilinear σ' σ'' i j k Q) (u : S) (v : S') :
    σ.bilinearExtension σ' σ'' i j k Q (σ.toCompletedLevel i u) (σ'.toCompletedLevel j v) = σ''.toCompletedLevel k (Q u v) :=
  ((hE S σ S' σ' i j).2.2.2.2.2.2.2.2.2.2.2 S'' σ'' k).2.1 Q hQ u v

theorem norm_bilinearExtension_le (hE : ContinuousExtensionProperties) (σ : InnerProductScale S) (σ' : InnerProductScale S') (σ'' : InnerProductScale S'') (i j k : ℕ)
    (Q : S →ₗ[ℝ] S' →ₗ[ℝ] S'') (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ u v, σ''.levelNorm k (Q u v) ≤ C * σ.levelNorm i u * σ'.levelNorm j v) : ‖σ.bilinearExtension σ' σ'' i j k Q‖ ≤ C :=
  ((hE S σ S' σ' i j).2.2.2.2.2.2.2.2.2.2.2 S'' σ'' k).2.2 Q C hC h

theorem continuousBilinear_ext_of_toCompletedLevel (hE : ContinuousExtensionProperties) {σ : InnerProductScale S} {σ' : InnerProductScale S'} {σ'' : InnerProductScale S''} {i j k : ℕ}
    (T1 T2 : σ.CompletedLevel i →L[ℝ] σ'.CompletedLevel j →L[ℝ] σ''.CompletedLevel k)
    (h : ∀ u v, T1 (σ.toCompletedLevel i u) (σ'.toCompletedLevel j v) = T2 (σ.toCompletedLevel i u) (σ'.toCompletedLevel j v)) : T1 = T2 := by
  have h1 : ∀ u, T1 (σ.toCompletedLevel i u) = T2 (σ.toCompletedLevel i u) := fun u => by
    have := (denseRange_toCompletedLevel hE σ' j).equalizer (T1 (σ.toCompletedLevel i u)).continuous (T2 (σ.toCompletedLevel i u)).continuous
      (funext fun v => h u v)
    exact DFunLike.coe_injective this
  have := (denseRange_toCompletedLevel hE σ i).equalizer T1.continuous T2.continuous (funext fun u => h1 u)
  exact DFunLike.coe_injective this

theorem bilinearExtension_sub_sub_smul (hE : ContinuousExtensionProperties) (σ : InnerProductScale S) (σ' : InnerProductScale S') (σ'' : InnerProductScale S'') (i j k : ℕ)
    (Q1 Q2 Q3 : S →ₗ[ℝ] S' →ₗ[ℝ] S'') (c : ℝ) (h1 : σ.IsBoundedBilinear σ' σ'' i j k Q1)
    (h2 : σ.IsBoundedBilinear σ' σ'' i j k Q2) (h3 : σ.IsBoundedBilinear σ' σ'' i j k Q3)
    (h4 : σ.IsBoundedBilinear σ' σ'' i j k (Q1 - Q2 - c • Q3)) :
    σ.bilinearExtension σ' σ'' i j k Q1 - σ.bilinearExtension σ' σ'' i j k Q2 - c • σ.bilinearExtension σ' σ'' i j k Q3 =
      σ.bilinearExtension σ' σ'' i j k (Q1 - Q2 - c • Q3) := by
  refine continuousBilinear_ext_of_toCompletedLevel hE _ _ fun u v => ?_
  rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.sub_apply, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
    bilinearExtension_toCompletedLevel hE σ σ' σ'' i j k _ h1 u v, bilinearExtension_toCompletedLevel hE σ σ' σ'' i j k _ h2 u v,
    bilinearExtension_toCompletedLevel hE σ σ' σ'' i j k _ h3 u v, bilinearExtension_toCompletedLevel hE σ σ' σ'' i j k _ h4 u v]
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, map_sub, map_smul]
end

section
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {σ : W →L[ℝ] W}

theorem mem_puncturedPlane_of_ne_zero {z : ℂ} (hz : z ≠ 0) : z ∈ originComplement := Set.mem_compl_singleton_iff.mpr hz

def IsEquivariantTameFamily (σ : W →L[ℝ] W) (β : ℝ → ℂ → W) : Prop :=
  (∀ p, IsScaledDerivBoundedFamily p β) ∧ (∀ t, β t 0 = 0) ∧ ∀ t z, β t z = σ (β t (-z))

theorem isEquivariantTameFamily_paramDeriv {β : ℝ → ℂ → W} (h : IsEquivariantTameFamily σ β) : IsEquivariantTameFamily σ (paramDeriv β) := by
  have hJ : IsJointlySmooth β := (h.1 0).contDiffOn
  refine ⟨fun p => isScaledDerivBoundedFamily_paramDeriv (h.1 p), fun t => ?_, fun t z => ?_⟩
  · show deriv (fun s => β s 0) t = 0
    rw [show (fun s => β s 0) = fun _ => (0 : W) from funext fun s => h.2.1 s]
    simp
  · by_cases hz : z = 0
    · subst hz
      show deriv (fun s => β s 0) t = σ (deriv (fun s => β s (-0)) t)
      rw [neg_zero, show (fun s => β s 0) = fun _ => (0 : W) from funext fun s => h.2.1 s]
      simp
    · have d1 := hJ.hasDerivAt (mem_puncturedPlane_of_ne_zero hz) t
      have d2 := σ.hasFDerivAt.comp_hasDerivAt t (hJ.hasDerivAt (mem_puncturedPlane_of_ne_zero (neg_ne_zero.mpr hz)) t)
      rw [show (fun s => β s z) = fun s => σ (β s (-z)) from funext fun s => h.2.2 s z] at d1
      exact d1.unique d2

theorem isEquivariantTameFamily_iteratedParamDeriv {β : ℝ → ℂ → W} (h : IsEquivariantTameFamily σ β) (n : ℕ) : IsEquivariantTameFamily σ (iteratedParamDeriv β n) := by
  induction n with
  | zero => exact h
  | succ n ih => exact isEquivariantTameFamily_paramDeriv ih

theorem apply_mem_rapidEquivariantSubmodule (hT : ScaledDerivBoundedCalculus) {β : ℝ → ℂ → W} (h : IsEquivariantTameFamily σ β) (t : ℝ) : β t ∈ rapidEquivariantSubmodule σ :=
  ⟨fun p => ((hT W W W).2.2.2.2.2.2.2.2.2.2.2.1 p β (h.1 p)).1 t, h.2.1 t, h.2.2 t⟩

def familySection (hT : ScaledDerivBoundedCalculus) {β : ℝ → ℂ → W} (h : IsEquivariantTameFamily σ β) (t : ℝ) : rapidEquivariantSubmodule σ := ⟨β t, apply_mem_rapidEquivariantSubmodule hT h t⟩

theorem levelNorm_familySection_linearizationError_le (hW : ScaleFunctionsProperties) (hT : ScaledDerivBoundedCalculus) {s : InnerProductScale (rapidEquivariantSubmodule σ)} (hs : IsStandardScale s)
    {β : ℝ → ℂ → W} (h : IsEquivariantTameFamily σ β) (k : ℕ) (t : ℝ) :
    ∃ C, ∀ h' : ℝ, |h'| ≤ 1 →
      s.levelNorm k (familySection hT h (t + h') - familySection hT h t - h' • familySection hT (isEquivariantTameFamily_paramDeriv h) t) ≤ C * h' ^ 2 := by
  have hJ : IsJointlySmooth β := (h.1 0).contDiffOn
  obtain ⟨C1, hC1⟩ := exists_scaledJetNormSq_paramDeriv_paramDeriv_le (h.1 (-(k : ℝ) - 2)) k (|t| + 1)
  obtain ⟨Ck, hCk0, hCk⟩ := hs.exists_inner_self_comparable_weightedNormSq k
  have hI := hW.2.2.2.2.2.2.2.2.2.2.1
  set I := ∫ z, slowWeight z ^ (-4 : ℝ) / lengthScale z ^ 2 with hIdef
  have hI0 : 0 ≤ I := integral_nonneg fun z => div_nonneg (slowWeight_rpow_nonneg hW z _) (sq_nonneg _)
  set X := Ck * (((k : ℝ) + 1) * |C1| * I) with hX
  have hX0 : 0 ≤ X := by positivity
  refine ⟨√X, fun h' hh => ?_⟩
  set w := familySection hT h (t + h') - familySection hT h t - h' • familySection hT (isEquivariantTameFamily_paramDeriv h) t with hw
  have hw1 : w.1 = familyLinearizationError β t h' := rfl
  have hpt : ∀ z ∈ originComplement, weightedNormIntegrand k k w.1 z ≤ ((k : ℝ) + 1) * |C1| * h' ^ 4 * (slowWeight z ^ (-4 : ℝ) / lengthScale z ^ 2) := by
    intro z hz
    have hB : ∀ s ∈ Icc (t - 1) (t + 1), scaledJetNormSq k (paramDeriv (paramDeriv β) s) z ≤ |C1| * slowWeight z ^ (2 * (-(k : ℝ) - 2)) := by
      intro s hs
      have hs' : |s| ≤ |t| + 1 := by
        rw [abs_le]; constructor <;> cases abs_le.mp (le_refl |t|) <;> linarith [hs.1, hs.2]
      exact (hC1 s hs' z hz).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (slowWeight_rpow_nonneg hW z _))
    have h1 := scaledJetNormSq_familyLinearizationError_le hJ hz hB h' hh
    rw [hw1]
    have hr : 0 < slowWeight z := by linarith [one_le_slowWeight hW z]
    have e : slowWeight z ^ (2 * (k : ℝ)) * slowWeight z ^ (2 * (-(k : ℝ) - 2)) = slowWeight z ^ (-4 : ℝ) := by
      rw [← Real.rpow_add hr]; congr 1; ring
    unfold weightedNormIntegrand
    calc slowWeight z ^ (2 * (k : ℝ)) * scaledJetNormSq k (familyLinearizationError β t h') z / lengthScale z ^ 2
        ≤ slowWeight z ^ (2 * (k : ℝ)) * ((k + 1) * (|C1| * slowWeight z ^ (2 * (-(k : ℝ) - 2))) * h' ^ 4) / lengthScale z ^ 2 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (slowWeight_rpow_nonneg hW z _)) (sq_nonneg _)
      _ = ((k : ℝ) + 1) * |C1| * h' ^ 4 * ((slowWeight z ^ (2 * (k : ℝ)) * slowWeight z ^ (2 * (-(k : ℝ) - 2))) / lengthScale z ^ 2) := by
          ring
      _ = _ := by rw [e]
  have hwn : weightedNormSq k k w.1 ≤ ((k : ℝ) + 1) * |C1| * h' ^ 4 * I := by
    calc weightedNormSq k k w.1 ≤ ∫ z, ((k : ℝ) + 1) * |C1| * h' ^ 4 * (slowWeight z ^ (-4 : ℝ) / lengthScale z ^ 2) :=
          integral_mono_of_nonneg (Eventually.of_forall fun z => weightedNormIntegrand_nonneg hW _ _ _ z)
            (hI.const_mul _) (ae_mem_puncturedPlane.mono fun z hz => hpt z hz)
      _ = _ := by rw [integral_const_mul]
  have hip : s.innerForm k w w ≤ X * (h' ^ 2) ^ 2 := by
    calc s.innerForm k w w ≤ Ck * weightedNormSq k k w.1 := (hCk w).1
      _ ≤ Ck * (((k : ℝ) + 1) * |C1| * h' ^ 4 * I) := mul_le_mul_of_nonneg_left hwn hCk0.le
      _ = _ := by rw [hX]; ring
  unfold InnerProductScale.levelNorm
  calc √(s.innerForm k w w) ≤ √(X * (h' ^ 2) ^ 2) := Real.sqrt_le_sqrt hip
    _ = √X * h' ^ 2 := by rw [Real.sqrt_mul hX0, Real.sqrt_sq (sq_nonneg h')]

theorem hasDerivAt_toCompletedLevel_familySection (hW : ScaleFunctionsProperties) (hT : ScaledDerivBoundedCalculus) (hE : ContinuousExtensionProperties) {s : InnerProductScale (rapidEquivariantSubmodule σ)} (hs : IsStandardScale s)
    {β : ℝ → ℂ → W} (h : IsEquivariantTameFamily σ β) (k : ℕ) (t : ℝ) :
    HasDerivAt (fun t => s.toCompletedLevel k (familySection hT h t)) (s.toCompletedLevel k (familySection hT (isEquivariantTameFamily_paramDeriv h) t)) t := by
  obtain ⟨C, hC⟩ := levelNorm_familySection_linearizationError_le hW hT hs h k t
  refine hasDerivAt_of_norm_sub_sub_smul_le_mul_sq _ _ t C fun h' hh => ?_
  rw [← map_smul, ← map_sub, ← map_sub, norm_toCompletedLevel hE]
  exact hC h' hh

theorem contDiff_toCompletedLevel_of_scaledDerivBounded (hW : ScaleFunctionsProperties) (hT : ScaledDerivBoundedCalculus) (hE : ContinuousExtensionProperties) {s : InnerProductScale (rapidEquivariantSubmodule σ)} (hs : IsStandardScale s)
    (f : ℝ → rapidEquivariantSubmodule σ) (hf : ∀ p, IsScaledDerivBoundedFamily p fun t => (f t).1) (k : ℕ) :
    ContDiff ℝ ∞ fun t => s.toCompletedLevel k (f t) := by
  have h0 : IsEquivariantTameFamily σ (fun t z => (f t).1 z) := ⟨hf, fun t => (show IsRapidlyDecaying (f t).1 ∧ (f t).1 0 = 0 ∧
      ∀ z, (f t).1 z = σ ((f t).1 (-z)) from (f t).2).2.1,
    fun t => (show IsRapidlyDecaying (f t).1 ∧ (f t).1 0 = 0 ∧ ∀ z, (f t).1 z = σ ((f t).1 (-z)) from (f t).2).2.2⟩
  have hc := contDiff_of_hasDerivAt_succ (fun n t => s.toCompletedLevel k (familySection hT (isEquivariantTameFamily_iteratedParamDeriv h0 n) t))
    fun n t => hasDerivAt_toCompletedLevel_familySection hW hT hE hs (isEquivariantTameFamily_iteratedParamDeriv h0 n) k t
  exact hc
end

end SmoothFamilyBilinearOperator
end MonopoleEquations
