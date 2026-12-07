import MonopoleEquations.WeightedAnalysis.BilinearExtensionSmoothFamily
open scoped Topology RealInnerProductSpace ContDiff
open Filter Set MeasureTheory
noncomputable section
namespace MonopoleEquations
namespace SmoothFamilyBilinearOperator
open WeightedPuncturedPlane

section
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {W' : Type} [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [FiniteDimensional ℝ W']
  {W'' : Type} [NormedAddCommGroup W''] [InnerProductSpace ℝ W''] [FiniteDimensional ℝ W'']
  {σ : W →L[ℝ] W} {σ' : W' →L[ℝ] W'} {σ'' : W'' →L[ℝ] W''}

theorem coe_apply_zero {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
    {τ : X →L[ℝ] X} (u : rapidEquivariantSubmodule τ) : u.1 0 = 0 :=
  (show IsRapidlyDecaying u.1 ∧ u.1 0 = 0 ∧ ∀ z, u.1 z = τ (u.1 (-z)) from u.2).2.1
theorem coe_apply_eq_map_neg {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
    {τ : X →L[ℝ] X} (u : rapidEquivariantSubmodule τ) (z : ℂ) : u.1 z = τ (u.1 (-z)) :=
  (show IsRapidlyDecaying u.1 ∧ u.1 0 = 0 ∧ ∀ z, u.1 z = τ (u.1 (-z)) from u.2).2.2 z

def BilinearMapsSections (σ : W →L[ℝ] W) (σ' : W' →L[ℝ] W') (σ'' : W'' →L[ℝ] W'')
    (β : ℝ → ℂ → W →L[ℝ] W' →L[ℝ] W'') : Prop :=
  ∀ t (u : rapidEquivariantSubmodule σ) (v : rapidEquivariantSubmodule σ'), (fun z => β t z (u.1 z) (v.1 z)) ∈ rapidEquivariantSubmodule σ''

end

section
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {W' : Type} [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [FiniteDimensional ℝ W']
  {W'' : Type} [NormedAddCommGroup W''] [InnerProductSpace ℝ W''] [FiniteDimensional ℝ W'']
  {σ : W →L[ℝ] W} {σ' : W' →L[ℝ] W'} {σ'' : W'' →L[ℝ] W''}
  {β : ℝ → ℂ → W →L[ℝ] W' →L[ℝ] W''}

def bilinearSectionMap (hg : BilinearMapsSections σ σ' σ'' β) (t : ℝ) : rapidEquivariantSubmodule σ →ₗ[ℝ] rapidEquivariantSubmodule σ' →ₗ[ℝ] rapidEquivariantSubmodule σ'' :=
  LinearMap.mk₂ ℝ (fun u v => ⟨fun z => β t z (u.1 z) (v.1 z), hg t u v⟩)
    (fun u u' v => Subtype.ext <| funext fun z => by simp)
    (fun c u v => Subtype.ext <| funext fun z => by simp)
    (fun u v v' => Subtype.ext <| funext fun z => by simp)
    (fun c u v => Subtype.ext <| funext fun z => by simp)

theorem bilinearSectionMap_represents (hg : BilinearMapsSections σ σ' σ'' β) (t : ℝ) : RepresentsBilinearMultiplication (bilinearSectionMap hg t) (β t) := fun _ _ _ _ => rfl

theorem bilinear_pointwise_eq_of_represents (Q : ℝ → rapidEquivariantSubmodule σ →ₗ[ℝ] rapidEquivariantSubmodule σ' →ₗ[ℝ] rapidEquivariantSubmodule σ'') (hQ : ∀ t, RepresentsBilinearMultiplication (Q t) (β t)) (t : ℝ)
    (u : rapidEquivariantSubmodule σ) (v : rapidEquivariantSubmodule σ') : (fun z => β t z (u.1 z) (v.1 z)) = (Q t u v).1 := funext fun z => by
  by_cases hz : z = 0
  · subst hz; simp [coe_apply_zero]
  · exact (hQ t u v z (mem_puncturedPlane_of_ne_zero hz)).symm

theorem bilinearMapsSections_of_represents (Q : ℝ → rapidEquivariantSubmodule σ →ₗ[ℝ] rapidEquivariantSubmodule σ' →ₗ[ℝ] rapidEquivariantSubmodule σ'') (hQ : ∀ t, RepresentsBilinearMultiplication (Q t) (β t)) :
    BilinearMapsSections σ σ' σ'' β := fun t u v => by rw [bilinear_pointwise_eq_of_represents Q hQ t u v]; exact (Q t u v).2

theorem bilinearSectionMap_of_represents (Q : ℝ → rapidEquivariantSubmodule σ →ₗ[ℝ] rapidEquivariantSubmodule σ' →ₗ[ℝ] rapidEquivariantSubmodule σ'') (hQ : ∀ t, RepresentsBilinearMultiplication (Q t) (β t)) (t : ℝ) :
    bilinearSectionMap (bilinearMapsSections_of_represents Q hQ) t = Q t :=
  LinearMap.ext₂ fun u v => Subtype.ext (bilinear_pointwise_eq_of_represents Q hQ t u v)

theorem bilinearMapsSections_paramDeriv (hT : ScaledDerivBoundedCalculus) (hβ : IsScaledDerivBoundedFamily 7 β) (hg : BilinearMapsSections σ σ' σ'' β) :
    BilinearMapsSections σ σ' σ'' (paramDeriv β) := by
  intro t u v
  have hJ : IsJointlySmooth β := hβ.contDiffOn
  refine ⟨fun p => ?_, ?_, fun z => ?_⟩
  · have hD7 : IsScaledDerivBounded 7 (paramDeriv β t) :=
      ((hT _ W W).2.2.2.2.2.2.2.2.2.2.2.1 7 (paramDeriv β) (isScaledDerivBoundedFamily_paramDeriv hβ)).1 t
    have h1 := (hT (W →L[ℝ] W' →L[ℝ] W'') W (W' →L[ℝ] W'')).2.2.2.2.2.1
      (ContinuousLinearMap.id ℝ _) 7 (p - 7) (paramDeriv β t) u.1 hD7 (isRapidlyDecaying_coe u (p - 7))
    have h2 := (hT (W' →L[ℝ] W'') W' W'').2.2.2.2.2.1
      (ContinuousLinearMap.id ℝ _) (7 + (p - 7)) 0 _ v.1 h1 (isRapidlyDecaying_coe v 0)
    exact (hT W'' W'' W'').2.1 _ _ _ (le_of_eq (by ring)) h2
  · show paramDeriv β t 0 (u.1 0) (v.1 0) = 0
    simp [coe_apply_zero]
  · by_cases hz : z = 0
    · subst hz
      show paramDeriv β t 0 (u.1 0) (v.1 0) = σ'' (paramDeriv β t (-0) (u.1 (-0)) (v.1 (-0)))
      simp [coe_apply_zero]
    · have d1 := ((hJ.hasDerivAt (mem_puncturedPlane_of_ne_zero hz) t).clm_apply (hasDerivAt_const t (u.1 z))).clm_apply
        (hasDerivAt_const t (v.1 z))
      have d2 := ((hJ.hasDerivAt (mem_puncturedPlane_of_ne_zero (neg_ne_zero.mpr hz)) t).clm_apply
        (hasDerivAt_const t (u.1 (-z)))).clm_apply (hasDerivAt_const t (v.1 (-z)))
      have d3 := σ''.hasFDerivAt.comp_hasDerivAt t d2
      simp only [map_zero, add_zero] at d1 d3
      have e : ∀ s, β s z (u.1 z) (v.1 z) = σ'' (β s (-z) (u.1 (-z)) (v.1 (-z))) := fun s =>
        coe_apply_eq_map_neg (bilinearSectionMap hg s u v) z
      rw [show (fun s => β s z (u.1 z) (v.1 z)) = fun s => σ'' (β s (-z) (u.1 (-z)) (v.1 (-z)))
        from funext e] at d1
      exact d1.unique d3

theorem bilinearMapsSections_iteratedParamDeriv (hT : ScaledDerivBoundedCalculus) (hβ : IsScaledDerivBoundedFamily 7 β) (hg : BilinearMapsSections σ σ' σ'' β) (n : ℕ) :
    BilinearMapsSections σ σ' σ'' (iteratedParamDeriv β n) := by
  induction n with
  | zero => exact hg
  | succ n ih => exact bilinearMapsSections_paramDeriv hT (isScaledDerivBoundedFamily_iteratedParamDeriv hβ n) ih

theorem exists_scaledJetNormSq_le_slowWeight_pow (hW : ScaleFunctionsProperties) (hβ : IsScaledDerivBoundedFamily 7 β) (j : ℕ) (t : ℝ) :
    ∃ c, 0 ≤ c ∧ ∀ z ∈ originComplement, scaledJetNormSq j (β t) z ≤ c * slowWeight z ^ (2 * (7 : ℝ)) := by
  obtain ⟨C, hC⟩ := hβ.scaledJetNormSq_iteratedDeriv_le 0 j |t|
  refine ⟨|C|, abs_nonneg _, fun z hz => ?_⟩
  have := hC t le_rfl z hz
  simp only [iteratedDeriv_zero] at this
  exact this.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (slowWeight_rpow_nonneg hW z _))

variable {s : InnerProductScale (rapidEquivariantSubmodule σ)} {s' : InnerProductScale (rapidEquivariantSubmodule σ')} {s'' : InnerProductScale (rapidEquivariantSubmodule σ'')}

theorem isBoundedBilinear_bilinearSectionMap (hW : ScaleFunctionsProperties) (hJ : ScaledJetCalculus) (hT : ScaledDerivBoundedCalculus) (hL : ScaledJetPointwiseBound) (hs : IsStandardScale s)
    (hs' : IsStandardScale s') (hs'' : IsStandardScale s'') {m j : ℕ} (hm : 7 ≤ m) (hj : j ≤ m) (hβ : IsScaledDerivBoundedFamily 7 β)
    (hg : BilinearMapsSections σ σ' σ'' β) (t : ℝ) : s.IsBoundedBilinear s' s'' m j j (bilinearSectionMap hg t) := by
  obtain ⟨C0, -, hk⟩ := levelNorm_apply_le_of_scaledJetNormSq_le hW hJ hT hL hs hs' hs'' hm hj
  obtain ⟨c, hc0, hc⟩ := exists_scaledJetNormSq_le_slowWeight_pow hW hβ j t
  exact ⟨C0 * √c, hk (bilinearSectionMap hg t) (β t) c ((show IsJointlySmooth β from hβ.contDiffOn).contDiffOn_slice t) (bilinearSectionMap_represents hg t) hc0 hc⟩

theorem hasDerivAt_bilinearExtension_bilinearSectionMap (hW : ScaleFunctionsProperties) (hJ : ScaledJetCalculus) (hT : ScaledDerivBoundedCalculus) (hL : ScaledJetPointwiseBound) (hE : ContinuousExtensionProperties)
    (hs : IsStandardScale s) (hs' : IsStandardScale s') (hs'' : IsStandardScale s'') {m j : ℕ} (hm : 7 ≤ m) (hj : j ≤ m)
    (hβ : IsScaledDerivBoundedFamily 7 β) (hg : BilinearMapsSections σ σ' σ'' β) (t : ℝ) :
    HasDerivAt (fun r => s.bilinearExtension s' s'' m j j (bilinearSectionMap hg r))
      (s.bilinearExtension s' s'' m j j (bilinearSectionMap (bilinearMapsSections_paramDeriv hT hβ hg) t)) t := by
  have hJ' : IsJointlySmooth β := hβ.contDiffOn
  obtain ⟨C0, hC00, hkey⟩ := levelNorm_apply_le_of_scaledJetNormSq_le hW hJ hT hL hs hs' hs'' hm hj
  obtain ⟨C2, hC2⟩ := exists_scaledJetNormSq_paramDeriv_paramDeriv_le hβ j (|t| + 1)
  set c1 := ((j : ℝ) + 1) * |C2| with hc1
  have hc10 : 0 ≤ c1 := by positivity
  refine hasDerivAt_of_norm_sub_sub_smul_le_mul_sq _ _ t (C0 * √c1) fun h hh => ?_
  set R := bilinearSectionMap hg (t + h) - bilinearSectionMap hg t - h • bilinearSectionMap (bilinearMapsSections_paramDeriv hT hβ hg) t with hRdef
  have hR : RepresentsBilinearMultiplication R (familyLinearizationError β t h) := by
    intro u v z _
    simp [R, familyLinearizationError, bilinearSectionMap]
  have hD : ContDiffOn ℝ ∞ (familyLinearizationError β t h) originComplement :=
    ((hJ'.contDiffOn_slice (t + h)).sub (hJ'.contDiffOn_slice t)).sub ((hJ'.deriv_param.contDiffOn_slice t).const_smul h)
  have hc : ∀ z ∈ originComplement, scaledJetNormSq j (familyLinearizationError β t h) z ≤ (c1 * h ^ 4) * slowWeight z ^ (2 * (7 : ℝ)) := by
    intro z hz
    have hB : ∀ s ∈ Icc (t - 1) (t + 1), scaledJetNormSq j (paramDeriv (paramDeriv β) s) z ≤ |C2| * slowWeight z ^ (2 * (7 : ℝ)) := by
      intro s hs
      have hs' : |s| ≤ |t| + 1 := by
        rw [abs_le]; constructor <;> cases abs_le.mp (le_refl |t|) <;> linarith [hs.1, hs.2]
      exact (hC2 s hs' z hz).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (slowWeight_rpow_nonneg hW z _))
    calc scaledJetNormSq j (familyLinearizationError β t h) z ≤ (j + 1) * (|C2| * slowWeight z ^ (2 * (7 : ℝ))) * h ^ 4 := scaledJetNormSq_familyLinearizationError_le hJ' hz hB h hh
      _ = _ := by rw [hc1]; ring
  have hRb := hkey R (familyLinearizationError β t h) (c1 * h ^ 4) hD hR (by positivity) hc
  have hsq : √(c1 * h ^ 4) = √c1 * h ^ 2 := by
    rw [show h ^ 4 = (h ^ 2) ^ 2 by ring, Real.sqrt_mul hc10, Real.sqrt_sq (sq_nonneg h)]
  have hRB : s.IsBoundedBilinear s' s'' m j j R := ⟨_, hRb⟩
  rw [bilinearExtension_sub_sub_smul hE s s' s'' m j j _ _ _ h (isBoundedBilinear_bilinearSectionMap hW hJ hT hL hs hs' hs'' hm hj hβ hg (t + h))
    (isBoundedBilinear_bilinearSectionMap hW hJ hT hL hs hs' hs'' hm hj hβ hg t)
    (isBoundedBilinear_bilinearSectionMap hW hJ hT hL hs hs' hs'' hm hj (isScaledDerivBoundedFamily_paramDeriv hβ) (bilinearMapsSections_paramDeriv hT hβ hg) t) hRB]
  exact (norm_bilinearExtension_le hE s s' s'' m j j R _ (by positivity) hRb).trans_eq (by rw [hsq]; ring)
end

end SmoothFamilyBilinearOperator
end MonopoleEquations
