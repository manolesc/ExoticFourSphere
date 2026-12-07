import MonopoleEquations.WeightedAnalysis.LocallyUniformScaledDerivBounds
open scoped Topology ContDiff Nat
open Set Filter MeasureTheory
noncomputable section
namespace MonopoleEquations
namespace TameFamilyCalculus
open WeightedPuncturedPlane

variable {A A' A'' X : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup A']
  [NormedSpace ℝ A'] [NormedAddCommGroup A''] [NormedSpace ℝ A''] [NormedAddCommGroup X]
  [NormedSpace ℝ X]

theorem IsTameFamily.deriv_time {p : ℝ} {β : ℝ → ℂ → X} (h : IsScaledDerivBoundedFamily p β) : IsScaledDerivBoundedFamily p (timeDeriv β) := by
  obtain ⟨h1, h2⟩ := isScaledDerivBoundedFamily_iff.1 h
  refine isScaledDerivBoundedFamily_iff.2 ⟨h1.isJointlySmooth_timeDeriv, fun i => ?_⟩
  have := h2 (i + 1)
  rwa [Function.iterate_succ_apply] at this

theorem timeDeriv_const (f : ℂ → X) : timeDeriv (fun _ : ℝ => f) = fun _ _ => 0 := by
  funext t w; simp [timeDeriv]

theorem iterate_succ_timeDeriv_const (f : ℂ → X) (i : ℕ) : timeDeriv^[i + 1] (fun _ : ℝ => f) = fun _ _ => 0 := by
  induction i with
  | zero => simpa using timeDeriv_const f
  | succ i ih => rw [Function.iterate_succ_apply', ih]; exact timeDeriv_const (fun _ => (0 : X))

theorem isLocallyUniformlyScaledDerivBounded_zero (p : ℝ) : IsLocallyUniformlyScaledDerivBounded p (fun (_ : ℝ) (_ : ℂ) => (0 : X)) :=
  fun _ _ => ⟨0, fun _ _ _ _ => by simp [scaledJetNormSq_const]⟩

theorem isScaledDerivBoundedFamily_const {p : ℝ} {f : ℂ → X} (hf : IsScaledDerivBounded p f) : IsScaledDerivBoundedFamily p fun _ => f := by
  refine isScaledDerivBoundedFamily_iff.2 ⟨hf.contDiffOn.comp contDiffOn_snd fun q hq => hq.2, fun i => ?_⟩
  cases i with
  | zero =>
    intro k T
    obtain ⟨C, hC⟩ := hf.scaledJetNormSq_le k
    exact ⟨C, fun t _ z hz => hC z hz⟩
  | succ i => rw [iterate_succ_timeDeriv_const]; exact isLocallyUniformlyScaledDerivBounded_zero p

theorem isScaledDerivBounded_of_isScaledDerivBoundedFamily {p : ℝ} {β : ℝ → ℂ → X} (h : IsScaledDerivBoundedFamily p β) (t : ℝ) : IsScaledDerivBounded p (β t) := by
  obtain ⟨h1, h2⟩ := isScaledDerivBoundedFamily_iff.1 h
  refine ⟨h1.contDiffOn_fixedTime t, fun k => ?_⟩
  obtain ⟨C, hC⟩ := h2 0 k |t|
  exact ⟨C, fun z hz => hC t le_rfl z hz⟩

theorem isScaledDerivBoundedFamily_mono (hW : ScaleFunctionsProperties) {p q : ℝ} (hpq : p ≤ q) {β : ℝ → ℂ → X} (h : IsScaledDerivBoundedFamily p β) :
    IsScaledDerivBoundedFamily q β := by
  obtain ⟨h1, h2⟩ := isScaledDerivBoundedFamily_iff.1 h
  exact isScaledDerivBoundedFamily_iff.2 ⟨h1, fun i => isLocallyUniformlyScaledDerivBounded_mono hW hpq (h2 i)⟩

theorem isScaledDerivBoundedFamily_lengthScaleSmulDeriv (hW : ScaleFunctionsProperties) (hJ : ScaledJetCalculus) {p : ℝ} {β : ℝ → ℂ → A} (h : IsScaledDerivBoundedFamily p β) :
    IsScaledDerivBoundedFamily p (lengthScaleSmulDeriv β) := by
  obtain ⟨h1, h2⟩ := isScaledDerivBoundedFamily_iff.1 h
  exact isScaledDerivBoundedFamily_iff.2 ⟨h1.scaledDeriv hW, fun i => isLocallyUniformlyScaledDerivBounded_congr hJ (iterate_timeDeriv_lengthScaleSmulDeriv h1 i).symm_family (isLocallyUniformlyScaledDerivBounded_lengthScaleSmulDeriv hW hJ (h1.timeDeriv_iterate i) (h2 i))⟩

theorem isScaledDerivBoundedFamily_clm_comp (hW : ScaleFunctionsProperties) (hJ : ScaledJetCalculus) (L : A →L[ℝ] A') {p : ℝ} {β : ℝ → ℂ → A}
    (h : IsScaledDerivBoundedFamily p β) : IsScaledDerivBoundedFamily p fun t z => L (β t z) := by
  obtain ⟨h1, h2⟩ := isScaledDerivBoundedFamily_iff.1 h
  exact isScaledDerivBoundedFamily_iff.2 ⟨h1.clm_comp L, fun i =>
    isLocallyUniformlyScaledDerivBounded_congr hJ (iterate_timeDeriv_clm_comp L h1 i).symm_family (isLocallyUniformlyScaledDerivBounded_clm_comp hW hJ L (h1.timeDeriv_iterate i) (h2 i))⟩

theorem isScaledDerivBoundedFamily_add (hW : ScaleFunctionsProperties) (hJ : ScaledJetCalculus) {p : ℝ} {β β' : ℝ → ℂ → X} (h : IsScaledDerivBoundedFamily p β)
    (h' : IsScaledDerivBoundedFamily p β') : IsScaledDerivBoundedFamily p fun t z => β t z + β' t z := by
  obtain ⟨h1, h2⟩ := isScaledDerivBoundedFamily_iff.1 h
  obtain ⟨h1', h2'⟩ := isScaledDerivBoundedFamily_iff.1 h'
  exact isScaledDerivBoundedFamily_iff.2 ⟨h1.add h1', fun i => isLocallyUniformlyScaledDerivBounded_congr hJ (iterate_timeDeriv_add h1 h1' i).symm_family
    (isLocallyUniformlyScaledDerivBounded_add hW (h1.timeDeriv_iterate i) (h1'.timeDeriv_iterate i) (h2 i) (h2' i))⟩

theorem isScaledDerivBoundedFamily_congr (hJ : ScaledJetCalculus) {p : ℝ} {β β' : ℝ → ℂ → X} (h : IsScaledDerivBoundedFamily p β) (he : EqOnPuncturedPlane β β') :
    IsScaledDerivBoundedFamily p β' := by
  obtain ⟨h1, h2⟩ := isScaledDerivBoundedFamily_iff.1 h
  exact isScaledDerivBoundedFamily_iff.2 ⟨isJointlySmooth_congr he h1, fun i => isLocallyUniformlyScaledDerivBounded_congr hJ (timeDeriv_iterate_congr he i) (h2 i)⟩

theorem isLocallyUniformlyScaledDerivBounded_iterate_timeDeriv_bilinear (hW : ScaleFunctionsProperties) (hJ : ScaledJetCalculus) (L : A →L[ℝ] A' →L[ℝ] A'') {p q : ℝ} (i : ℕ) :
    ∀ (β : ℝ → ℂ → A) (β' : ℝ → ℂ → A'), IsScaledDerivBoundedFamily p β → IsScaledDerivBoundedFamily q β' →
      IsLocallyUniformlyScaledDerivBounded (p + q) (timeDeriv^[i] fun t z => L (β t z) (β' t z)) := by
  induction i with
  | zero =>
    intro β β' h h'
    obtain ⟨h1, h2⟩ := isScaledDerivBoundedFamily_iff.1 h
    obtain ⟨h1', h2'⟩ := isScaledDerivBoundedFamily_iff.1 h'
    exact isLocallyUniformlyScaledDerivBounded_bilinear hW hJ L h1 h1' (h2 0) (h2' 0)
  | succ i ih =>
    intro β β' h h'
    obtain ⟨h1, h2⟩ := isScaledDerivBoundedFamily_iff.1 h
    obtain ⟨h1', h2'⟩ := isScaledDerivBoundedFamily_iff.1 h'
    rw [Function.iterate_succ_apply]
    have j1 : IsJointlySmooth fun t z => L (timeDeriv β t z) (β' t z) := IsJointlySmooth.bilinear L h1.isJointlySmooth_timeDeriv h1'
    have j2 : IsJointlySmooth fun t z => L (β t z) (timeDeriv β' t z) := IsJointlySmooth.bilinear L h1 h1'.isJointlySmooth_timeDeriv
    have e1 := timeDeriv_iterate_congr (timeDeriv_bilinear L h1 h1') i
    have e2 := iterate_timeDeriv_add j1 j2 i
    exact isLocallyUniformlyScaledDerivBounded_congr hJ (e1.trans_family e2).symm_family
      (isLocallyUniformlyScaledDerivBounded_add hW (j1.timeDeriv_iterate i) (j2.timeDeriv_iterate i) (ih _ _ (IsTameFamily.deriv_time h) h') (ih _ _ h (IsTameFamily.deriv_time h')))

theorem isScaledDerivBoundedFamily_bilinear (hW : ScaleFunctionsProperties) (hJ : ScaledJetCalculus) (L : A →L[ℝ] A' →L[ℝ] A'') {p q : ℝ}
    {β : ℝ → ℂ → A} {β' : ℝ → ℂ → A'} (h : IsScaledDerivBoundedFamily p β) (h' : IsScaledDerivBoundedFamily q β') :
    IsScaledDerivBoundedFamily (p + q) fun t z => L (β t z) (β' t z) :=
  isScaledDerivBoundedFamily_iff.2 ⟨IsJointlySmooth.bilinear L (isScaledDerivBoundedFamily_iff.1 h).1 (isScaledDerivBoundedFamily_iff.1 h').1, fun i => isLocallyUniformlyScaledDerivBounded_iterate_timeDeriv_bilinear hW hJ L i β β' h h'⟩

theorem isScaledDerivBoundedFamily_zero_of_contDiff {a : ℝ → X} (ha : ContDiff ℝ ∞ a) : IsScaledDerivBoundedFamily 0 fun t (_ : ℂ) => a t := by
  refine ⟨(ha.comp contDiff_fst).contDiffOn, fun i k T => ?_⟩
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := -T) (b := T)).exists_bound_of_continuousOn
    (ha.continuous_iteratedDeriv i (by exact_mod_cast le_top)).continuousOn
  refine ⟨M ^ 2, fun t ht z _ => ?_⟩
  show scaledJetNormSq k (fun _ => iteratedDeriv i a t) z ≤ M ^ 2 * slowWeight z ^ (2 * (0 : ℝ))
  rw [scaledJetNormSq_const, mul_zero, Real.rpow_zero, mul_one]
  exact pow_le_pow_left₀ (norm_nonneg _) (hM t (abs_le.1 ht)) 2

end TameFamilyCalculus
end MonopoleEquations
