import MonopoleEquations.WeightedAnalysis.GaugeCovariantDerivativeFormula
open scoped Quaternion Topology RealInnerProductSpace ContDiff
open Filter MeasureTheory
noncomputable section
namespace MonopoleEquations.CovariantDerivCoefficient
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath

section
variable [Fact ScaledDerivBoundedCalculus] {A A' A'' : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup A']
  [NormedSpace ℝ A'] [NormedAddCommGroup A''] [NormedSpace ℝ A'']
theorem isScaledDerivBounded_const (c : A) : IsScaledDerivBounded 0 fun _ => c := ((Fact.out : ScaledDerivBoundedCalculus) A A A).1 c
theorem isScaledDerivBounded_congr {p : ℝ} {f g : ℂ → A} (h : IsScaledDerivBounded p f) (he : Set.EqOn f g originComplement) : IsScaledDerivBounded p g :=
  ((Fact.out : ScaledDerivBoundedCalculus) A A A).2.2.1 p f g h he
theorem isScaledDerivBounded_continuousLinearMap_comp (L : A →L[ℝ] A') {p : ℝ} {f : ℂ → A} (h : IsScaledDerivBounded p f) : IsScaledDerivBounded p fun z => L (f z) :=
  ((Fact.out : ScaledDerivBoundedCalculus) A A' A').2.2.2.2.1 L p f h
theorem isScaledDerivBounded_of_eqOn_open_cover {f : ℂ → A} {p : ℝ} {O O' : Set ℂ} {g g' : ℂ → A} (hf : ContDiffOn ℝ ∞ f originComplement) (hO : IsOpen O)
    (hO' : IsOpen O') (hR : ∃ R, ∀ z ∈ originComplement, R < slowWeight z → z ∈ O ∪ O') (h1 : Set.EqOn f g O) (h2 : Set.EqOn f g' O')
    (hg : IsScaledDerivBounded p g) (hg' : IsScaledDerivBounded p g') : IsScaledDerivBounded p f := by
  obtain ⟨-,-,-,-,-,-,-,-,-, h, -⟩ := (Fact.out : ScaledDerivBoundedCalculus) A A A
  exact h f p O O' g g' hf hO hO' hR h1 h2 hg hg'
theorem isScaledDerivBoundedFamily_const {p : ℝ} {f : ℂ → A} (h : IsScaledDerivBounded p f) : IsScaledDerivBoundedFamily p fun _ => f := by
  obtain ⟨-,-,-,-,-,-,-,-,-,-, h', -⟩ := (Fact.out : ScaledDerivBoundedCalculus) A A A
  exact h' p f h
theorem isScaledDerivBoundedFamily_closure_properties {p : ℝ} {β : ℝ → ℂ → A} (h : IsScaledDerivBoundedFamily p β) : (∀ t, IsScaledDerivBounded p (β t)) ∧
    (∀ L : A →L[ℝ] A', IsScaledDerivBoundedFamily p fun t z => L (β t z)) ∧ (∀ β', IsScaledDerivBoundedFamily p β' → IsScaledDerivBoundedFamily p fun t z => β t z + β' t z) ∧
    (∀ β' : ℝ → ℂ → A, (∀ t, Set.EqOn (β t) (β' t) originComplement) → IsScaledDerivBoundedFamily p β') ∧
    ∀ (L : A →L[ℝ] A' →L[ℝ] A'') q (β' : ℝ → ℂ → A'), IsScaledDerivBoundedFamily q β' → IsScaledDerivBoundedFamily (p + q) fun t z => L (β t z) (β' t z) := by
  obtain ⟨-,-,-,-,-,-,-,-,-,-,-, h', -⟩ := (Fact.out : ScaledDerivBoundedCalculus) A A' A''
  obtain ⟨a1, -, -, a4, a5, a6, a7⟩ := h' p β h
  exact ⟨a1, a4, a5, a6, a7⟩
theorem isScaledDerivBoundedFamily_of_eq_zero_of_lt_slowWeight {β : ℝ → ℂ → A} (R p : ℝ) (hs : ContDiffOn ℝ ∞ (fun q : ℝ × ℂ => β q.1 q.2) (Set.univ ×ˢ originComplement))
    (hv : ∀ t, ∀ z ∈ originComplement, R < slowWeight z → β t z = 0) : IsScaledDerivBoundedFamily p β := by
  obtain ⟨-,-,-,-,-,-,-,-,-,-,-,-,-, h⟩ := (Fact.out : ScaledDerivBoundedCalculus) A A A
  exact h β R p hs hv
end

theorem isScaledDerivBoundedFamily_continuousLinearMap_comp [Fact ScaledDerivBoundedCalculus] {A A' : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup A']
    [NormedSpace ℝ A'] (L : A →L[ℝ] A') {p : ℝ} {β : ℝ → ℂ → A} (h : IsScaledDerivBoundedFamily p β) : IsScaledDerivBoundedFamily p fun t z => L (β t z) :=
  (isScaledDerivBoundedFamily_closure_properties (A' := A') (A'' := A') h).2.1 L
theorem isScaledDerivBoundedFamily_add [Fact ScaledDerivBoundedCalculus] {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {p : ℝ} {β β' : ℝ → ℂ → A}
    (h : IsScaledDerivBoundedFamily p β) (h' : IsScaledDerivBoundedFamily p β') : IsScaledDerivBoundedFamily p fun t z => β t z + β' t z :=
  (isScaledDerivBoundedFamily_closure_properties (A' := A) (A'' := A) h).2.2.1 β' h'
theorem isScaledDerivBoundedFamily_congr [Fact ScaledDerivBoundedCalculus] {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {p : ℝ} {β β' : ℝ → ℂ → A}
    (h : IsScaledDerivBoundedFamily p β) (he : ∀ t, Set.EqOn (β t) (β' t) originComplement) : IsScaledDerivBoundedFamily p β' :=
  (isScaledDerivBoundedFamily_closure_properties (A' := A) (A'' := A) h).2.2.2.1 β' he
theorem isScaledDerivBoundedFamily_smul [Fact ScaledDerivBoundedCalculus] {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {m : ℝ → ℂ → ℝ} {β : ℝ → ℂ → A}
    (hm : IsScaledDerivBoundedFamily 0 m) (h : IsScaledDerivBoundedFamily 0 β) : IsScaledDerivBoundedFamily 0 fun t z => m t z • β t z := by
  have := (isScaledDerivBoundedFamily_closure_properties (A' := A) (A'' := A) hm).2.2.2.2 (ContinuousLinearMap.lsmul ℝ ℝ) 0 β h
  simpa using this

theorem slowWeight_le_three_of_mem_annulus [Fact ScaleFunctionsProperties] {z : ℂ} (h1 : 1 / 2 ≤ ‖z‖) (h2 : ‖z‖ ≤ 1) : slowWeight z ≤ 3 := by
  have hr : 0 < ‖z‖ := by linarith
  obtain ⟨c0, c1, -, -⟩ := cutoff_mem_Icc_and_support z
  have hl : Real.log ‖z‖ ≤ 0 := Real.log_nonpos hr.le h2
  have hl' : -Real.log ‖z‖ ≤ 1 := by
    rw [← Real.log_inv]
    have := Real.log_le_sub_one_of_pos (inv_pos.2 hr)
    have : ‖z‖⁻¹ ≤ 2 := by rw [inv_le_comm₀ hr (by norm_num)]; linarith
    linarith
  have hs : √(1 + ‖z‖ ^ 2) ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; nlinarith
  have : -(diskCutoff z * Real.log ‖z‖) ≤ 1 := by nlinarith
  simp only [slowWeight]; linarith
theorem norm_lt_half_or_one_lt_norm_of_three_lt_slowWeight [Fact ScaleFunctionsProperties] {z : ℂ} (h : 3 < slowWeight z) : ‖z‖ < 1 / 2 ∨ 1 < ‖z‖ := by
  by_contra hc; push Not at hc
  linarith [slowWeight_le_three_of_mem_annulus hc.1 hc.2]

theorem isScaledDerivBoundedFamily_lengthScale_rpow_coneExponent [Fact ScaleFunctionsProperties] [Fact WeightClassProperties] [Fact WeightProperties] {D : CouplingPath} (hD : D.IsAdmissible) : IsScaledDerivBoundedFamily 0 fun s z => lengthScale z ^ D.coneExponentAt s := by
  obtain ⟨-,-,-,-,-,-,-,-,-,-,-,-,-,-, h15, h16⟩ := (Fact.out : WeightClassProperties)
  have hk := coneExponentAt_spec_of_isAdmissible hD
  refine h16 _ (fun z => lengthScale z ^ (2 / 3 : ℝ)) 0 (h15 D.coneExponentAt hk.1).1 (fun z _ => Real.rpow_pos_of_pos (lengthScale_slowWeight_bounds z).1 _)
    (fun T => ⟨1, fun t _ z _ => ?_⟩) (fun q => ?_) ⟨1, fun z _ => ?_⟩ (fun t t' z hz => ?_)
  · rw [one_mul]
    exact Real.rpow_le_rpow_of_exponent_ge (lengthScale_slowWeight_bounds z).1 (lengthScale_slowWeight_bounds z).2.1 (hk.2.1 t).2.1
  · obtain ⟨C, hC⟩ := exists_norm_rpow_le_mul_slowWeight_rpow (2 / 3) (by norm_num) q
    refine ⟨2 ^ (2 / 3 : ℝ) * C, fun z hz hz1 => ?_⟩
    have h1 : lengthScale z ^ (2 / 3 : ℝ) ≤ (2 * ‖z‖) ^ (2 / 3 : ℝ) :=
      Real.rpow_le_rpow (lengthScale_slowWeight_bounds z).1.le (lengthScale_slowWeight_bounds_of_mem_puncturedPlane z hz).1 (by norm_num)
    rw [Real.mul_rpow (by norm_num) (norm_nonneg _)] at h1
    have h2 := hC z hz hz1
    have : (0 : ℝ) < 2 ^ (2 / 3 : ℝ) := by positivity
    calc lengthScale z ^ (2 / 3 : ℝ) ≤ 2 ^ (2 / 3 : ℝ) * ‖z‖ ^ (2 / 3 : ℝ) := h1
      _ ≤ 2 ^ (2 / 3 : ℝ) * (C * slowWeight z ^ q) := mul_le_mul_of_nonneg_left h2 this.le
      _ = _ := by ring
  · rw [Real.rpow_zero, one_mul]
    exact Real.rpow_le_one (lengthScale_slowWeight_bounds z).1.le (lengthScale_slowWeight_bounds z).2.1 (by norm_num)
  · simp [((lengthScale_slowWeight_bounds z).2.2.2.2.2.2 hz).1]

theorem isScaledDerivBounded_one_sub_cutoff [Fact ScaleFunctionsProperties] [Fact ScaledDerivBoundedCalculus] : IsScaledDerivBounded 0 fun z => 1 - diskCutoff z := by
  refine isScaledDerivBounded_of_eqOn_open_cover (O := {z | ‖z‖ < 1 / 2}) (O' := {z | 1 < ‖z‖}) (g := fun _ => (0 : ℝ)) (g' := fun _ => 1)
    ((contDiff_const.sub contDiff_cutoff).contDiffOn) (isOpen_lt continuous_norm continuous_const)
    (isOpen_lt continuous_const continuous_norm) ⟨3, fun z _ h => norm_lt_half_or_one_lt_norm_of_three_lt_slowWeight h⟩ (fun z hz => ?_) (fun z hz => ?_)
    (isScaledDerivBounded_const 0) (isScaledDerivBounded_const 1)
  · simp [(cutoff_mem_Icc_and_support z).2.2.1 (le_of_lt hz)]
  · simp [(cutoff_mem_Icc_and_support z).2.2.2 (le_of_lt hz)]

theorem isScaledDerivBoundedFamily_referenceConfigurationAt_snd [Fact ScaleFunctionsProperties] [Fact ScaledDerivBoundedCalculus] [Fact WeightProperties] [Fact SeedReferenceProperties] {D : CouplingPath} (hD : D.IsAdmissible) :
    IsScaledDerivBoundedFamily 0 fun s z => (D.referenceConfigurationAt s z).snd := by
  have h1 : IsScaledDerivBounded 0 fun z => (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) basePointSpinor) (1 - diskCutoff z) := isScaledDerivBounded_continuousLinearMap_comp _ isScaledDerivBounded_one_sub_cutoff
  refine isScaledDerivBoundedFamily_congr (isScaledDerivBoundedFamily_const h1) (fun s z hz => ?_)
  have := (referenceConfiguration_symm_and_components _ ((coneExponentAt_spec_of_isAdmissible hD).2.1 s).1 (D.path.exponentsAt s) z hz).2.2.2.2.2
  simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.one_apply]
  exact this.symm

theorem isScaledDerivBoundedFamily_covariantDerivCoeff [Fact ScaleFunctionsProperties] [Fact WeightClassProperties] [Fact ScaledDerivBoundedCalculus] [Fact WeightProperties] [Fact CoefficientsScaledBoundedEquivariant] [Fact SeedReferenceProperties] [Fact FieldComponentProperties]
    [Fact FibreAlgebraOperationsContinuousLinear] {D : CouplingPath} (hD : D.IsAdmissible) : IsScaledDerivBoundedFamily 0 (covariantDerivCoeff D) := by
  obtain ⟨-, -, -, -, -, -, hA, ha1, ha3, -⟩ := (Fact.out : CoefficientsScaledBoundedEquivariant) D hD
  obtain ⟨CM, hCM⟩ := exists_clm_eq_commutatorRep
  obtain ⟨Lp, hLp⟩ := exists_clm_eq_positivePart
  obtain ⟨-,-,-,-,-, h6, -⟩ := (Fact.out : WeightClassProperties)
  have hdl : ∀ j : Fin 2, IsScaledDerivBoundedFamily 0 fun (_ : ℝ) z => lengthScale z * partialLogDeriv connectionWeight z j := fun j => by
    refine isScaledDerivBoundedFamily_const (isScaledDerivBounded_congr (h6 connectionWeight isWeight_connectionWeight j) (fun z _ => ?_)); simp [partialLogDeriv, mul_div_assoc]
  have hk := isScaledDerivBoundedFamily_lengthScale_rpow_coneExponent hD
  let Φ (i : Fin 4) : GaugeAlgebra →L[ℝ] ModelFibreAlgebra →L[ℝ] FibreTensorSpace := ContinuousLinearMap.compL ℝ ModelFibreAlgebra ModelFibreAlgebra FibreTensorSpace (slotInclusion i) ∘L CM
  have hΦ : ∀ i ξ, Φ i ξ = slotInclusion i ∘L commutatorRep ξ := fun i ξ => by simp [Φ, hCM]
  let Sc (i : Fin 4) : ℝ →L[ℝ] ModelFibreAlgebra →L[ℝ] FibreTensorSpace := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (slotInclusion i)
  have hSc : ∀ i c, Sc i c = c • slotInclusion i := fun i c => by simp [Sc]
  let Ψ : MatterSpace →L[ℝ] ModelFibreAlgebra →L[ℝ] FibreTensorSpace := ContinuousLinearMap.compL ℝ ModelFibreAlgebra MatterSpace FibreTensorSpace spinorInclusion ∘L Lp.flip
  have hΨ : ∀ v, Ψ v = spinorInclusion ∘L positivePartEval v := fun v => by ext1 w; simp [Ψ, hLp, positivePartEval_apply]
  have t1 : IsScaledDerivBoundedFamily 0 fun s z => (lengthScale z * partialLogDeriv connectionWeight z 0) • slotInclusion 0 := by
    have := isScaledDerivBoundedFamily_continuousLinearMap_comp (Sc 0) (hdl 0); simpa only [hSc] using this
  have t2 : IsScaledDerivBoundedFamily 0 fun s z => slotInclusion 0 ∘L commutatorRep (lengthScale z • D.basePotential s z 0) := by
    have := isScaledDerivBoundedFamily_continuousLinearMap_comp (Φ 0) (hA 0); simpa only [hΦ] using this
  have t3 : IsScaledDerivBoundedFamily 0 fun s z => lengthScale z ^ D.coneExponentAt s • (slotInclusion 1 ∘L commutatorRep (firstFiberPotential (D.referenceConfigurationAt s) z)) := by
    have := isScaledDerivBoundedFamily_continuousLinearMap_comp (Φ 1) (isScaledDerivBoundedFamily_smul hk ha1); simp only [map_smul] at this; simpa only [hΦ] using this
  have hlogDeriv : IsScaledDerivBoundedFamily 0 fun s z => (lengthScale z * partialLogDeriv connectionWeight z 1) • slotInclusion 2 := by
    have := isScaledDerivBoundedFamily_continuousLinearMap_comp (Sc 2) (hdl 1); simpa only [hSc] using this
  have t5 : IsScaledDerivBoundedFamily 0 fun s z => slotInclusion 2 ∘L commutatorRep (lengthScale z • D.basePotential s z 1) := by
    have := isScaledDerivBoundedFamily_continuousLinearMap_comp (Φ 2) (hA 1); simpa only [hΦ] using this
  have t6 : IsScaledDerivBoundedFamily 0 fun s z => lengthScale z ^ D.coneExponentAt s • (slotInclusion 3 ∘L commutatorRep (secondFiberPotential (D.referenceConfigurationAt s) z)) := by
    have := isScaledDerivBoundedFamily_continuousLinearMap_comp (Φ 3) (isScaledDerivBoundedFamily_smul hk ha3); simp only [map_smul] at this; simpa only [hΦ] using this
  have t7 : IsScaledDerivBoundedFamily 0 fun s z => lengthScale z ^ D.coneExponentAt s • (spinorInclusion ∘L positivePartEval (D.referenceConfigurationAt s z).snd) := by
    have := isScaledDerivBoundedFamily_continuousLinearMap_comp Ψ (isScaledDerivBoundedFamily_smul hk (isScaledDerivBoundedFamily_referenceConfigurationAt_snd hD)); simp only [map_smul] at this; simpa only [hΨ] using this
  exact isScaledDerivBoundedFamily_add (isScaledDerivBoundedFamily_add (isScaledDerivBoundedFamily_add (isScaledDerivBoundedFamily_add (isScaledDerivBoundedFamily_add (isScaledDerivBoundedFamily_add t1 t2) t3) hlogDeriv) t5) t6) t7
end MonopoleEquations.CovariantDerivCoefficient
