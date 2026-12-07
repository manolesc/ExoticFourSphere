import MonopoleEquations.ExponentialDecay.HalfCylinderSolutions
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory
noncomputable section
namespace MonopoleEquations
namespace TorusActionWeights
open PlanarFieldEquations

abbrev ComplexCoordinateIsometry := MatterSpace ≃ₗᵢ[ℝ] EuclideanSpace ℂ (Fin 16)

def coordinateComponent (Ψ : ComplexCoordinateIsometry) (i : Fin 16) : MatterSpace →L[ℝ] ℂ :=
  ((EuclideanSpace.proj i : EuclideanSpace ℂ (Fin 16) →L[ℂ] ℂ).restrictScalars ℝ) ∘L
    Ψ.toContinuousLinearEquiv.toContinuousLinearMap

theorem coordinateComponent_apply (Ψ : ComplexCoordinateIsometry) (i : Fin 16) (v : MatterSpace) : coordinateComponent Ψ i v = Ψ v i := rfl

theorem norm_sq_eq_sum_norm_sq_coord (Ψ : ComplexCoordinateIsometry) (v : MatterSpace) : ‖v‖ ^ 2 = ∑ i, ‖Ψ v i‖ ^ 2 := by
  rw [← Ψ.norm_map v, EuclideanSpace.norm_sq_eq]

def weightPairing (y : Fin 4 → ℝ) (i : Fin 16) : ℝ := ∑ k, (matterTorusWeights i k : ℝ) * y k

theorem norm_groupAction_torusExp (Ψ : ComplexCoordinateIsometry)
    (h : ∀ y θ v i, Ψ (bifundamentalDoubletFirstRep.groupAction (torusExp y θ) v) i =
      Complex.exp ((θ * ∑ k, (matterTorusWeights i k : ℝ) * y k : ℝ) * Complex.I) * Ψ v i)
    (y : Fin 4 → ℝ) (θ : ℝ) (v : MatterSpace) : ‖bifundamentalDoubletFirstRep.groupAction (torusExp y θ) v‖ = ‖v‖ := by
  have : ‖bifundamentalDoubletFirstRep.groupAction (torusExp y θ) v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [norm_sq_eq_sum_norm_sq_coord Ψ, norm_sq_eq_sum_norm_sq_coord Ψ v]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [h, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 this

theorem imaginaryUnitGauge_eq_torusExp : imaginaryUnitGauge = torusExp ![1, 1, 0, 0] (Real.pi / 2) := by
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · fin_cases i <;> ext <;> simp [imaginaryUnitGauge, torusExp, quaternionExpJ, imaginaryUnits]
  · fin_cases i <;> simp [imaginaryUnitGauge, torusExp]

theorem torusExp_zero [Fact FrameChangeActionProperties] (y : Fin 4 → ℝ) : torusExp y 0 = 1 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hu, hadd, -⟩ := (Fact.out : FrameChangeActionProperties)
  have hs : star (torusExp y 0) * torusExp y 0 = 1 := (Unitary.mem_iff.1 (hu y 0)).1
  have h2 : torusExp y 0 = torusExp y 0 * torusExp y 0 := by simpa using hadd y 0 0
  calc torusExp y 0 = star (torusExp y 0) * torusExp y 0 * torusExp y 0 := by rw [hs, one_mul]
    _ = star (torusExp y 0) * (torusExp y 0 * torusExp y 0) := by rw [mul_assoc]
    _ = star (torusExp y 0) * torusExp y 0 := by rw [← h2]
    _ = 1 := hs

theorem hasDerivAt_groupAction_torusExp [Fact FrameChangeActionProperties] [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary] (y : Fin 4 → ℝ) (θ : ℝ) :
    HasDerivAt (fun t => bifundamentalDoubletFirstRep.groupAction (torusExp y t)) (bifundamentalDoubletFirstRep.groupAction (torusExp y θ) * infinitesimalRepresentation (torusVector y)) θ := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hadd, -, hd, -⟩ := (Fact.out : FrameChangeActionProperties)
  have hV : bifundamentalDoubletFirstRep.IsQuaternionicUnitary := (Fact.out : BifundamentalDoubletFirstRepIsQuaternionicUnitary)
  have hdiff : DifferentiableAt ℝ bifundamentalDoubletFirstRep.groupAction (torusExp y 0) :=
    (hV.contDiff_groupAction.differentiable (by simp)).differentiableAt
  have h0 : HasDerivAt (fun t => bifundamentalDoubletFirstRep.groupAction (torusExp y t)) (infinitesimalRepresentation (torusVector y)) 0 := by
    have := hdiff.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hd y 0)
    simpa [torusExp_zero, QuaternionicRepresentation.infinitesimalAction, Function.comp_def] using this
  have h1 : HasDerivAt (fun t => bifundamentalDoubletFirstRep.groupAction (torusExp y (t - θ))) (infinitesimalRepresentation (torusVector y)) θ :=
    HasDerivAt.comp_sub_const θ θ (by simpa using h0)
  have h2 := h1.const_mul (bifundamentalDoubletFirstRep.groupAction (torusExp y θ))
  refine h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
  have : torusExp y t = torusExp y θ * torusExp y (t - θ) := by rw [← hadd]; congr 1; ring
  simp only [this, hV.groupAction_mul]

theorem half_coneExponent_le_abs_weight_of_admissibleExponentsAt (τ : ℝ) (y : Fin 4 → ℝ) (h : AdmissibleExponentsAt τ y) (i : Fin 16) (n : ℤ) :
    coneExponent τ / 2 ≤ |(1 - weightPairing y i - ((matterTorusWeights i 0 : ℝ) + matterTorusWeights i 1) / 2) + 2 * n| := by
  have hp : ∀ A B : ℝ, coneExponent τ / 2 ≤ |A| → B = A → coneExponent τ / 2 ≤ |B| := fun A B h e => e ▸ h
  have hm : ∀ A B : ℝ, coneExponent τ / 2 ≤ |A| → B = -A → coneExponent τ / 2 ≤ |B| := fun A B h e => by
    rw [e, abs_neg]; exact h
  fin_cases i
  · refine hp _ _ (h.spinor_exponents_separated (n) (1) (Or.inl rfl)).1 ?_
    simp [weightPairing, matterTorusWeights, Fin.sum_univ_four]
    try ring
  · refine hp _ _ (h.spinor_exponents_separated (n) (-1) (Or.inr rfl)).1 ?_
    simp [weightPairing, matterTorusWeights, Fin.sum_univ_four]
    try ring
  · refine hm _ _ (h.spinor_exponents_separated (-n-1) (-1) (Or.inr rfl)).1 ?_
    simp [weightPairing, matterTorusWeights, Fin.sum_univ_four]
    try ring
  · refine hm _ _ (h.spinor_exponents_separated (-n-1) (1) (Or.inl rfl)).1 ?_
    simp [weightPairing, matterTorusWeights, Fin.sum_univ_four]
    try ring
  · refine hm _ _ (h.spinor_exponents_separated (-n) (-1) (Or.inr rfl)).2.2.2 ?_
    simp [weightPairing, matterTorusWeights, Fin.sum_univ_four]
    try ring
  · refine hm _ _ (h.spinor_exponents_separated (-n) (1) (Or.inl rfl)).2.2.2 ?_
    simp [weightPairing, matterTorusWeights, Fin.sum_univ_four]
    try ring
  · refine hp _ _ (h.spinor_exponents_separated (n) (1) (Or.inl rfl)).2.2.1 ?_
    simp [weightPairing, matterTorusWeights, Fin.sum_univ_four]
    try ring
  · refine hp _ _ (h.spinor_exponents_separated (n) (-1) (Or.inr rfl)).2.2.1 ?_
    simp [weightPairing, matterTorusWeights, Fin.sum_univ_four]
    try ring
  · refine hm _ _ (h.spinor_exponents_separated (-n-1) (-1) (Or.inr rfl)).2.2.1 ?_
    simp [weightPairing, matterTorusWeights, Fin.sum_univ_four]
    try ring
  · refine hm _ _ (h.spinor_exponents_separated (-n-1) (1) (Or.inl rfl)).2.2.1 ?_
    simp [weightPairing, matterTorusWeights, Fin.sum_univ_four]
    try ring
  · refine hp _ _ (h.spinor_exponents_separated (n+1) (1) (Or.inl rfl)).2.2.2 ?_
    simp [weightPairing, matterTorusWeights, Fin.sum_univ_four]
    try ring
  · refine hp _ _ (h.spinor_exponents_separated (n+1) (-1) (Or.inr rfl)).2.2.2 ?_
    simp [weightPairing, matterTorusWeights, Fin.sum_univ_four]
    try ring
  · refine hp _ _ (h.spinor_exponents_separated (n) (1) (Or.inl rfl)).2.1 ?_
    simp [weightPairing, matterTorusWeights, Fin.sum_univ_four]
    try ring
  · refine hp _ _ (h.spinor_exponents_separated (n) (-1) (Or.inr rfl)).2.1 ?_
    simp [weightPairing, matterTorusWeights, Fin.sum_univ_four]
    try ring
  · refine hm _ _ (h.spinor_exponents_separated (-n-1) (-1) (Or.inr rfl)).2.1 ?_
    simp [weightPairing, matterTorusWeights, Fin.sum_univ_four]
    try ring
  · refine hm _ _ (h.spinor_exponents_separated (-n-1) (1) (Or.inl rfl)).2.1 ?_
    simp [weightPairing, matterTorusWeights, Fin.sum_univ_four]
    try ring

theorem cexp_neg_add_pi_mul_I_eq_mul (W c θ : ℝ) :
    Complex.exp (((-(θ + Real.pi) * W : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((Real.pi : ℂ) * ((1 - W - c / 2 : ℝ) : ℂ) * Complex.I) *
        (Complex.exp (((-θ * W : ℝ) : ℂ) * Complex.I) *
          -Complex.exp (((Real.pi / 2 * c : ℝ) : ℂ) * Complex.I)) := by
  have h1 : -Complex.exp (((Real.pi / 2 * c : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((Real.pi : ℂ) * Complex.I) *
        Complex.exp (((Real.pi / 2 * c : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.exp_pi_mul_I]; ring
  rw [h1, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
  rw [show (Real.pi : ℂ) * ((1 - W - c / 2 : ℝ) : ℂ) * Complex.I +
      (((-θ * W : ℝ) : ℂ) * Complex.I + ((Real.pi : ℂ) * Complex.I +
        ((Real.pi / 2 * c : ℝ) : ℂ) * Complex.I)) =
      ((-(θ + Real.pi) * W : ℝ) : ℂ) * Complex.I + 2 * Real.pi * Complex.I by
    push_cast; ring]
  rw [Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

end TorusActionWeights
open TorusActionWeights PlanarFieldEquations

theorem spinorSpectralGap_of_facts [Fact MatterWeightDecomposition] [Fact TwistedDerivL2LowerBound] [Fact FrameChangeActionProperties] [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary] : SpinorSpectralGap := by
  intro τ y hG φ hφ hper
  obtain ⟨Ψ, hΨ⟩ := (Fact.out : MatterWeightDecomposition)
  have hW : TwistedDerivL2LowerBound := Fact.out
  have hκ : 0 ≤ coneExponent τ / 2 := by
    have := hG.mem_unitInterval.1
    simp only [coneExponent]; linarith
  let U : ℝ → MatterSpace →L[ℝ] MatterSpace := fun t => bifundamentalDoubletFirstRep.groupAction (torusExp y t)
  let D : ℝ → MatterSpace := fun θ => deriv φ θ - infinitesimalRepresentation (torusVector y) (φ θ)
  have hUd : ∀ θ, HasDerivAt U (U θ * infinitesimalRepresentation (torusVector y)) θ := hasDerivAt_groupAction_torusExp y
  have hUc : Continuous U := continuous_iff_continuousAt.2 fun θ => (hUd θ).continuousAt
  have hφd : ∀ θ, HasDerivAt φ (deriv φ θ) θ :=
    fun θ => (hφ.differentiable one_ne_zero θ).hasDerivAt
  have hDc : Continuous D :=
    (hφ.continuous_deriv le_rfl).sub ((infinitesimalRepresentation (torusVector y)).continuous.comp hφ.continuous)
  let ψ : ℝ → MatterSpace := fun θ => U (-θ) (φ θ)
  have hψ : ∀ θ, HasDerivAt ψ (U (-θ) (D θ)) θ := by
    intro θ
    have h1 : HasDerivAt (fun t => U (-t)) (-(U (-θ) * infinitesimalRepresentation (torusVector y))) θ := by
      simpa [Function.comp_def] using (hUd (-θ)).scomp θ (hasDerivAt_neg θ)
    have h2 := h1.clm_apply (hφd θ)
    have e : U (-θ) (D θ) = (-(U (-θ) * infinitesimalRepresentation (torusVector y))) (φ θ) + U (-θ) (deriv φ θ) := by
      show U (-θ) (deriv φ θ - infinitesimalRepresentation (torusVector y) (φ θ)) =
        -(U (-θ) (infinitesimalRepresentation (torusVector y) (φ θ))) + U (-θ) (deriv φ θ)
      rw [map_sub]; abel
    rw [e]
    exact h2
  let f : Fin 16 → ℝ → ℂ := fun i θ => Ψ (ψ θ) i
  have hf : ∀ i θ, HasDerivAt (f i) (Ψ (U (-θ) (D θ)) i) θ := fun i θ =>
    (coordinateComponent Ψ i).hasFDerivAt.comp_hasDerivAt θ (hψ θ)
  have hdf : ∀ i, deriv (f i) = fun θ => Ψ (U (-θ) (D θ)) i := fun i =>
    funext fun θ => (hf i θ).deriv
  have hdc : ∀ i, Continuous (deriv (f i)) := fun i => by
    rw [hdf]
    exact (coordinateComponent Ψ i).continuous.comp ((hUc.comp continuous_neg).clm_apply hDc)
  have hC : ∀ i, ContDiff ℝ 1 (f i) := fun i =>
    contDiff_one_iff_deriv.2 ⟨fun θ => (hf i θ).differentiableAt, hdc i⟩
  have hfc : ∀ i, Continuous (f i) := fun i => (hC i).continuous
  have hP : ∀ i θ, f i (θ + Real.pi) = Complex.exp ((Real.pi : ℂ) *
      ((1 - weightPairing y i - ((matterTorusWeights i 0 : ℝ) + matterTorusWeights i 1) / 2 : ℝ) : ℂ) * Complex.I) * f i θ := by
    intro i θ
    have e1 : f i (θ + Real.pi) = Complex.exp (((-(θ + Real.pi) * weightPairing y i : ℝ) : ℂ) * Complex.I) *
        Ψ (φ (θ + Real.pi)) i := hΨ y _ _ i
    have e2 : f i θ = Complex.exp (((-θ * weightPairing y i : ℝ) : ℂ) * Complex.I) * Ψ (φ θ) i :=
      hΨ y _ _ i
    have e3 : Ψ (φ θ) i = -Complex.exp (((Real.pi / 2 * ((matterTorusWeights i 0 : ℝ) + matterTorusWeights i 1) : ℝ) : ℂ) *
        Complex.I) * Ψ (φ (θ + Real.pi)) i := by
      have h4 := hΨ ![1, 1, 0, 0] (Real.pi / 2) (φ (θ + Real.pi)) i
      rw [← imaginaryUnitGauge_eq_torusExp] at h4
      have h5 : ∑ k, (matterTorusWeights i k : ℝ) * (![1, 1, 0, 0] : Fin 4 → ℝ) k = (matterTorusWeights i 0 : ℝ) + matterTorusWeights i 1 := by
        simp [Fin.sum_univ_four]
      rw [h5] at h4
      have h6 : Ψ (φ θ) i = -Ψ (bifundamentalDoubletFirstRep.groupAction imaginaryUnitGauge (φ (θ + Real.pi))) i := by
        conv_lhs => rw [hper θ]
        simp
      rw [h6, h4, neg_mul]
    rw [e1, e2, e3, cexp_neg_add_pi_mul_I_eq_mul]
    ring
  have hI : ∀ i, (coneExponent τ / 2) ^ 2 * ∫ θ in (0 : ℝ)..Real.pi, ‖f i θ‖ ^ 2 ≤
      ∫ θ in (0 : ℝ)..Real.pi, ‖deriv (f i) θ‖ ^ 2 := fun i =>
    hW (f i) _ _ (hC i) hκ (fun n => half_coneExponent_le_abs_weight_of_admissibleExponentsAt τ y hG i n) (hP i)
  have hn1 : ∀ θ, ‖φ θ‖ ^ 2 = ∑ i, ‖f i θ‖ ^ 2 := fun θ => by
    rw [← norm_groupAction_torusExp Ψ hΨ y (-θ) (φ θ), norm_sq_eq_sum_norm_sq_coord Ψ]
  have hn2 : ∀ θ, ‖D θ‖ ^ 2 = ∑ i, ‖deriv (f i) θ‖ ^ 2 := fun θ => by
    rw [← norm_groupAction_torusExp Ψ hΨ y (-θ) (D θ), norm_sq_eq_sum_norm_sq_coord Ψ]
    simp only [hdf]
    rfl
  have hi1 : ∀ i, IntervalIntegrable (fun θ => ‖f i θ‖ ^ 2) volume 0 Real.pi := fun i =>
    ((hfc i).norm.pow 2).intervalIntegrable _ _
  have hi2 : ∀ i, IntervalIntegrable (fun θ => ‖deriv (f i) θ‖ ^ 2) volume 0 Real.pi := fun i =>
    ((hdc i).norm.pow 2).intervalIntegrable _ _
  calc (coneExponent τ / 2) ^ 2 * ∫ θ in (0 : ℝ)..Real.pi, ‖φ θ‖ ^ 2
      = ∑ i, (coneExponent τ / 2) ^ 2 * ∫ θ in (0 : ℝ)..Real.pi, ‖f i θ‖ ^ 2 := by
        simp_rw [hn1]
        rw [intervalIntegral.integral_finsetSum fun i _ => hi1 i, Finset.mul_sum]
    _ ≤ ∑ i, ∫ θ in (0 : ℝ)..Real.pi, ‖deriv (f i) θ‖ ^ 2 :=
        Finset.sum_le_sum fun i _ => hI i
    _ = ∫ θ in (0 : ℝ)..Real.pi, ‖deriv φ θ - infinitesimalRepresentation (torusVector y) (φ θ)‖ ^ 2 := by
        rw [← intervalIntegral.integral_finsetSum fun i _ => hi2 i]
        exact intervalIntegral.integral_congr fun θ _ => (hn2 θ).symm

instance instFactSpinorSpectralGap [Fact MatterWeightDecomposition] [Fact TwistedDerivL2LowerBound] [Fact FrameChangeActionProperties]
    [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary] : Fact SpinorSpectralGap := ⟨spinorSpectralGap_of_facts⟩

end MonopoleEquations
