import MonopoleEquations.RadialAndCylinderGauges.MetricAndCovarianceProperties
import MonopoleEquations.GaugeRepresentations.QuaternionicRepresentationFacts
import MonopoleEquations.ConnectionsAndCurvature.CovariantDerivativeCongr
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace HyperbolicProductSeedField
open PlanarFieldEquations

def mkField (a : Fin 4 → GaugeAlgebra) (φ : MatterSpace) : FieldSpace := WithLp.toLp 2 (WithLp.toLp 2 a, φ)

theorem fieldSpace_ext {v w : FieldSpace} (h : ∀ i, v.fst i = w.fst i) (h2 : v.snd = w.snd) : v = w := by
  apply WithLp.ofLp_injective 2
  refine Prod.ext ?_ h2
  apply WithLp.ofLp_injective 2
  funext i; exact h i

@[simp] theorem add_fst (v w : FieldSpace) (i : Fin 4) : (v + w).fst i = v.fst i + w.fst i := rfl
@[simp] theorem add_snd (v w : FieldSpace) : (v + w).snd = v.snd + w.snd := rfl
@[simp] theorem smul_fst (r : ℝ) (v : FieldSpace) (i : Fin 4) : (r • v).fst i = r • v.fst i := rfl
@[simp] theorem smul_snd (r : ℝ) (v : FieldSpace) : (r • v).snd = r • v.snd := rfl
@[simp] theorem neg_fst (v : FieldSpace) (i : Fin 4) : (-v).fst i = -v.fst i := rfl
@[simp] theorem neg_snd (v : FieldSpace) : (-v).snd = -v.snd := rfl
@[simp] theorem zero_fst (i : Fin 4) : (0 : FieldSpace).fst i = 0 := rfl
@[simp] theorem zero_snd : (0 : FieldSpace).snd = 0 := rfl
@[simp] theorem mkField_fst (a : Fin 4 → GaugeAlgebra) (φ : MatterSpace) (i : Fin 4) : (mkField a φ).fst i = a i := rfl
@[simp] theorem mkField_snd (a : Fin 4 → GaugeAlgebra) (φ : MatterSpace) : (mkField a φ).snd = φ := rfl
theorem fieldSymmetryAction_snd (k : SpinGaugeMonoid 2 2) (v : FieldSpace) : (fieldSymmetryAction k v).snd = bifundamentalDoubletFirstRep.positiveAction k v.snd := rfl

theorem hyperbolicProductSeed_eq_mkField (z : ℂ) : hyperbolicProductSeed z = mkField ![0, (Real.tanh z.re / 2) • diagonalBasisSum, 0, (Real.tanh z.im / 2) • diagonalBasisSum] basePointSpinor := rfl

def diagonalFieldSecondFrame : FieldSpace := mkField ![0, (1 / 2 : ℝ) • diagonalBasisSum, 0, 0] 0
def diagonalFieldFourthFrame : FieldSpace := mkField ![0, 0, 0, (1 / 2 : ℝ) • diagonalBasisSum] 0
def basePointField : FieldSpace := mkField 0 basePointSpinor

theorem hyperbolicProductSeed_eq_tanh_smul_add : hyperbolicProductSeed = fun z => (Real.tanh (Complex.reCLM z) • diagonalFieldSecondFrame + Real.tanh (Complex.imCLM z) • diagonalFieldFourthFrame) + basePointField := by
  funext z
  apply fieldSpace_ext
  · intro i; fin_cases i <;> simp [hyperbolicProductSeed_eq_mkField, diagonalFieldSecondFrame, diagonalFieldFourthFrame, basePointField, smul_smul, div_eq_mul_inv]
  · simp [hyperbolicProductSeed_eq_mkField, diagonalFieldSecondFrame, diagonalFieldFourthFrame, basePointField]

theorem tanh_eq_sinh_div_cosh : Real.tanh = Real.sinh / Real.cosh := funext fun x => by simp [Real.tanh_eq_sinh_div_cosh]

theorem hasDerivAt_tanh (x : ℝ) : HasDerivAt Real.tanh (1 - Real.tanh x ^ 2) x := by
  have hc : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
  have h := (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) hc
  have e : 1 - Real.tanh x ^ 2 = (Real.cosh x * Real.cosh x - Real.sinh x * Real.sinh x) / Real.cosh x ^ 2 := by
    rw [Real.tanh_eq_sinh_div_cosh, div_pow, one_sub_div (pow_ne_zero 2 hc)]; ring
  rw [e, tanh_eq_sinh_div_cosh]; exact h

theorem contDiff_tanh : ContDiff ℝ ∞ Real.tanh := by
  rw [show Real.tanh = fun x => Real.sinh x / Real.cosh x from funext Real.tanh_eq_sinh_div_cosh]
  exact Real.contDiff_sinh.div Real.contDiff_cosh fun x => (Real.cosh_pos x).ne'

theorem exists_polynomial_iteratedDeriv_tanh (n : ℕ) : ∃ p : Polynomial ℝ, ∀ x, iteratedDeriv n Real.tanh x = p.eval (Real.tanh x) := by
  induction n with
  | zero => exact ⟨Polynomial.X, fun x => by simp⟩
  | succ n ih =>
    obtain ⟨p, hp⟩ := ih
    refine ⟨Polynomial.derivative p * (1 - Polynomial.X ^ 2), fun x => ?_⟩
    rw [iteratedDeriv_succ, show iteratedDeriv n Real.tanh = (fun y => p.eval y) ∘ Real.tanh from funext hp]
    rw [((p.hasDerivAt (Real.tanh x)).comp x (hasDerivAt_tanh x)).deriv]
    simp [Polynomial.eval_mul]

theorem exists_bound_norm_iteratedDeriv_tanh (n : ℕ) : ∃ C, ∀ x, ‖iteratedDeriv n Real.tanh x‖ ≤ C := by
  obtain ⟨p, hp⟩ := exists_polynomial_iteratedDeriv_tanh n
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (Polynomial.continuous p).continuousOn
  refine ⟨C, fun x => ?_⟩
  rw [hp]; exact hC _ ⟨(Real.neg_one_lt_tanh x).le, (Real.tanh_lt_one x).le⟩

section
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem iteratedFDerivNorm_comp_smul_le (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g) (j : ℕ) (C : ℝ) (hC : ∀ x, ‖iteratedDeriv j g x‖ ≤ C)
    (L : ℂ →L[ℝ] ℝ) (B : F) (z : ℂ) :
    iteratedFDerivNorm j (fun z => g (L z) • B) z ≤ ‖(ContinuousLinearMap.id ℝ ℝ).smulRight B‖ * (C * ‖L‖ ^ j) := by
  have h1 : (fun z => g (L z) • B) = ((ContinuousLinearMap.id ℝ ℝ).smulRight B) ∘ (g ∘ L) := by
    funext z; simp
  have hgL : ContDiff ℝ ∞ (g ∘ L) := hg.comp L.contDiff
  show ‖iteratedFDeriv ℝ j (fun z => g (L z) • B) z‖ ≤ _
  rw [h1]
  refine (ContinuousLinearMap.norm_iteratedFDeriv_comp_left _ hgL.contDiffAt
    (by exact_mod_cast le_top)).trans ?_
  gcongr
  rw [ContinuousLinearMap.iteratedFDeriv_comp_right L hg z (by exact_mod_cast le_top)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  gcongr
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]; exact hC _

theorem iteratedFDerivNorm_add_le (f g : ℂ → F) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (j : ℕ) (z : ℂ) :
    iteratedFDerivNorm j (fun z => f z + g z) z ≤ iteratedFDerivNorm j f z + iteratedFDerivNorm j g z := by
  show ‖iteratedFDeriv ℝ j (f + g) z‖ ≤ _
  rw [iteratedFDeriv_add_apply (hf.contDiffAt.of_le (by exact_mod_cast le_top))
    (hg.contDiffAt.of_le (by exact_mod_cast le_top))]
  exact norm_add_le _ _

theorem iteratedFDerivNorm_const_le (B : F) (j : ℕ) (z : ℂ) : iteratedFDerivNorm j (fun _ : ℂ => B) z ≤ ‖B‖ := by
  rcases j with _ | j
  · show ‖iteratedFDeriv ℝ 0 (fun _ : ℂ => B) z‖ ≤ _
    rw [norm_iteratedFDeriv_zero]
  · show ‖iteratedFDeriv ℝ (j + 1) (fun _ : ℂ => B) z‖ ≤ _
    rw [iteratedFDeriv_const_of_ne (by omega)]; simp
end

theorem contDiff_hyperbolicProductSeed : ContDiff ℝ ∞ hyperbolicProductSeed := by
  rw [hyperbolicProductSeed_eq_tanh_smul_add]
  exact (((contDiff_tanh.comp Complex.reCLM.contDiff).smul contDiff_const).add
    ((contDiff_tanh.comp Complex.imCLM.contDiff).smul contDiff_const)).add contDiff_const

theorem exists_bound_iteratedFDerivNorm_hyperbolicProductSeed (j : ℕ) : ∃ C, ∀ z, iteratedFDerivNorm j hyperbolicProductSeed z ≤ C := by
  obtain ⟨C, hC⟩ := exists_bound_norm_iteratedDeriv_tanh j
  have h1 : ContDiff ℝ ∞ (fun z : ℂ => Real.tanh (Complex.reCLM z) • diagonalFieldSecondFrame) :=
    (contDiff_tanh.comp Complex.reCLM.contDiff).smul contDiff_const
  have h3 : ContDiff ℝ ∞ (fun z : ℂ => Real.tanh (Complex.imCLM z) • diagonalFieldFourthFrame) :=
    (contDiff_tanh.comp Complex.imCLM.contDiff).smul contDiff_const
  have s1 := iteratedFDerivNorm_add_le (fun z : ℂ => Real.tanh (Complex.reCLM z) • diagonalFieldSecondFrame + Real.tanh (Complex.imCLM z) • diagonalFieldFourthFrame)
    (fun _ => basePointField) (h1.add h3) contDiff_const j
  have s2 := iteratedFDerivNorm_add_le (fun z : ℂ => Real.tanh (Complex.reCLM z) • diagonalFieldSecondFrame) (fun z : ℂ => Real.tanh (Complex.imCLM z) • diagonalFieldFourthFrame)
    h1 h3 j
  have s3 := iteratedFDerivNorm_comp_smul_le Real.tanh contDiff_tanh j C hC Complex.reCLM diagonalFieldSecondFrame
  have s4 := iteratedFDerivNorm_comp_smul_le Real.tanh contDiff_tanh j C hC Complex.imCLM diagonalFieldFourthFrame
  have s5 := iteratedFDerivNorm_const_le basePointField j
  rw [hyperbolicProductSeed_eq_tanh_smul_add]
  exact ⟨_, fun z => (s1 z).trans (add_le_add ((s2 z).trans (add_le_add (s3 z) (s4 z))) (s5 z))⟩

theorem sq_norm_basePointSpinor : ‖basePointSpinor‖ ^ 2 = 3 := (QuaternionicRepresentationFacts.firstRepBasePointMomentProperties 1 (Or.inl rfl)).1

section
variable [Fact FrameChangeActionProperties]

theorem negationLift_reflectionLift_spec : negationLift = rotationLift (-Real.pi) imaginaryUnitGauge ∧ bifundamentalDoubletFirstRep.positiveAction negationLift basePointSpinor = basePointSpinor ∧ bifundamentalDoubletFirstRep.positiveAction reflectionLift basePointSpinor = basePointSpinor ∧
    InfinitesimalGaugeAlgebra.adjointAction imaginaryUnitGauge diagonalBasisSum = -diagonalBasisSum ∧ (∀ y, InfinitesimalGaugeAlgebra.adjointAction imaginaryUnitGauge (torusVector y) = torusVector y) ∧
    (∀ y, InfinitesimalGaugeAlgebra.adjointAction reflectionLift.2.2 (torusVector y) = torusVector ![-y 0, -y 1, y 2, y 3]) ∧ InfinitesimalGaugeAlgebra.adjointAction reflectionLift.2.2 diagonalBasisSum = diagonalBasisSum := by
  obtain ⟨-, -, -, -, -, -, hzK, -, -, -, -, -, -, -, -, -, -, hPz, hPt, hAdS, hAdT, hAdTT, hAdTS, -⟩ :=
    (Fact.out : FrameChangeActionProperties)
  exact ⟨hzK, hPz, hPt, hAdS, hAdT, hAdTT, hAdTS⟩

theorem fieldSymmetryAction_rotationLift (α : ℝ) (h : GaugeAmbientAlgebra 2 2) (v : FieldSpace) : fieldSymmetryAction (rotationLift α h) v = mkField
    ![InfinitesimalGaugeAlgebra.adjointAction h (Real.cos α • v.fst 0 + Real.sin α • v.fst 2), InfinitesimalGaugeAlgebra.adjointAction h (v.fst 1),
      InfinitesimalGaugeAlgebra.adjointAction h (-Real.sin α • v.fst 0 + Real.cos α • v.fst 2), InfinitesimalGaugeAlgebra.adjointAction h (v.fst 3)]
    (bifundamentalDoubletFirstRep.positiveAction (rotationLift α h) v.snd) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hrot, -⟩ :=
    (Fact.out : FrameChangeActionProperties)
  obtain ⟨h0, h2, h1, h3⟩ := hrot α h v
  apply fieldSpace_ext
  · intro i; fin_cases i
    exacts [h0, h1, h2, h3]
  · rfl

theorem fieldSymmetryAction_reflectionLift (v : FieldSpace) : fieldSymmetryAction reflectionLift v =
    mkField (fun i => (![-1, -1, 1, 1] i : ℝ) • InfinitesimalGaugeAlgebra.adjointAction reflectionLift.2.2 (v.fst i)) (bifundamentalDoubletFirstRep.positiveAction reflectionLift v.snd) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, htau, -⟩ :=
    (Fact.out : FrameChangeActionProperties)
  apply fieldSpace_ext
  · intro i; exact htau v i
  · rfl

theorem hyperbolicProductSeed_eq_negationLift_neg (z : ℂ) : hyperbolicProductSeed z = fieldSymmetryAction negationLift (hyperbolicProductSeed (-z)) := by
  obtain ⟨hzK, hPz, -, hAdS, -⟩ := negationLift_reflectionLift_spec
  rw [hzK] at hPz ⊢
  rw [fieldSymmetryAction_rotationLift, hyperbolicProductSeed_eq_mkField, hyperbolicProductSeed_eq_mkField]
  apply fieldSpace_ext
  · intro i; fin_cases i <;> simp [Real.tanh_neg, hAdS, neg_div]
  · simp [hPz]

theorem hyperbolicProductSeed_eq_reflectionLift_negConj (z : ℂ) : hyperbolicProductSeed z = fieldSymmetryAction reflectionLift (hyperbolicProductSeed (negConj z)) := by
  obtain ⟨-, -, hPt, -, -, -, hAdTS⟩ := negationLift_reflectionLift_spec
  rw [fieldSymmetryAction_reflectionLift, hyperbolicProductSeed_eq_mkField, hyperbolicProductSeed_eq_mkField]
  apply fieldSpace_ext
  · intro i; fin_cases i <;> simp [Real.tanh_neg, hAdTS, neg_div, negConj]
  · simp [hPt]
end

end HyperbolicProductSeedField
end MonopoleEquations
