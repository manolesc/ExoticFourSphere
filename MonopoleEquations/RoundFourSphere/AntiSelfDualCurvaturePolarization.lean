import MonopoleEquations.RoundFourSphere.CompletionTopologyCompatibility
import MonopoleEquations.ConnectionsAndCurvature.CovariantDerivativeCongr
open scoped ContDiff Topology RealInnerProductSpace Quaternion Manifold
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace AntiSelfDualCurvatureExpansion
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def bracketMatrix (r s : ℕ) (a b : CotangentTensor (InfinitesimalGaugeAlgebra r s)) : CotangentTensor (CotangentTensor (InfinitesimalGaugeAlgebra r s)) :=
  WithLp.toLp 2 fun i => WithLp.toLp 2 fun j => InfinitesimalGaugeAlgebra.bracket (a i) (b j)
theorem bracketMatrix_add_left (a a' b : CotangentTensor (InfinitesimalGaugeAlgebra r s)) : bracketMatrix r s (a + a') b = bracketMatrix r s a b + bracketMatrix r s a' b := by
  ext i j; simp [bracketMatrix]
theorem bracketMatrix_add_right (a b b' : CotangentTensor (InfinitesimalGaugeAlgebra r s)) : bracketMatrix r s a (b + b') = bracketMatrix r s a b + bracketMatrix r s a b' := by
  ext i j; simp [bracketMatrix]
theorem bracketMatrix_smul_left (c : ℝ) (a b : CotangentTensor (InfinitesimalGaugeAlgebra r s)) : bracketMatrix r s (c • a) b = c • bracketMatrix r s a b := by
  ext i j; simp [bracketMatrix]
theorem bracketMatrix_smul_right (c : ℝ) (a b : CotangentTensor (InfinitesimalGaugeAlgebra r s)) : bracketMatrix r s a (c • b) = c • bracketMatrix r s a b := by
  ext i j; simp [bracketMatrix]
theorem bracketMatrix_sub_left (a a' b : CotangentTensor (InfinitesimalGaugeAlgebra r s)) : bracketMatrix r s (a - a') b = bracketMatrix r s a b - bracketMatrix r s a' b := by
  ext i j; simp [bracketMatrix]
theorem bracketMatrix_sub_right (a b b' : CotangentTensor (InfinitesimalGaugeAlgebra r s)) : bracketMatrix r s a (b - b') = bracketMatrix r s a b - bracketMatrix r s a b' := by
  ext i j; simp [bracketMatrix]
theorem bracketMatrix_neg_neg (a : CotangentTensor (InfinitesimalGaugeAlgebra r s)) : bracketMatrix r s (-a) (-a) = bracketMatrix r s a a := by
  ext i j; simp [bracketMatrix]

section
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
def toContinuousBilinearMap (f : E → F → G) (h1 : ∀ x x' y, f (x + x') y = f x y + f x' y)
    (h2 : ∀ (c : ℝ) x y, f (c • x) y = c • f x y) (h3 : ∀ x y y', f x (y + y') = f x y + f x y')
    (h4 : ∀ (c : ℝ) x y, f x (c • y) = c • f x y) : E →L[ℝ] F →L[ℝ] G :=
  (LinearMap.mk₂ ℝ f h1 h2 h3 h4).toContinuousBilinearMap
@[simp] theorem toContinuousBilinearMap_apply (f : E → F → G) (h1 h2 h3 h4) (x : E) (y : F) :
    toContinuousBilinearMap f h1 h2 h3 h4 x y = f x y := rfl
end

def antiSelfDualCovariantDeriv (e : Frame) (A : GaugePotential r s) (f : RealFourSpace → CotangentTensor (InfinitesimalGaugeAlgebra r s)) (x : RealFourSpace) : SelfDualTensor (InfinitesimalGaugeAlgebra r s) :=
  antiSelfDualComponents _ (antisymmetrize _ (covariantDeriv e ((adjointConnection A).cotangentTensor e) f x))

section
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {e : Frame} {Γ : Connection W}
  {f g : RealFourSpace → W} {x : RealFourSpace}
theorem covariantDeriv_add (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    covariantDeriv e Γ (fun y => f y + g y) x = covariantDeriv e Γ f x + covariantDeriv e Γ g x :=
  PiLp.ext fun i => by simpa [covariantDeriv] using covariantDerivAlong_add hf hg i
theorem covariantDeriv_neg : covariantDeriv e Γ (fun y => -f y) x = -covariantDeriv e Γ f x :=
  PiLp.ext fun i => by simpa [covariantDeriv] using covariantDerivAlong_neg (e := e) (Γ := Γ) (u := f) (x := x) i
theorem covariantDeriv_smul (c : ℝ) : covariantDeriv e Γ (fun y => c • f y) x = c • covariantDeriv e Γ f x :=
  PiLp.ext fun i => by simpa [covariantDeriv] using covariantDerivAlong_const_smul (e := e) (Γ := Γ) (u := f) (x := x) c i
end

variable {e : Frame} {A : GaugePotential r s} {f g : RealFourSpace → CotangentTensor (InfinitesimalGaugeAlgebra r s)} {x : RealFourSpace}
theorem antiSelfDualCovariantDeriv_add (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    antiSelfDualCovariantDeriv e A (fun y => f y + g y) x = antiSelfDualCovariantDeriv e A f x + antiSelfDualCovariantDeriv e A g x := by
  simp only [antiSelfDualCovariantDeriv, covariantDeriv_add hf hg, map_add]
theorem antiSelfDualCovariantDeriv_neg : antiSelfDualCovariantDeriv e A (fun y => -f y) x = -antiSelfDualCovariantDeriv e A f x := by
  simp only [antiSelfDualCovariantDeriv, covariantDeriv_neg, map_neg]
theorem antiSelfDualCovariantDeriv_smul (c : ℝ) : antiSelfDualCovariantDeriv e A (fun y => c • f y) x = c • antiSelfDualCovariantDeriv e A f x := by
  simp only [antiSelfDualCovariantDeriv, covariantDeriv_smul, map_smul]

theorem fieldStrength_add [Fact FieldStrengthIdentities] (hA : DifferentiableAt ℝ A x) (hf : DifferentiableAt ℝ f x) :
    fieldStrength e (fun y => A y + f y) x =
      fieldStrength e A x + antisymmetrize _ (covariantDeriv e ((adjointConnection A).cotangentTensor e) f x) + bracketMatrix r s (f x) (f x) := by
  refine PiLp.ext fun i => PiLp.ext fun j => ?_
  have h := (Fact.out : FieldStrengthIdentities).fieldStrength_add (e := e) hA hf i j
  rw [show (A + f) = fun y => A y + f y from rfl] at h
  simp only [bracketMatrix]
  simpa using h

theorem antiSelfDualFieldStrength_add [Fact FieldStrengthIdentities] (hA : DifferentiableAt ℝ A x) (hf : DifferentiableAt ℝ f x) :
    antiSelfDualFieldStrength e (fun y => A y + f y) x = antiSelfDualFieldStrength e A x + antiSelfDualCovariantDeriv e A f x + antiSelfDualComponents _ (bracketMatrix r s (f x) (f x)) := by
  simp only [antiSelfDualFieldStrength, antiSelfDualCovariantDeriv, fieldStrength_add hA hf, map_add]

theorem antiSelfDualFieldStrength_polarization_linear [Fact FieldStrengthIdentities] (hA : DifferentiableAt ℝ A x) (hf : DifferentiableAt ℝ f x) :
    (1 / 2 : ℝ) • (antiSelfDualFieldStrength e (fun y => A y + f y) x - antiSelfDualFieldStrength e (fun y => A y + -f y) x) = antiSelfDualCovariantDeriv e A f x := by
  have h2 : antiSelfDualFieldStrength e (fun y => A y + -f y) x =
      antiSelfDualFieldStrength e A x + antiSelfDualCovariantDeriv e A (fun y => -f y) x + antiSelfDualComponents _ (bracketMatrix r s (-f x) (-f x)) := antiSelfDualFieldStrength_add hA hf.neg
  rw [antiSelfDualFieldStrength_add hA hf, h2, antiSelfDualCovariantDeriv_neg, bracketMatrix_neg_neg]
  module

theorem antiSelfDualFieldStrength_polarization_quadratic [Fact FieldStrengthIdentities] (hA : DifferentiableAt ℝ A x) (hf : DifferentiableAt ℝ f x) :
    antiSelfDualFieldStrength e (fun y => A y + f y) x - antiSelfDualFieldStrength e A x -
      (1 / 2 : ℝ) • (antiSelfDualFieldStrength e (fun y => A y + f y) x - antiSelfDualFieldStrength e (fun y => A y + -f y) x) =
      antiSelfDualComponents _ (bracketMatrix r s (f x) (f x)) := by
  rw [antiSelfDualFieldStrength_polarization_linear hA hf, antiSelfDualFieldStrength_add hA hf]
  abel

def symmetrizedBracket (r s : ℕ) (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] (p q : ConfigurationFibre r s V) :
    SelfDualTensor (InfinitesimalGaugeAlgebra r s) := (1 / 2 : ℝ) • antiSelfDualComponents _ (bracketMatrix r s p.fst q.fst + bracketMatrix r s q.fst p.fst)

def symmetrizedBracketCLM (r s : ℕ) (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    ConfigurationFibre r s V →L[ℝ] ConfigurationFibre r s V →L[ℝ] SelfDualTensor (InfinitesimalGaugeAlgebra r s) :=
  toContinuousBilinearMap (symmetrizedBracket r s V)
    (fun x x' y => by simp only [symmetrizedBracket, WithLp.add_fst, bracketMatrix_add_left, bracketMatrix_add_right, map_add]; module)
    (fun c x y => by simp only [symmetrizedBracket, WithLp.smul_fst, bracketMatrix_smul_left, bracketMatrix_smul_right, map_add, map_smul]; module)
    (fun x y y' => by simp only [symmetrizedBracket, WithLp.add_fst, bracketMatrix_add_left, bracketMatrix_add_right, map_add]; module)
    (fun c x y => by simp only [symmetrizedBracket, WithLp.smul_fst, bracketMatrix_smul_left, bracketMatrix_smul_right, map_add, map_smul]; module)

theorem symmetrizedBracketCLM_apply [FiniteDimensional ℝ V] (p q : ConfigurationFibre r s V) :
    symmetrizedBracketCLM r s V p q = (1 / 2 : ℝ) • antiSelfDualComponents _ (bracketMatrix r s p.fst q.fst + bracketMatrix r s q.fst p.fst) := rfl

theorem quarter_smul_sub_eq_symmetrizedBracketCLM [FiniteDimensional ℝ V] (p q : ConfigurationFibre r s V) :
    (1 / 4 : ℝ) • (antiSelfDualComponents _ (bracketMatrix r s (p + q).fst (p + q).fst) - antiSelfDualComponents _ (bracketMatrix r s (p - q).fst (p - q).fst)) =
      symmetrizedBracketCLM r s V p q := by
  rw [symmetrizedBracketCLM_apply]
  simp only [WithLp.add_fst, WithLp.sub_fst, bracketMatrix_add_left, bracketMatrix_add_right, bracketMatrix_sub_left, bracketMatrix_sub_right,
    map_add, map_sub]
  module

theorem symmetrizedBracketCLM_self [FiniteDimensional ℝ V] (p : ConfigurationFibre r s V) : symmetrizedBracketCLM r s V p p = antiSelfDualComponents _ (bracketMatrix r s p.fst p.fst) := by
  rw [symmetrizedBracketCLM_apply, map_add]
  module

def antiSelfDualDerivFirstOrderCoeff (r s : ℕ) (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] (e : Frame) (x : RealFourSpace) :
    (RealFourSpace →L[ℝ] ConfigurationFibre r s V) →L[ℝ] SelfDualTensor (InfinitesimalGaugeAlgebra r s) :=
  (antiSelfDualComponents _ ∘L antisymmetrize _) ∘L piLpCLM fun i => orthogonalSumFst _ V ∘L ContinuousLinearMap.apply ℝ (ConfigurationFibre r s V) (e.basisVector i x)
def antiSelfDualDerivZeroOrderCoeff (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] (e : Frame) (A : GaugePotential r s) (x : RealFourSpace) :
    ConfigurationFibre r s V →L[ℝ] SelfDualTensor (InfinitesimalGaugeAlgebra r s) :=
  (antiSelfDualComponents _ ∘L antisymmetrize _) ∘L piLpCLM fun i => (adjointConnection A).cotangentTensor e x i ∘L orthogonalSumFst _ V

theorem antiSelfDualCovariantDeriv_orthogonalSumFst {w : RealFourSpace → ConfigurationFibre r s V} (hw : DifferentiableAt ℝ w x) :
    antiSelfDualCovariantDeriv e A (fun y => orthogonalSumFst (CotangentTensor (InfinitesimalGaugeAlgebra r s)) V (w y)) x = antiSelfDualDerivFirstOrderCoeff r s V e x (fderiv ℝ w x) + antiSelfDualDerivZeroOrderCoeff V e A x (w x) := by
  have hd' : HasFDerivAt (fun y => orthogonalSumFst (CotangentTensor (InfinitesimalGaugeAlgebra r s)) V (w y)) (orthogonalSumFst (CotangentTensor (InfinitesimalGaugeAlgebra r s)) V ∘L fderiv ℝ w x) x :=
    (orthogonalSumFst (CotangentTensor (InfinitesimalGaugeAlgebra r s)) V).hasFDerivAt.comp x hw.hasFDerivAt
  have : ContinuousSMul ℝ (CotangentTensor (InfinitesimalGaugeAlgebra r s)) := inferInstance
  have : ContinuousAdd (CotangentTensor (InfinitesimalGaugeAlgebra r s)) := inferInstance
  have : T2Space (CotangentTensor (InfinitesimalGaugeAlgebra r s)) := inferInstance
  have hd := hd'.fderiv
  have hc : covariantDeriv e ((adjointConnection A).cotangentTensor e) (fun y => orthogonalSumFst (CotangentTensor (InfinitesimalGaugeAlgebra r s)) V (w y)) x =
      piLpCLM (fun i => orthogonalSumFst (CotangentTensor (InfinitesimalGaugeAlgebra r s)) V ∘L ContinuousLinearMap.apply ℝ (ConfigurationFibre r s V) (e.basisVector i x))
        (fderiv ℝ w x) + piLpCLM (fun i => (adjointConnection A).cotangentTensor e x i ∘L orthogonalSumFst (CotangentTensor (InfinitesimalGaugeAlgebra r s)) V) (w x) := by
    refine PiLp.ext fun i => ?_
    simp only [covariantDeriv, covariantDerivAlong, Frame.directionalDeriv, hd, PiLp.add_apply, piLpCLM_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.apply_apply, PiLp.toLp_apply]
  unfold antiSelfDualCovariantDeriv antiSelfDualDerivFirstOrderCoeff antiSelfDualDerivZeroOrderCoeff
  rw [hc]
  simp only [ContinuousLinearMap.comp_apply, map_add]

theorem contDiffOn_adjointConnection {U : Set RealFourSpace} (hA : ContDiffOn ℝ ∞ A U) : ContDiffOn ℝ ∞ (adjointConnection A) U := by
  refine contDiffOn_pi.2 fun i => ?_
  exact InfinitesimalGaugeAlgebra.bracket.contDiff.comp_contDiffOn ((contDiffOn_piLp_iff.1 hA) i)

theorem contDiffOn_antiSelfDualDerivFirstOrderCoeff {U : Set RealFourSpace} (he : e.IsSmoothOn U) : ContDiffOn ℝ ∞ (antiSelfDualDerivFirstOrderCoeff r s V e) U :=
  contDiffOn_const.clm_comp (contDiffOn_piLpCLM fun i => contDiffOn_const.clm_comp
    ((ContinuousLinearMap.apply ℝ (ConfigurationFibre r s V)).contDiff.comp_contDiffOn (he.contDiffOn_basisVector i)))

theorem contDiffOn_antiSelfDualDerivZeroOrderCoeff {U : Set RealFourSpace} (he : e.IsSmoothOn U) (hA : ContDiffOn ℝ ∞ A U) :
    ContDiffOn ℝ ∞ (antiSelfDualDerivZeroOrderCoeff V e A) U :=
  contDiffOn_const.clm_comp (contDiffOn_piLpCLM fun i =>
    (contDiffOn_coeff (contDiffOn_cotangentTensor he (contDiffOn_adjointConnection hA)) i).clm_comp contDiffOn_const)

end AntiSelfDualCurvatureExpansion
end MonopoleEquations
