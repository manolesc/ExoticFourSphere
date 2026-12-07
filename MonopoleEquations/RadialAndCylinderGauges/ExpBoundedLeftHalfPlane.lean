import MonopoleEquations.RadialAndCylinderGauges.CylinderCoverGluing
import MonopoleEquations.RadialAndCylinderGauges.FrameChangeAction
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter Metric
noncomputable section
namespace MonopoleEquations
namespace BranchedFrameRegularity
open PlanarFieldEquations

section
variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
theorem expBoundedOnLeftHalfPlane_mono {a s₀ s₀' : ℝ} {C : ℕ → ℝ} {f : ℂ → A} (h : ExpBoundedOnLeftHalfPlane a s₀ C f) (hs : s₀' ≤ s₀) :
    ExpBoundedOnLeftHalfPlane a s₀' C f := fun j w hw => h j w (hw.trans hs)
end

section
variable [Fact LeftHalfPlaneExpBoundCalculus]
variable {A A' A'' : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup A'] [NormedSpace ℝ A'] [FiniteDimensional ℝ A']
  [NormedAddCommGroup A''] [NormedSpace ℝ A''] [FiniteDimensional ℝ A'']

theorem expBoundedOnLeftHalfPlane_bilinear {s₀ a a' : ℝ} {f : ℂ → A} {g : ℂ → A'} {C D : ℕ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (hCf : ExpBoundedOnLeftHalfPlane a s₀ C f) (hCg : ExpBoundedOnLeftHalfPlane a' s₀ D g) (L : A →L[ℝ] A' →L[ℝ] A'') :
    ∃ C', ExpBoundedOnLeftHalfPlane (a + a') s₀ C' fun w => L (f w) (g w) :=
  (((Fact.out : LeftHalfPlaneExpBoundCalculus) A A' A'' s₀ (s₀ + 1) (by linarith)).1 a a' f C hf.contDiffOn hCf).2.2.2.2.1 L g D
    hg.contDiffOn hCg

theorem expBoundedOnLeftHalfPlane_linear {s₀ a : ℝ} {f : ℂ → A} {C : ℕ → ℝ} (hf : ContDiff ℝ ∞ f) (hCf : ExpBoundedOnLeftHalfPlane a s₀ C f)
    (L : A →L[ℝ] A') : ∃ C', ExpBoundedOnLeftHalfPlane a s₀ C' fun w => L (f w) :=
  (((Fact.out : LeftHalfPlaneExpBoundCalculus) A A' A' s₀ (s₀ + 1) (by linarith)).1 a a f C hf.contDiffOn hCf).2.2.1 L

theorem expBoundedOnLeftHalfPlane_congr {s₀ s₁ a : ℝ} (hs : s₀ < s₁) {f g : ℂ → A} {C : ℕ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hCf : ExpBoundedOnLeftHalfPlane a s₀ C f) (hfg : ∀ w : ℂ, w.re < s₁ → f w = g w) : ExpBoundedOnLeftHalfPlane a s₀ C g :=
  (((Fact.out : LeftHalfPlaneExpBoundCalculus) A A A s₀ s₁ hs).1 a a f C hf.contDiffOn hCf).2.2.2.2.2.1 g fun w hw => hfg w hw

theorem expBoundedOnLeftHalfPlane_comp_mul {s₀ a : ℝ} {f : ℂ → A} {C : ℕ → ℝ} (hf : ContDiff ℝ ∞ f) (hCf : ExpBoundedOnLeftHalfPlane a s₀ C f)
    (b : ℝ) (hb : 0 < b) : ∃ C', ExpBoundedOnLeftHalfPlane (a * b) (s₀ / b) C' fun w => f (b * w) :=
  (((Fact.out : LeftHalfPlaneExpBoundCalculus) A A A s₀ (s₀ + 1) (by linarith)).1 a a f C hf.contDiffOn hCf).2.2.2.2.2.2 b hb

theorem expBoundedOnLeftHalfPlane_exp_mul_re (s₀ b : ℝ) : ∃ C, ExpBoundedOnLeftHalfPlane b s₀ C fun w : ℂ => Real.exp (b * w.re) :=
  ((Fact.out : LeftHalfPlaneExpBoundCalculus) ℝ ℝ ℝ s₀ (s₀ + 1) (by linarith)).2.1 b
theorem expBoundedOnLeftHalfPlane_torusExp_im (s₀ : ℝ) (y : Fin 4 → ℝ) : ∃ C, ExpBoundedOnLeftHalfPlane 0 s₀ C fun w : ℂ => torusExp y w.im :=
  ((Fact.out : LeftHalfPlaneExpBoundCalculus) ℝ ℝ ℝ s₀ (s₀ + 1) (by linarith)).2.2.1 y
theorem expBoundedOnLeftHalfPlane_fieldSymmetryAction_rotationLift (s₀ b : ℝ) (y : Fin 4 → ℝ) :
    ∃ C, ExpBoundedOnLeftHalfPlane 0 s₀ C (fun w : ℂ => fieldSymmetryAction (rotationLift (b * w.im) (torusExp y w.im))) :=
  ((Fact.out : LeftHalfPlaneExpBoundCalculus) ℝ ℝ ℝ s₀ (s₀ + 1) (by linarith)).2.2.2.1 b y
theorem expBoundedOnLeftHalfPlane_sin_mul_im (s₀ b : ℝ) : ∃ C, ExpBoundedOnLeftHalfPlane 0 s₀ C fun w : ℂ => Real.sin (b * w.im) :=
  let ⟨C, _, h⟩ := ((Fact.out : LeftHalfPlaneExpBoundCalculus) ℝ ℝ ℝ s₀ (s₀ + 1) (by linarith)).2.2.2.2 b; ⟨C, h⟩
theorem expBoundedOnLeftHalfPlane_cos_mul_im (s₀ b : ℝ) : ∃ C, ExpBoundedOnLeftHalfPlane 0 s₀ C fun w : ℂ => Real.cos (b * w.im) :=
  let ⟨C, h, _⟩ := ((Fact.out : LeftHalfPlaneExpBoundCalculus) ℝ ℝ ℝ s₀ (s₀ + 1) (by linarith)).2.2.2.2 b; ⟨C, h⟩
end

theorem torusVector_neg (y : Fin 4 → ℝ) : torusVector (-y) = -torusVector y := by
  simp only [torusVector, Pi.neg_apply, neg_smul]; abel

theorem adjointAction_torusExp_torusVector (y y' : Fin 4 → ℝ) (θ : ℝ) : InfinitesimalGaugeAlgebra.adjointAction (torusExp y' θ) (torusVector y) = torusVector y := by
  ext α
  rcases α with ⟨a, k⟩ | b
  · rw [InfinitesimalGaugeAlgebra.adjointAction_inl]
    fin_cases a <;> fin_cases k <;>
      simp [torusExp, quaternionExpJ, torusVector, InfinitesimalGaugeAlgebra.basisVector, EuclideanSpace.single_apply, Fin.sum_univ_three, conjImMatrix, imCoords, imaginaryUnits,
        Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]
    all_goals first | linear_combination (y 0) * Real.sin_sq_add_cos_sq (θ * y' 0) |
      linear_combination (y 1) * Real.sin_sq_add_cos_sq (θ * y' 1)
  · rw [InfinitesimalGaugeAlgebra.adjointAction_inr]; fin_cases b <;> simp [torusExp, torusVector, Complex.norm_exp]

def skewPartMulLeftRight : GaugeAmbientAlgebra 2 2 →L[ℝ] GaugeAmbientAlgebra 2 2 →L[ℝ] (GaugeAlgebra →L[ℝ] GaugeAlgebra) :=
  (ContinuousLinearMap.compL ℝ (GaugeAmbientAlgebra 2 2) (GaugeAmbientAlgebra 2 2 →L[ℝ] GaugeAmbientAlgebra 2 2) (GaugeAlgebra →L[ℝ] GaugeAlgebra)
    ((ContinuousLinearMap.compL ℝ GaugeAlgebra (GaugeAmbientAlgebra 2 2) GaugeAlgebra InfinitesimalGaugeAlgebra.ofGaugeAlgebra) ∘L
      (ContinuousLinearMap.compL ℝ GaugeAlgebra (GaugeAmbientAlgebra 2 2) (GaugeAmbientAlgebra 2 2)).flip InfinitesimalGaugeAlgebra.toGaugeAlgebra)) ∘L
    ContinuousLinearMap.mulLeftRight ℝ (GaugeAmbientAlgebra 2 2)

theorem skewPartMulLeftRight_star (g : GaugeAmbientAlgebra 2 2) : skewPartMulLeftRight g (star g) = InfinitesimalGaugeAlgebra.adjointAction g := rfl

def starCLM : GaugeAmbientAlgebra 2 2 →L[ℝ] GaugeAmbientAlgebra 2 2 := QuaternionStarNorm.starContinuousLinearMap
theorem starCLM_apply (g : GaugeAmbientAlgebra 2 2) : starCLM g = star g := rfl

def inrMatter : MatterSpace →L[ℝ] FieldSpace :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (CotangentTensor GaugeAlgebra) MatterSpace).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.inr ℝ (CotangentTensor GaugeAlgebra) MatterSpace
def matterBlock : (FieldSpace →L[ℝ] FieldSpace) →L[ℝ] (MatterSpace →L[ℝ] MatterSpace) :=
  ContinuousLinearMap.compL ℝ MatterSpace FieldSpace MatterSpace (orthogonalSumSnd (CotangentTensor GaugeAlgebra) MatterSpace) ∘L
    (ContinuousLinearMap.compL ℝ MatterSpace FieldSpace FieldSpace).flip inrMatter
theorem matterBlock_fieldSymmetryAction (k : SpinGaugeMonoid 2 2) : matterBlock (fieldSymmetryAction k) = bifundamentalDoubletFirstRep.positiveAction k := by
  ext1 v
  simp [matterBlock, inrMatter, SymmetryGroupAction.fieldSymmetryAction_snd]

theorem hasFDerivAt_torusExpIm (y : Fin 4 → ℝ) (w : ℂ) :
    HasFDerivAt (torusExpIm y) (((1 : ℝ →L[ℝ] ℝ).smulRight (InfinitesimalGaugeAlgebra.toGaugeAlgebra (torusVector y) * torusExpIm y w)).comp Complex.imCLM) w :=
  (SymmetryGroupAction.hasDerivAt_torusExp y w.im).hasFDerivAt.comp w Complex.imCLM.hasFDerivAt

theorem derivAlongReal_torusExpIm (y : Fin 4 → ℝ) (w : ℂ) : derivAlongReal (torusExpIm y) w = 0 := by
  simp [derivAlongReal, (hasFDerivAt_torusExpIm y w).fderiv]
theorem derivAlongImag_torusExpIm (y : Fin 4 → ℝ) (w : ℂ) : derivAlongImag (torusExpIm y) w = InfinitesimalGaugeAlgebra.toGaugeAlgebra (torusVector y) * torusExpIm y w := by
  simp [derivAlongImag, (hasFDerivAt_torusExpIm y w).fderiv]

end BranchedFrameRegularity
end MonopoleEquations
