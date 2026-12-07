import MonopoleEquations.WeightedAnalysis.BilinearSplittingTameBounds
open scoped Topology RealInnerProductSpace ContDiff
noncomputable section
namespace MonopoleEquations.BilinearCoefficientSplitting
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath FibreAlgebraLinearMaps

section
variable {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W']
  [InnerProductSpace ℝ W']
theorem orthogonalSum_ext {x y : OrthogonalSum W W'} (h1 : x.fst = y.fst) (h2 : x.snd = y.snd) : x = y :=
  WithLp.ofLp_injective _ (Prod.ext h1 h2)
@[simp] theorem orthogonalSum_add_fst (x y : OrthogonalSum W W') : (x + y).fst = x.fst + y.fst := rfl
@[simp] theorem orthogonalSum_add_snd (x y : OrthogonalSum W W') : (x + y).snd = x.snd + y.snd := rfl
@[simp] theorem orthogonalSum_smul_fst (c : ℝ) (x : OrthogonalSum W W') : (c • x).fst = c • x.fst := rfl
@[simp] theorem orthogonalSum_smul_snd (c : ℝ) (x : OrthogonalSum W W') : (c • x).snd = c • x.snd := rfl
@[simp] theorem orthogonalSum_toLp_fst (a : W) (b : W') : (WithLp.toLp 2 (a, b) : OrthogonalSum W W').fst = a := rfl
@[simp] theorem orthogonalSum_toLp_snd (a : W) (b : W') : (WithLp.toLp 2 (a, b) : OrthogonalSum W W').snd = b := rfl
end

@[simp] theorem mkField_fst_apply (a : Fin 4 → GaugeAlgebra) (φ : MatterSpace) (i : Fin 4) : (mkField a φ).fst i = a i := rfl
@[simp] theorem mkField_snd (a : Fin 4 → GaugeAlgebra) (φ : MatterSpace) : (mkField a φ).snd = φ := rfl

def rightActionCoefficient (D : CouplingPath) : ModelFibreAlgebra →L[ℝ] FieldSpace →L[ℝ] FibreTensorSpace :=
  continuousBilinearMapOfBilinear (fun w u => (WithLp.toLp 2 (WithLp.toLp 2 (fun i => mulBilinearMap w (ofInfinitesimalGaugeAlgebraCLM bifundamentalDoubletFirstRep (InfinitesimalGaugeAlgebra.couplingScale D.sqrtTwiceCoupling (u.fst i)))),
      -(positiveSpinorEnd w u.snd)) : FibreTensorSpace))
    (by intro x x' y; refine orthogonalSum_ext (PiLp.ext fun i => ?_) ?_ <;> simp [map_add] <;> abel)
    (by intro c x y; refine orthogonalSum_ext (PiLp.ext fun i => ?_) ?_ <;> simp [map_smul])
    (by intro x y y'; refine orthogonalSum_ext (PiLp.ext fun i => ?_) ?_ <;> simp [map_add] <;> abel)
    (by intro c x y; refine orthogonalSum_ext (PiLp.ext fun i => ?_) ?_ <;> simp [map_smul])

def leftActionCoefficient (D : CouplingPath) : ModelFibreAlgebra →L[ℝ] FieldSpace →L[ℝ] FibreTensorSpace :=
  continuousBilinearMapOfBilinear (fun w u => (WithLp.toLp 2 (WithLp.toLp 2 (fun i => mulBilinearMap (ofInfinitesimalGaugeAlgebraCLM bifundamentalDoubletFirstRep (InfinitesimalGaugeAlgebra.couplingScale D.sqrtTwiceCoupling (u.fst i))) w),
      (0 : MatterSpace)) : FibreTensorSpace))
    (by intro x x' y; refine orthogonalSum_ext (PiLp.ext fun i => ?_) ?_ <;> simp [map_add])
    (by intro c x y; refine orthogonalSum_ext (PiLp.ext fun i => ?_) ?_ <;> simp [map_smul])
    (by intro x y y'; refine orthogonalSum_ext (PiLp.ext fun i => ?_) ?_ <;> simp [map_add])
    (by intro c x y; refine orthogonalSum_ext (PiLp.ext fun i => ?_) ?_ <;> simp [map_smul])

def leftActionMatterPart : FieldSpace →L[ℝ] FibreTensorSpace :=
  continuousLinearMapOfLinear (fun u => (WithLp.toLp 2 (WithLp.toLp 2 (fun _ : Fin 4 => (0 : ModelFibreAlgebra)), -u.snd) : FibreTensorSpace))
    (by intro x y; refine orthogonalSum_ext (PiLp.ext fun i => ?_) ?_ <;> simp <;> abel)
    (by intro c x; refine orthogonalSum_ext (PiLp.ext fun i => ?_) ?_ <;> simp)

def mulStarCoefficient (D : CouplingPath) : ModelFibreAlgebra →L[ℝ] FibreTensorSpace →L[ℝ] FieldSpace :=
  continuousBilinearMapOfBilinear (fun w τ => mkField (fun i => -InfinitesimalGaugeAlgebra.couplingScale D.invSqrtTwiceCoupling (InfinitesimalGaugeAlgebra.ofGaugeAlgebra (algebraComponent (τ.fst i) * algebraStarCLM (algebraComponent w)))) 0)
    (by intro x x' y; refine orthogonalSum_ext (PiLp.ext fun i => ?_) ?_ <;> simp [map_add, mul_add] <;> abel)
    (by intro c x y; refine orthogonalSum_ext (PiLp.ext fun i => ?_) ?_ <;> simp [map_smul])
    (by intro x y y'; refine orthogonalSum_ext (PiLp.ext fun i => ?_) ?_ <;> simp [map_add, add_mul] <;> abel)
    (by intro c x y; refine orthogonalSum_ext (PiLp.ext fun i => ?_) ?_ <;> simp [map_smul])

def mulStarMatterPart : FibreTensorSpace →L[ℝ] FieldSpace :=
  continuousLinearMapOfLinear (fun τ => mkField 0 τ.snd)
    (by intro x y; refine orthogonalSum_ext (PiLp.ext fun i => ?_) ?_ <;> simp)
    (by intro c x; refine orthogonalSum_ext (PiLp.ext fun i => ?_) ?_ <;> simp)

theorem toLp_eq_rightActionCoefficient (D : CouplingPath) (w : ModelFibreAlgebra) (u : FieldSpace) :
    (WithLp.toLp 2 (WithLp.toLp 2 fun i => w.mul (bifundamentalDoubletFirstRep.infinitesimalToFibreAlgebra (InfinitesimalGaugeAlgebra.couplingScale D.sqrtTwiceCoupling (u.fst i))), -w.positivePart u.snd) : FibreTensorSpace) =
      rightActionCoefficient D w u := rfl

theorem toLp_eq_leftActionCoefficient_add_smul (D : CouplingPath) (w : ModelFibreAlgebra) (u : FieldSpace) (c : ℝ) :
    (WithLp.toLp 2 (WithLp.toLp 2 fun i => (bifundamentalDoubletFirstRep.infinitesimalToFibreAlgebra (InfinitesimalGaugeAlgebra.couplingScale D.sqrtTwiceCoupling (u.fst i))).mul w, -(c • u.snd)) : FibreTensorSpace) =
      leftActionCoefficient D w u + c • leftActionMatterPart u := by
  refine orthogonalSum_ext (PiLp.ext fun i => ?_) ?_ <;> simp [leftActionCoefficient, leftActionMatterPart, mulBilinearMap_apply, ofInfinitesimalGaugeAlgebraCLM_apply]

theorem mkField_eq_mulStarCoefficient_add_smul (D : CouplingPath) (τ : FibreTensorSpace) (w : ModelFibreAlgebra) (c : ℝ) :
    mkField (fun i => -InfinitesimalGaugeAlgebra.couplingScale D.invSqrtTwiceCoupling (InfinitesimalGaugeAlgebra.ofGaugeAlgebra ((τ.fst i).gaugePart * star w.gaugePart))) (c • τ.snd) = mulStarCoefficient D w τ + c • mulStarMatterPart τ := by
  refine orthogonalSum_ext (PiLp.ext fun i => ?_) ?_ <;> simp [mulStarCoefficient, mulStarMatterPart, algebraComponent_apply, algebraStarCLM]

end MonopoleEquations.BilinearCoefficientSplitting

namespace MonopoleEquations
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath FibreAlgebraLinearMaps BilinearCoefficientSplitting

theorem actionOperationsBounded [Fact StandardScaleOperatorBounds] [Fact StandardScaleBilinearBounds] [Fact ScaledDerivBoundedCalculus] [Fact TipParallelSectionProperties] [Fact WeightProperties] [Fact ProdScaleLaws]
    [Fact InnerProductSpaceScaleLaws] : ActionOperationsBounded := by
  intro D hD 𝒮 hM
  obtain ⟨s, hs, hσA⟩ := hM.exists_algebraScale_eq_prod
  have hP := ((Fact.out : ProdScaleLaws) (OrthogonalSum ℝ D.fibreAlgebraLimitSubspace) (InnerProductScale.ofInnerProductSpace _) (rapidEquivariantSubmodule fibreNegationSymmetry) s).2.2.2.2
  rw [hσA]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := isTameBilinear_comp_inl_and_comp_inr hD s hs 𝒮.configScale hM.configScale_isStandard 𝒮.configScale hM.configScale_isStandard 𝒮.configAction actOnConfigBilinear 0
      (fun g u z hz => by simp [hM.configAction_apply g u z hz, actOnConfigBilinear_apply])
    exact ((hP (rapidEquivariantSubmodule fieldNegationSymmetry) 𝒮.configScale 0 0).2.2.2 (rapidEquivariantSubmodule fieldNegationSymmetry) 𝒮.configScale).1 _ h1 h2
  · obtain ⟨h1, h2⟩ := isTameBilinear_comp_inl_and_comp_inr hD s hs 𝒮.equationScale hM.equationScale_isStandard 𝒮.equationScale hM.equationScale_isStandard 𝒮.equationAction actOnEquationBilinear 0
      (fun g u z hz => by simp [hM.equationAction_apply g u z hz, actOnEquationBilinear_apply])
    exact ((hP (rapidEquivariantSubmodule equationNegationSymmetry) 𝒮.equationScale 0 0).2.2.2 (rapidEquivariantSubmodule equationNegationSymmetry) 𝒮.equationScale).1 _ h1 h2
  · obtain ⟨h1, h2⟩ := isTameBilinear_comp_inl_and_comp_inr hD s hs 𝒮.sliceScale hM.sliceScale_isStandard 𝒮.sliceScale hM.sliceScale_isStandard 𝒮.gaugeFixingAction adjointEnd 0
      (fun g u z hz => by simp [hM.sliceAction_apply g u z hz, adjointEnd_apply])
    exact ((hP (rapidEquivariantSubmodule gaugeNegationSymmetry) 𝒮.sliceScale 0 0).2.2.2 (rapidEquivariantSubmodule gaugeNegationSymmetry) 𝒮.sliceScale).1 _ h1 h2
  · obtain ⟨h1, h2⟩ := isTameBilinear_comp_inl_and_comp_inr hD s hs 𝒮.formScale hM.formScale_isStandard 𝒮.configScale hM.configScale_isStandard 𝒮.inhomogeneousTerm.flip (mulStarCoefficient D) mulStarMatterPart
      (fun g τ z hz => by rw [LinearMap.flip_apply, hM.formMap_apply τ g z hz]; exact mkField_eq_mulStarCoefficient_add_smul D _ _ _)
    exact ((hP (rapidEquivariantSubmodule fibreTensorNegationSymmetry) 𝒮.formScale 0 0).2.2.2 (rapidEquivariantSubmodule fieldNegationSymmetry) 𝒮.configScale).2.1 _ h1 h2
  · obtain ⟨h1, h2⟩ := isTameBilinear_comp_inl_and_comp_inr hD s hs 𝒮.configScale hM.configScale_isStandard 𝒮.formScale hM.formScale_isStandard 𝒮.configRightMul (rightActionCoefficient D) 0
      (fun g u z hz => by rw [hM.rightMul_apply g u z hz, toLp_eq_rightActionCoefficient]; simp)
    exact ((hP (rapidEquivariantSubmodule fieldNegationSymmetry) 𝒮.configScale 0 0).2.2.2 (rapidEquivariantSubmodule fibreTensorNegationSymmetry) 𝒮.formScale).1 _ h1 h2
  · obtain ⟨h1, h2⟩ := isTameBilinear_comp_inl_and_comp_inr hD s hs 𝒮.configScale hM.configScale_isStandard 𝒮.formScale hM.formScale_isStandard 𝒮.configLeftMul.flip (leftActionCoefficient D) leftActionMatterPart
      (fun g u z hz => by rw [LinearMap.flip_apply, hM.leftMul_apply u g z hz]; exact toLp_eq_leftActionCoefficient_add_smul D _ _ _)
    exact ((hP (rapidEquivariantSubmodule fieldNegationSymmetry) 𝒮.configScale 0 0).2.2.2 (rapidEquivariantSubmodule fibreTensorNegationSymmetry) 𝒮.formScale).2.1 _ h1 h2

instance instFactActionOperationsBounded
    [Fact StandardScaleOperatorBounds] [Fact StandardScaleBilinearBounds] [Fact ScaledDerivBoundedCalculus] [Fact TipParallelSectionProperties] [Fact WeightProperties] [Fact ProdScaleLaws] [Fact InnerProductSpaceScaleLaws] :
    Fact ActionOperationsBounded := ⟨actionOperationsBounded⟩

end MonopoleEquations
