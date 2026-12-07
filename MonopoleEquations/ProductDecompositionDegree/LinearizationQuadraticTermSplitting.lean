import MonopoleEquations.ProductDecompositionDegree.DivergencePart
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace GaugeFixingSplitting

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X}
  {W0 : Type} [NormedAddCommGroup W0] [InnerProductSpace ℝ W0]

theorem isOpen_chartTarget (a : Fin 𝒜.numCharts) : IsOpen (𝒜.chartTarget a) := (𝒜.chart a).open_target

theorem smoothSections_ext {κ : TransitionCocycle 𝒜 W0} (u v : κ.smoothSections) (h : 𝒜.EqOnTargets u.1 v.1) : u = v := by
  refine Subtype.ext (funext fun a => funext fun x => ?_)
  by_cases hx : x ∈ 𝒜.chartTarget a
  · exact h a hx
  · rw [u.2.2 a x hx, v.2.2 a x hx]

theorem differentiableAt_smoothSections {κ : TransitionCocycle 𝒜 W0} (u : κ.smoothSections) {a : Fin 𝒜.numCharts} {x : RealFourSpace} (hx : x ∈ 𝒜.chartTarget a) :
    DifferentiableAt ℝ (u.1 a) x :=
  ((u.2.1.1 a).contDiffAt ((isOpen_chartTarget a).mem_nhds hx)).differentiableAt (by simp)
end

section
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
theorem fst_fst_deformationOperator_eq (P : QuaternionicRepresentation r s V) (c : GaugeFactor r s → ℝ) (e : Frame) (A : GaugePotential r s) (u : RealFourSpace → ConfigurationFibre r s V)
    (x : RealFourSpace) : (P.deformationOperator c e A 0 u x).fst.fst = (codiffSelfDualOperator e (adjointConnection A) (fun y => (u y).fst) x).fst := by
  simp [QuaternionicRepresentation.deformationOperator, QuaternionicRepresentation.zerothOrderDeformation, QuaternionicRepresentation.infinitesimalActionDual]
  rfl
end

section
variable {r s s₁ : ℕ} {V V₁ W : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup V₁] [InnerProductSpace ℝ V₁] [FiniteDimensional ℝ V₁]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [MeasurableSpace X] {𝒜 : FiniteAtlas X}
  {S : CoupledTheoryData r s s₁ V V₁ W 𝒜}

theorem restrict_linearization_eq_reduced (hS : S.IsAdmissible) (hbr : ∀ ξ η : InfinitesimalGaugeAlgebra r s, InfinitesimalGaugeAlgebra.restrict S.factorMap (InfinitesimalGaugeAlgebra.bracket ξ η) = InfinitesimalGaugeAlgebra.bracket (InfinitesimalGaugeAlgebra.restrict S.factorMap ξ) (InfinitesimalGaugeAlgebra.restrict S.factorMap η))
    (V' : S.bundle.configCocycle.smoothSections) (V₁ : S.reducedBundle.configCocycle.smoothSections)
    (hV : ∀ a, ∀ x ∈ 𝒜.chartTarget a, V₁.1 a x = orthogonalSumMap (oneFormMap (InfinitesimalGaugeAlgebra.restrict S.factorMap)) S.reducedProjection (V'.1 a x))
    (a : Fin 𝒜.numCharts) (x : RealFourSpace) (hx : x ∈ 𝒜.chartTarget a) :
    InfinitesimalGaugeAlgebra.restrict S.factorMap ((S.realization.scaledSystem.sliceBaseOperator S.time V').1 a x) = (S.reducedRealization.scaledSystem.sliceBaseOperator S.reducedTime V₁).1 a x := by
  rw [S.realization.isGeometric.sliceBaseOperator_apply S.time V' a x hx, S.reducedRealization.isGeometric.sliceBaseOperator_apply S.reducedTime V₁ a x hx]
  unfold DeformationPath.deformationOperator
  rw [fst_fst_deformationOperator_eq, fst_fst_deformationOperator_eq]
  have he : (S.path.metric S.time).frame a =ᶠ[𝓝 x] (S.reducedPath.metric S.reducedTime).frame a :=
    ((hS.frame_eqOnTargets.1 a).symm).eventuallyEq_of_mem ((isOpen_chartTarget a).mem_nhds hx)
  refine (divergencePart_map_of_eventuallyEq he (InfinitesimalGaugeAlgebra.restrict S.factorMap) _ _ (fun i w => ?_) ?_ ?_).symm
  · have h1 := congrArg (fun p => p i) ((hS.restrict_referencePotential_eq_reduced a x hx).1)
    simp only [GaugePotential.restrict, cotangentTensorMap_one_apply] at h1
    simp only [adjointConnection, hbr, h1]
  · have hd := (WithLp.fstL 2 ℝ (CotangentTensor (InfinitesimalGaugeAlgebra r s)) V).differentiableAt.comp x (differentiableAt_smoothSections V' hx)
    exact hd
  · filter_upwards [(isOpen_chartTarget a).mem_nhds hx] with y hy
    rw [hV a y hy]; rfl

theorem coComponent_linearization_eq_divergence (hco : ∀ ξ η : InfinitesimalGaugeAlgebra r s, InfinitesimalGaugeAlgebra.circleFactorCoord S.circleFactor (InfinitesimalGaugeAlgebra.bracket ξ η) = 0)
    (V' : S.bundle.configCocycle.smoothSections) (Vb : S.oneFormCocycle.smoothSections)
    (hV : ∀ a, ∀ x ∈ 𝒜.chartTarget a, Vb.1 a x = oneFormMap (InfinitesimalGaugeAlgebra.circleFactorCoord S.circleFactor) (V'.1 a x).fst)
    (a : Fin 𝒜.numCharts) (x : RealFourSpace) (hx : x ∈ 𝒜.chartTarget a) :
    InfinitesimalGaugeAlgebra.circleFactorCoord S.circleFactor ((S.realization.scaledSystem.sliceBaseOperator S.time V').1 a x) = (codiffSelfDualOperator (S.metric.frame a) (0 : Connection ℝ) (Vb.1 a) x).fst := by
  rw [S.realization.isGeometric.sliceBaseOperator_apply S.time V' a x hx]
  unfold DeformationPath.deformationOperator
  rw [fst_fst_deformationOperator_eq]
  refine (divergencePart_map_of_eventuallyEq EventuallyEq.rfl (InfinitesimalGaugeAlgebra.circleFactorCoord S.circleFactor) _ _ (fun i w => ?_) ?_ ?_).symm
  · simp [adjointConnection, hco]
  · have hd := (WithLp.fstL 2 ℝ (CotangentTensor (InfinitesimalGaugeAlgebra r s)) V).differentiableAt.comp x (differentiableAt_smoothSections V' hx)
    exact hd
  · filter_upwards [(isOpen_chartTarget a).mem_nhds hx] with y hy
    rw [hV a y hy]; rfl

theorem orthogonalSumMap_fst {W1 W2 W3 W4 : Type} [NormedAddCommGroup W1] [InnerProductSpace ℝ W1]
    [NormedAddCommGroup W2] [InnerProductSpace ℝ W2] [NormedAddCommGroup W3] [InnerProductSpace ℝ W3]
    [NormedAddCommGroup W4] [InnerProductSpace ℝ W4] (f : W1 →L[ℝ] W2) (g : W3 →L[ℝ] W4)
    (w : OrthogonalSum W1 W3) : (orthogonalSumMap f g w).fst = f w.fst := rfl
theorem orthogonalSumMap_snd {W1 W2 W3 W4 : Type} [NormedAddCommGroup W1] [InnerProductSpace ℝ W1]
    [NormedAddCommGroup W2] [InnerProductSpace ℝ W2] [NormedAddCommGroup W3] [InnerProductSpace ℝ W3]
    [NormedAddCommGroup W4] [InnerProductSpace ℝ W4] (f : W1 →L[ℝ] W2) (g : W3 →L[ℝ] W4)
    (w : OrthogonalSum W1 W3) : (orthogonalSumMap f g w).snd = g w.snd := rfl

theorem restrict_quadraticTerm_eq_reduced_add_moment (hbr : ∀ ξ η : InfinitesimalGaugeAlgebra r s, InfinitesimalGaugeAlgebra.restrict S.factorMap (InfinitesimalGaugeAlgebra.bracket ξ η) = InfinitesimalGaugeAlgebra.bracket (InfinitesimalGaugeAlgebra.restrict S.factorMap ξ) (InfinitesimalGaugeAlgebra.restrict S.factorMap η))
    (hmu : ∀ v w, S.jointRepresentation.infinitesimalActionDual v w = InfinitesimalGaugeAlgebra.extendByZero S.factorMap (S.reducedRep.infinitesimalActionDual (S.reducedProjection v) (S.reducedProjection w)) + S.passiveRep.infinitesimalActionDual (S.passiveProjection v) (S.passiveProjection w))
    (hri : ∀ ξ : InfinitesimalGaugeAlgebra r s₁, InfinitesimalGaugeAlgebra.restrict S.factorMap (InfinitesimalGaugeAlgebra.extendByZero S.factorMap ξ) = ξ)
    (Z V' : S.bundle.configCocycle.smoothSections) (Z₁ V₁ : S.reducedBundle.configCocycle.smoothSections)
    (hZ : ∀ a, ∀ x ∈ 𝒜.chartTarget a, Z₁.1 a x = orthogonalSumMap (oneFormMap (InfinitesimalGaugeAlgebra.restrict S.factorMap)) S.reducedProjection (Z.1 a x))
    (hV : ∀ a, ∀ x ∈ 𝒜.chartTarget a, V₁.1 a x = orthogonalSumMap (oneFormMap (InfinitesimalGaugeAlgebra.restrict S.factorMap)) S.reducedProjection (V'.1 a x))
    (a : Fin 𝒜.numCharts) (x : RealFourSpace) (hx : x ∈ 𝒜.chartTarget a) :
    InfinitesimalGaugeAlgebra.restrict S.factorMap ((S.realization.scaledSystem.sliceCorrection Z V').1 a x) = (S.reducedRealization.scaledSystem.sliceCorrection Z₁ V₁).1 a x +
      -InfinitesimalGaugeAlgebra.restrict S.factorMap (S.passiveRep.infinitesimalActionDual (S.passiveProjection (Z.1 a x).snd) (S.passiveProjection (V'.1 a x).snd)) := by
  rw [S.realization.isGeometric.sliceCorrection_apply Z V' a x hx, S.reducedRealization.isGeometric.sliceCorrection_apply Z₁ V₁ a x hx, hZ a x hx, hV a x hx]
  simp only [QuaternionicRepresentation.gaugeFixingQuadraticPart, map_sub, map_neg, map_sum, hbr, hmu, map_add, hri, orthogonalSumMap_fst, orthogonalSumMap_snd,
    oneFormMap, cotangentTensorMap_one_apply]
  abel

theorem coComponent_quadraticTerm_eq_neg_moment (hco : ∀ ξ η : InfinitesimalGaugeAlgebra r s, InfinitesimalGaugeAlgebra.circleFactorCoord S.circleFactor (InfinitesimalGaugeAlgebra.bracket ξ η) = 0)
    (hmu : ∀ v w, S.jointRepresentation.infinitesimalActionDual v w = InfinitesimalGaugeAlgebra.extendByZero S.factorMap (S.reducedRep.infinitesimalActionDual (S.reducedProjection v) (S.reducedProjection w)) + S.passiveRep.infinitesimalActionDual (S.passiveProjection v) (S.passiveProjection w))
    (hci : ∀ ξ : InfinitesimalGaugeAlgebra r s₁, InfinitesimalGaugeAlgebra.circleFactorCoord S.circleFactor (InfinitesimalGaugeAlgebra.extendByZero S.factorMap ξ) = 0)
    (Z V' : S.bundle.configCocycle.smoothSections) (a : Fin 𝒜.numCharts) (x : RealFourSpace) (hx : x ∈ 𝒜.chartTarget a) :
    InfinitesimalGaugeAlgebra.circleFactorCoord S.circleFactor ((S.realization.scaledSystem.sliceCorrection Z V').1 a x) =
      -InfinitesimalGaugeAlgebra.circleFactorCoord S.circleFactor (S.passiveRep.infinitesimalActionDual (S.passiveProjection (Z.1 a x).snd) (S.passiveProjection (V'.1 a x).snd)) := by
  rw [S.realization.isGeometric.sliceCorrection_apply Z V' a x hx]
  simp only [QuaternionicRepresentation.gaugeFixingQuadraticPart, map_sub, map_neg, map_sum, hco, hmu, map_add, hci]
  simp
end

end GaugeFixingSplitting
end MonopoleEquations
