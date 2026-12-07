import MonopoleEquations.RoundFourSphere.CentreAndScaleUnderSimilarity
open scoped ContDiff Topology RealInnerProductSpace Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace SimilarityOrbitCurves
variable {r s : ℕ}

theorem selfDualTensorMap_one_apply {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] (κ : W →L[ℝ] W') (x : SelfDualTensor W) (a : Fin 3) :
    selfDualTensorMap 1 κ x a = κ (x a) := by
  fin_cases a <;> simp [selfDualTensorMap, conjImMatrix, imCoords, imaginaryUnits, Fin.sum_univ_three]

theorem adjointAction_star_mul_adjointAction {u : GaugeAmbientAlgebra r s} (hu : u ∈ unitary (GaugeAmbientAlgebra r s)) (X : GaugeAmbientAlgebra r s) (ξ : InfinitesimalGaugeAlgebra r s) :
    InfinitesimalGaugeAlgebra.adjointAction (star (u * X)) (InfinitesimalGaugeAlgebra.adjointAction u ξ) = InfinitesimalGaugeAlgebra.adjointAction (star X) ξ := by
  have h1 : InfinitesimalGaugeAlgebra.adjointAction (star u) (InfinitesimalGaugeAlgebra.adjointAction u ξ) = ξ := by
    rw [← GaugeAlgebraBracketFormulas.continuousLinearMap_mul_apply, ← InfinitesimalGaugeAlgebra.adjointAction_mul, Unitary.star_mul_self_of_mem hu, InfinitesimalGaugeAlgebra.adjointAction_one]; rfl
  rw [star_mul, InfinitesimalGaugeAlgebra.adjointAction_mul, GaugeAlgebraBracketFormulas.continuousLinearMap_mul_apply, h1]

theorem framedAntiSelfDualFieldStrength_of_pullbackSimilarity [Fact SimilarityPullbackLaws] {v w : TwoChartConnection r s} (hv : v.IsSmoothAntiSelfDual) {u : RealFourSpace → GaugeAmbientAlgebra r s} {c : RealFourSpace} {q : ℍ}
    (hu : IsSmoothUnitaryOn u univ) (hw : w.potential = gaugeTransform Frame.flat u (pullbackSimilarity v.potential c q))
    (hinf : ∀ Y θ, θ ≠ 0 → w.transportFromInfinity Y θ = u Y * v.transportFromInfinity (quaternionAffineMap c q Y) (leftRightMulCLM q 1 θ)) {p : RealFourSpace}
    (hp : p ≠ 0) (a : Fin 3) :
    w.framedAntiSelfDualFieldStrength p a = ‖q‖ ^ 2 • InfinitesimalGaugeAlgebra.adjointAction (star (v.transportFromInfinity (quaternionAffineMap c q p) (leftRightMulCLM q 1 (‖p‖⁻¹ • p))))
      (antiSelfDualFieldStrength Frame.flat v.potential (quaternionAffineMap c q p) a) := by
  have hθ : ‖p‖⁻¹ • p ≠ 0 := smul_ne_zero (inv_ne_zero (norm_ne_zero_iff.2 hp)) hp
  rw [TwoChartConnection.framedAntiSelfDualFieldStrength, selfDualTensorMap_one_apply, hinf _ _ hθ, hw, antiSelfDualFieldStrength_gaugeTransform (contDiff_pullbackSimilarity hv.contDiff_potential c q) hu, antiSelfDualFieldStrength_pullbackSimilarity hv.contDiff_potential,
    adjointAction_star_mul_adjointAction (hu.mem_unitary p (mem_univ p)), PiLp.smul_apply, map_smul]

theorem framedAntiSelfDualFieldStrength_eq_of_rotation [Fact SimilarityPullbackLaws] {v w : TwoChartConnection r s} (hv : v.IsSmoothAntiSelfDual) {u : RealFourSpace → GaugeAmbientAlgebra r s} {q : ℍ}
    (hq1 : ‖q‖ = 1) (hu : IsSmoothUnitaryOn u univ) (hw : w.potential = gaugeTransform Frame.flat u (pullbackSimilarity v.potential 0 q))
    (hinf : ∀ Y θ, θ ≠ 0 → w.transportFromInfinity Y θ = u Y * v.transportFromInfinity (quaternionAffineMap 0 q Y) (leftRightMulCLM q 1 θ)) {p : RealFourSpace}
    (hp : p ≠ 0) (a : Fin 3) : w.framedAntiSelfDualFieldStrength p a = v.framedAntiSelfDualFieldStrength (leftRightMulCLM q 1 p) a := by
  rw [framedAntiSelfDualFieldStrength_of_pullbackSimilarity hv hu hw hinf hp, TwoChartConnection.framedAntiSelfDualFieldStrength, selfDualTensorMap_one_apply, hq1, one_pow, one_smul]
  have hn : ‖leftRightMulCLM q 1 p‖ = ‖p‖ := by rw [((Fact.out : SimilarityPullbackLaws) 0 0 0 0 q).2.2.1 p, hq1, one_mul]
  simp [quaternionAffineMap, map_smul, hn]

theorem differentiable_antiSelfDualFieldStrength {A : GaugePotential r s} (hA : ContDiff ℝ ∞ A) (a : Fin 3) :
    Differentiable ℝ (fun Y => antiSelfDualFieldStrength Frame.flat A Y a) := by
  have h := CovariantDerivGaugeAction.contDiffOn_fieldStrength (Frame.isSmoothOn_flat isOpen_univ) hA.contDiffOn
  have h2 : ContDiff ℝ ∞ (fieldStrength Frame.flat A) := contDiffOn_univ.1 h
  have : (fun Y => antiSelfDualFieldStrength Frame.flat A Y a) =
      fun Y => (piLpProj (InfinitesimalGaugeAlgebra r s) a ∘L antiSelfDualComponents (InfinitesimalGaugeAlgebra r s)) (fieldStrength Frame.flat A Y) := rfl
  rw [this]
  exact ((piLpProj (InfinitesimalGaugeAlgebra r s) a ∘L antiSelfDualComponents (InfinitesimalGaugeAlgebra r s)).contDiff.comp h2).differentiable (by simp)

theorem differentiableAt_smul_ad_antiSelfDualFieldStrength [Fact FramingAtInfinityProperties] {v : TwoChartConnection r s} (hv : v.IsSmoothAntiSelfDual) (a : Fin 3) (α : GaugeAlgebraBasisIndex r s)
    {M Θ : ℝ → RealFourSpace} {k : ℝ → ℝ} (hM : DifferentiableAt ℝ M 0) (hΘ : DifferentiableAt ℝ Θ 0)
    (hk : DifferentiableAt ℝ k 0) (h0 : Θ 0 ≠ 0) :
    DifferentiableAt ℝ (fun t => (k t • InfinitesimalGaugeAlgebra.adjointAction (star (v.transportFromInfinity (M t) (Θ t)))
      (antiSelfDualFieldStrength Frame.flat v.potential (M t) a)) α) 0 := by
  have hI := ((Fact.out : FramingAtInfinityProperties) r s v hv).2.1
  have hX : DifferentiableAt ℝ (fun t => v.transportFromInfinity (M t) (Θ t)) 0 := by
    have hmem : (M 0, Θ 0) ∈ univ ×ˢ ({0}ᶜ : Set RealFourSpace) := ⟨mem_univ _, h0⟩
    have hopen : IsOpen (univ ×ˢ ({0}ᶜ : Set RealFourSpace)) :=
      (isOpen_univ : IsOpen (univ : Set RealFourSpace)).prod isClosed_singleton.isOpen_compl
    have := (hI.contDiffAt (hopen.mem_nhds hmem)).differentiableAt (by simp)
    exact this.comp (f := fun t => (M t, Θ t)) 0 (hM.prodMk hΘ)
  have hS : DifferentiableAt ℝ (fun t => star (v.transportFromInfinity (M t) (Θ t))) 0 := by
    have := (GaugeAlgebraBracketFormulas.starCLM (r := r) (s := s)).differentiableAt.comp 0 hX
    simpa [Function.comp_def, GaugeAlgebraBracketFormulas.starCLM_apply] using this
  have hF : DifferentiableAt ℝ (fun t => InfinitesimalGaugeAlgebra.toGaugeAlgebra (antiSelfDualFieldStrength Frame.flat v.potential (M t) a)) 0 :=
    InfinitesimalGaugeAlgebra.toGaugeAlgebra.differentiableAt.comp 0 ((differentiable_antiSelfDualFieldStrength hv.contDiff_potential a).differentiableAt.comp 0 hM)
  simp only [GaugeAlgebraBracketFormulas.adjointAction_def, star_star]
  have hP : DifferentiableAt ℝ (fun t => star (v.transportFromInfinity (M t) (Θ t)) *
      InfinitesimalGaugeAlgebra.toGaugeAlgebra (antiSelfDualFieldStrength Frame.flat v.potential (M t) a) * v.transportFromInfinity (M t) (Θ t)) 0 := (hS.mul hF).mul hX
  have hL := InfinitesimalGaugeAlgebra.ofGaugeAlgebra.differentiableAt.comp 0 hP
  have hK := hk.smul hL
  exact (EuclideanSpace.proj (𝕜 := ℝ) α).differentiableAt.comp 0 hK

theorem differentiableAt_framedAntiSelfDualFieldStrength_of_similarity [Fact SimilarityPullbackLaws] [Fact FramingAtInfinityProperties] {v : TwoChartConnection r s} (hv : v.IsSmoothAntiSelfDual) {w : ℝ → TwoChartConnection r s}
    {u : ℝ → RealFourSpace → GaugeAmbientAlgebra r s} {c : ℝ → RealFourSpace} {q : ℝ → ℍ} (hq : ContDiff ℝ ∞ q)
    (hw : ∀ t, IsSmoothUnitaryOn (u t) univ ∧ (w t).potential = gaugeTransform Frame.flat (u t) (pullbackSimilarity v.potential (c t) (q t)) ∧
      ∀ Y θ, θ ≠ 0 → (w t).transportFromInfinity Y θ = u t Y * v.transportFromInfinity (quaternionAffineMap (c t) (q t) Y) (leftRightMulCLM (q t) 1 θ))
    {p : RealFourSpace} (hp : p ≠ 0) (a : Fin 3) (α : GaugeAlgebraBasisIndex r s)
    (hM : DifferentiableAt ℝ (fun t => quaternionAffineMap (c t) (q t) p) 0)
    (hΘ : DifferentiableAt ℝ (fun t => leftRightMulCLM (q t) 1 (‖p‖⁻¹ • p)) 0)
    (h0 : leftRightMulCLM (q 0) 1 (‖p‖⁻¹ • p) ≠ 0) :
    DifferentiableAt ℝ (fun t => (w t).framedAntiSelfDualFieldStrength p a α) 0 := by
  have e : (fun t => (w t).framedAntiSelfDualFieldStrength p a α) = fun t => (‖q t‖ ^ 2 • InfinitesimalGaugeAlgebra.adjointAction (star (v.transportFromInfinity
      (quaternionAffineMap (c t) (q t) p) (leftRightMulCLM (q t) 1 (‖p‖⁻¹ • p)))) (antiSelfDualFieldStrength Frame.flat v.potential (quaternionAffineMap (c t) (q t) p) a)) α := by
    funext t; rw [framedAntiSelfDualFieldStrength_of_pullbackSimilarity hv (hw t).1 (hw t).2.1 (hw t).2.2 hp a]
  rw [e]
  exact differentiableAt_smul_ad_antiSelfDualFieldStrength hv a α hM hΘ (DifferentiableAt.norm_sq (𝕜 := ℝ) (hq.differentiable (by simp)).differentiableAt) h0

end SimilarityOrbitCurves
end MonopoleEquations
