import MonopoleEquations.BubblingCompactness.GaugeFixingStatements
import MonopoleEquations.SectionSpacesAndFibreAlgebras.AtlasJetNormScale
import MonopoleEquations.LinearizationLimits.RealPartOnFactors
open scoped Quaternion RealInnerProductSpace ContDiff Topology Manifold
open Filter
noncomputable section
namespace MonopoleEquations.SmallStabilizerLogarithm
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}

def realPartCLM : GaugeAmbientAlgebra r s →L[ℝ] GaugeAmbientAlgebra r s := LinearMap.toContinuousLinearMap
  { toFun := realPart
    map_add' := fun x y => by
      refine Prod.ext (funext fun i => ?_) (funext fun j => ?_) <;> simp [realPart]
    map_smul' := fun c x => by
      refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
      · show (((c • x.1 i).re : ℝ) : ℍ) = c • ((x.1 i).re : ℍ)
        ext <;> simp
      · show (((c • x.2 j).re : ℝ) : ℂ) = c • ((x.2 j).re : ℂ)
        simp }

theorem realPartCLM_apply (h : GaugeAmbientAlgebra r s) : realPartCLM h = realPart h := rfl

theorem snd_snd_mem_unitary_of_mem_unitary {k : SpinGaugeMonoid r s} (hk : k ∈ unitary (SpinGaugeMonoid r s)) : k.2.2 ∈ unitary (GaugeAmbientAlgebra r s) :=
  Unitary.mem_iff.mpr ⟨congrArg (fun k : SpinGaugeMonoid r s => k.2.2) (Unitary.star_mul_self_of_mem hk),
    congrArg (fun k : SpinGaugeMonoid r s => k.2.2) (Unitary.mul_star_self_of_mem hk)⟩

theorem apply_eq_gaugePart_mul_mul_star {B : LiftedPrincipalBundle P 𝒜} {g : 𝒜.LocalFamily (GaugeAmbientAlgebra r s)} (hg : B.IsGaugeTransformation g) (a b : Fin 𝒜.numCharts) (x : RealFourSpace)
    (hx : x ∈ 𝒜.overlap a b) :
    SpinGaugeMonoid.gaugePart (B.liftedTransition a b) x ∈ unitary (GaugeAmbientAlgebra r s) ∧
    g a x = SpinGaugeMonoid.gaugePart (B.liftedTransition a b) x * g b (𝒜.transition a b x) * star (SpinGaugeMonoid.gaugePart (B.liftedTransition a b) x) := by
  have hK : SpinGaugeMonoid.gaugePart (B.liftedTransition a b) x ∈ unitary (GaugeAmbientAlgebra r s) := snd_snd_mem_unitary_of_mem_unitary (B.liftedTransition_mem_unitary a b x hx)
  refine ⟨hK, ?_⟩
  rw [← hg.mul_gaugePart_eq a b x hx, mul_assoc, Unitary.mul_star_self_of_mem hK, mul_one]

theorem realPart_apply_transition {B : LiftedPrincipalBundle P 𝒜} {g : 𝒜.LocalFamily (GaugeAmbientAlgebra r s)} (hg : B.IsGaugeTransformation g) (a b : Fin 𝒜.numCharts) (x : RealFourSpace)
    (hx : x ∈ 𝒜.overlap a b) : realPart (g a x) = realPart (g b (𝒜.transition a b x)) := by
  obtain ⟨hK, e⟩ := apply_eq_gaugePart_mul_mul_star hg a b x hx
  rw [e, realPart_unitary_conj hK]

theorem directionalDeriv_eq_mul_sub_mul_of_stabilizes [Fact CurvatureGaugeCovariant] {B : LiftedPrincipalBundle P 𝒜} {M : CompatibleMetric B} {c : Configuration 𝒜 r s V} {g : 𝒜.LocalFamily (GaugeAmbientAlgebra r s)}
    (hc : M.IsSmoothConfiguration c) (hg : B.IsGaugeTransformation g) (hA : 𝒜.EqOnTargets c.potential (M.applyGauge g c).potential) (a : Fin 𝒜.numCharts) (x : RealFourSpace)
    (hx : x ∈ 𝒜.chartTarget a) (i : Fin 4) :
    (M.frame a).directionalDeriv i (g a) x = g a x * InfinitesimalGaugeAlgebra.toGaugeAlgebra (c.potential a x i) - InfinitesimalGaugeAlgebra.toGaugeAlgebra (c.potential a x i) * g a x := by
  have h := (Fact.out : CurvatureGaugeCovariant) r s (M.frame a) (𝒜.chartTarget a) (c.potential a) (g a) (M.frame_isSmoothOn a) (hc.isConnection.smooth a)
    ⟨hg.smooth a, hg.mem_unitary a⟩
  rw [h.2.2.1 x hx i]
  have e : gaugeTransform (M.frame a) (g a) (c.potential a) x = c.potential a x := (hA a hx).symm
  rw [e]

theorem isOpen_chartTarget (a : Fin 𝒜.numCharts) : IsOpen (𝒜.chartTarget a) := (𝒜.chart a).open_target

theorem eventually_realPart_apply_eq [Fact CurvatureGaugeCovariant] {B : LiftedPrincipalBundle P 𝒜} {M : CompatibleMetric B} {c : Configuration 𝒜 r s V} {g : 𝒜.LocalFamily (GaugeAmbientAlgebra r s)}
    (hc : M.IsSmoothConfiguration c) (hg : B.IsGaugeTransformation g) (hA : 𝒜.EqOnTargets c.potential (M.applyGauge g c).potential) (a : Fin 𝒜.numCharts) (x : RealFourSpace)
    (hx : x ∈ 𝒜.chartTarget a) : ∀ᶠ y in 𝓝 x, realPart (g a y) = realPart (g a x) := by
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp (isOpen_chartTarget a) x hx
  have hdiff : ∀ y ∈ 𝒜.chartTarget a, DifferentiableAt ℝ (g a) y := fun y hy =>
    ((hg.smooth a).differentiableOn (by simp)).differentiableAt ((isOpen_chartTarget a).mem_nhds hy)
  have hd0 : ∀ y ∈ 𝒜.chartTarget a, fderiv ℝ (fun z => realPartCLM (g a z)) y = 0 := by
    intro y hy
    rw [fderiv_comp' y realPartCLM.differentiableAt (hdiff y hy), ContinuousLinearMap.fderiv]
    obtain ⟨E, hE⟩ := ((M.frame_isSmoothOn a).isInvertible y hy)
    have hL : ((realPartCLM ∘L fderiv ℝ (g a) y ∘L (M.frame a y) : RealFourSpace →L[ℝ] GaugeAmbientAlgebra r s) : RealFourSpace →ₗ[ℝ] GaugeAmbientAlgebra r s) = 0 := by
      refine (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.ext fun i => ?_
      simp only [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply, ContinuousLinearMap.coe_comp',
        LinearMap.zero_apply, Function.comp_apply, ContinuousLinearMap.coe_coe]
      have := directionalDeriv_eq_mul_sub_mul_of_stabilizes hc hg hA a y hy i
      simp only [Frame.directionalDeriv, Frame.basisVector] at this
      rw [this, realPartCLM_apply, realPart_sub, realPart_mul_comm, sub_self]
    ext1 v
    have hv : v = M.frame a y (E.symm v) := by rw [← hE]; simp
    have := congrArg (fun L : RealFourSpace →ₗ[ℝ] GaugeAmbientAlgebra r s => L (E.symm v)) hL
    simp only [ContinuousLinearMap.coe_comp', ContinuousLinearMap.coe_coe, Function.comp_apply,
      LinearMap.zero_apply] at this
    rw [ContinuousLinearMap.coe_comp', Function.comp_apply, hv, this]; rfl
  have hconst : ∀ y ∈ Metric.ball x ε, realPartCLM (g a y) = realPartCLM (g a x) := by
    intro y hy
    refine (convex_ball x ε).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ) (f := fun z => realPartCLM (g a z))
      (fun z hz => (realPartCLM.differentiableAt.comp z (hdiff z (hb hz))).differentiableWithinAt)
      (fun z hz => ?_) hy (Metric.mem_ball_self hε)
    rw [fderivWithin_of_isOpen Metric.isOpen_ball hz]; exact hd0 z (hb hz)
  filter_upwards [Metric.ball_mem_nhds x hε] with y hy
  exact hconst y hy

end MonopoleEquations.SmallStabilizerLogarithm
