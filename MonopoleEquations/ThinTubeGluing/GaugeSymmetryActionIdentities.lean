import MonopoleEquations.ThinTubeGluing.GaugeActionProperties
import MonopoleEquations.ThinTubeGluing.DeformationSymbolAnticommutation
import MonopoleEquations.RadialAndCylinderGauges.MetricAndCovarianceProperties
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open Set
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations DeckPeriodicTubeSolutions
namespace FieldGaugeInvariance
open DeformationOperatorStructure

theorem mk_one_one_mem_unitary {g : GaugeAmbientAlgebra 2 2} (hg : g ∈ unitary (GaugeAmbientAlgebra 2 2)) :
    (((1 : ℍ), (1 : ℍ), g) : SpinGaugeMonoid 2 2) ∈ unitary (SpinGaugeMonoid 2 2) := by
  rw [Unitary.mem_iff] at hg ⊢
  exact ⟨Prod.ext (by simp) (Prod.ext (by simp) (by simpa using hg.1)),
    Prod.ext (by simp) (Prod.ext (by simp) (by simpa using hg.2))⟩

theorem mk_one_one_mul (g' g : GaugeAmbientAlgebra 2 2) :
    (((1 : ℍ), (1 : ℍ), g') : SpinGaugeMonoid 2 2) * ((1 : ℍ), (1 : ℍ), g) = ((1 : ℍ), (1 : ℍ), g' * g) := by
  simp [Prod.mk_mul_mk]

section
variable [Fact FrameChangeActionProperties]
theorem fieldSymmetryAction_mul {k k' : SpinGaugeMonoid 2 2} (hk : k ∈ unitary (SpinGaugeMonoid 2 2)) (hk' : k' ∈ unitary (SpinGaugeMonoid 2 2)) (v : FieldSpace) :
    fieldSymmetryAction (k * k') v = fieldSymmetryAction k (fieldSymmetryAction k' v) := ((Fact.out : FrameChangeActionProperties).1 k k' hk hk').1 v
theorem norm_equationSymmetryAction {k : SpinGaugeMonoid 2 2} (hk : k ∈ unitary (SpinGaugeMonoid 2 2)) (y : EquationSpace) : ‖equationSymmetryAction k y‖ = ‖y‖ :=
  ((Fact.out : FrameChangeActionProperties).1 k 1 hk (one_mem _)).2.2.2.2.1 y
theorem doubletFirstDefect_positiveAction {k : SpinGaugeMonoid 2 2} (hk : k ∈ unitary (SpinGaugeMonoid 2 2)) (t₀ t' : ℝ) (v : MatterSpace) :
    doubletFirstDefect t₀ t' (bifundamentalDoubletFirstRep.positiveAction k v) = doubletFirstDefect t₀ t' v :=
  ((Fact.out : FrameChangeActionProperties).1 k 1 hk (one_mem _)).2.2.2.2.2.2.2.2 t₀ t' v
theorem contDiff_fieldSymmetryAction : ContDiff ℝ ∞ (fieldSymmetryAction : SpinGaugeMonoid 2 2 → _) :=
  (Fact.out : FrameChangeActionProperties).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem contDiffOn_fieldSymmetryAction_gauge {U : Set RealFourSpace} {g : RealFourSpace → GaugeAmbientAlgebra 2 2} (hg : IsSmoothUnitaryOn g U) {v : RealFourSpace → FieldSpace}
    (hv : ContDiffOn ℝ ∞ v U) : ContDiffOn ℝ ∞ (fun y => fieldSymmetryAction ((1 : ℍ), (1 : ℍ), g y) (v y)) U := by
  have hk : ContDiffOn ℝ ∞ (fun y => (((1 : ℍ), (1 : ℍ), g y) : SpinGaugeMonoid 2 2)) U :=
    contDiffOn_const.prodMk (contDiffOn_const.prodMk hg.contDiffOn)
  exact (contDiff_fieldSymmetryAction.comp_contDiffOn hk).clm_apply hv

theorem groupAction_groupAction_eq_mul {g' g : GaugeAmbientAlgebra 2 2} (hg' : g' ∈ unitary (GaugeAmbientAlgebra 2 2)) (hg : g ∈ unitary (GaugeAmbientAlgebra 2 2)) (φ : MatterSpace) :
    bifundamentalDoubletFirstRep.groupAction g' (bifundamentalDoubletFirstRep.groupAction g φ) = bifundamentalDoubletFirstRep.groupAction (g' * g) φ := by
  have h := fieldSymmetryAction_mul (mk_one_one_mem_unitary hg') (mk_one_one_mem_unitary hg) (WithLp.toLp 2 (0, φ))
  rw [mk_one_one_mul] at h
  have h2 := congrArg WithLp.snd h
  rw [fieldSymmetryAction_one_one_snd, fieldSymmetryAction_one_one_snd, fieldSymmetryAction_one_one_snd] at h2
  exact h2.symm
end

section
variable {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W']
  [InnerProductSpace ℝ W']

theorem directionalDeriv_clm_apply (e : Frame) (i : Fin 4) {κ : RealFourSpace → W →L[ℝ] W'} {Φ : RealFourSpace → W} {x : RealFourSpace}
    (hκ : DifferentiableAt ℝ κ x) (hΦ : DifferentiableAt ℝ Φ x) :
    e.directionalDeriv i (fun y => κ y (Φ y)) x = e.directionalDeriv i κ x (Φ x) + κ x (e.directionalDeriv i Φ x) := by
  simp only [Frame.directionalDeriv]
  rw [fderiv_clm_apply hκ hΦ]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply]
  abel

theorem covariantDeriv_apply_of_isParallel {e : Frame} {U : Set RealFourSpace} {Γ : Connection W} {Γ' : Connection W'} {κ : RealFourSpace → W →L[ℝ] W'}
    (hp : IsParallel e U Γ Γ' κ) {Φ : RealFourSpace → W} {x : RealFourSpace} (hx : x ∈ U) (hκ : DifferentiableAt ℝ κ x)
    (hΦ : DifferentiableAt ℝ Φ x) :
    covariantDeriv e Γ' (fun y => κ y (Φ y)) x = WithLp.toLp 2 fun i => κ x (covariantDerivAlong e Γ i Φ x) := by
  simp only [covariantDeriv]
  congr 1
  funext i
  have h := congrArg (fun L : W →L[ℝ] W' => L (Φ x)) (hp.frameDeriv_add_comp_eq_comp x hx i)
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply] at h
  rw [covariantDerivAlong, covariantDerivAlong, directionalDeriv_clm_apply e i hκ hΦ, map_add, ← h]
  abel

theorem norm_cotangentTensor_map {f : W →L[ℝ] W'} (hf : ∀ v, ‖f v‖ = ‖v‖) (w : Fin 4 → W) :
    ‖(WithLp.toLp 2 fun i => f (w i) : CotangentTensor W')‖ = ‖(WithLp.toLp 2 w : CotangentTensor W)‖ := by
  simp only [PiLp.norm_eq_of_L2, hf]
end

theorem fieldSpace_ext {a b : FieldSpace} (h1 : a.fst = b.fst) (h2 : a.snd = b.snd) : a = b :=
  WithLp.ofLp_injective 2 (Prod.ext h1 h2)

theorem sq_norm_deformationOperator (e : Frame) (N : RealFourSpace → MatterSpace → EquationSpace) (c v : RealFourSpace → FieldSpace) (x : RealFourSpace) :
    ‖deformationOperator e N c v x‖ ^ 2 = ‖balancedGaugeCondition e c v x‖ ^ 2 + ‖periodicLinearizedEquations e N c v x‖ ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2 (deformationOperator e N c v x), WithLp.prod_norm_sq_eq_of_L2 (periodicLinearizedEquations e N c v x)]
  simp only [deformationOperator]
  rw [WithLp.prod_norm_sq_eq_of_L2, add_assoc]
  rfl

theorem gaugeTransform_const {e : Frame} {γ : GaugeAmbientAlgebra 2 2} (hγ : InfinitesimalGaugeAlgebra.adjointAction γ = 1) (B : GaugePotential 2 2) :
    gaugeTransform e (fun _ => γ) B = B := by
  funext x
  ext i
  simp [gaugeTransform, Frame.directionalDeriv, hγ]

theorem gaugeTransform_sub (e : Frame) (g : RealFourSpace → GaugeAmbientAlgebra 2 2) (A' A : GaugePotential 2 2) (x : RealFourSpace) :
    gaugeTransform e g A' x - gaugeTransform e g A x = WithLp.toLp 2 fun i => InfinitesimalGaugeAlgebra.adjointAction (g x) (A' x i - A x i) := by
  ext i
  simp [gaugeTransform, map_sub]

end FieldGaugeInvariance
end MonopoleEquations
