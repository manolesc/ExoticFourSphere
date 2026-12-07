import MonopoleEquations.ProductDecompositionDegree.NonlinearSplittingConditions
import MonopoleEquations.ConnectionsAndCurvature.CovariantDerivativeCongr
import MonopoleEquations.GaugeRepresentations.GaugeAlgebraAdjointAction
import MonopoleEquations.GaugeRepresentations.QuaternionicUnitaryRepresentation
import MonopoleEquations.GaugeRepresentations.QuaternionCoordinates
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace ConstantCentralGauge

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X}
  {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

theorem ext_of_eqOn_chartTarget {κ : TransitionCocycle 𝒜 W} {u v : κ.smoothSections} (h : ∀ a, ∀ x ∈ 𝒜.chartTarget a, u.1 a x = v.1 a x) : u = v := by
  apply Subtype.ext; funext a x
  by_cases hx : x ∈ 𝒜.chartTarget a
  · exact h a x hx
  · rw [u.2.2 a x hx, v.2.2 a x hx]

theorem isOpen_chartTarget (a : Fin 𝒜.numCharts) : IsOpen (𝒜.chartTarget a) := (𝒜.chart a).open_target

theorem exists_smoothSection_apply_eq [T2Space X] [CompactSpace X] [IsManifold (𝓡 4) ∞ X] [FiniteDimensional ℝ W]
    (hC : HasSmoothSectionCalculus) (G : OrthonormalFrameMetric 𝒜) {κ : TransitionCocycle 𝒜 W} (hκ : κ.IsOrthogonalCocycle) (a : Fin 𝒜.numCharts) {x : RealFourSpace} (hx : x ∈ 𝒜.chartTarget a)
    (v : W) : ∃ s : κ.smoothSections, s.1 a x = v := by
  have hA : TransitionCocycle.SmoothSectionCalculus G κ κ := hC G κ κ
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (isOpen_chartTarget a) x hx
  let f : ContDiffBump x := ⟨ε / 4, ε / 2, by positivity, by linarith⟩
  have hKU : Metric.closedBall x (ε / 2) ⊆ 𝒜.chartTarget a := fun y hy =>
    hball (lt_of_le_of_lt (Metric.mem_closedBall.1 hy) (by linarith))
  obtain ⟨s, hs, hsa, -⟩ := hA.exists_isSmoothSection_extend_zero hκ a (u := fun y => f y • v) (K := Metric.closedBall x (ε / 2))
    ((f.contDiff.smul contDiff_const).contDiffOn) (isCompact_closedBall x _) hKU (fun y _ hy => by
      have h0 : f y = 0 := f.zero_of_le_dist (by
        have := Metric.mem_closedBall.not.1 hy
        show ε / 2 ≤ dist y x
        linarith)
      simp [h0])
  refine ⟨⟨𝒜.indicatorTarget s, hA.isSmoothSection_indicatorTarget hs, fun b y hy => by simp [FiniteAtlas.indicatorTarget, hy]⟩, ?_⟩
  show 𝒜.indicatorTarget s a x = v
  have h1 : f x = 1 := f.one_of_mem_closedBall (Metric.mem_closedBall_self (by positivity))
  simp [FiniteAtlas.indicatorTarget, Set.indicator_of_mem hx, hsa hx, h1]

theorem trivial_valid : (TransitionCocycle.trivial 𝒜 W).IsOrthogonalCocycle :=
  ⟨fun _ _ => contDiffOn_const, fun _ _ _ _ v => by simp [TransitionCocycle.trivial], fun _ _ _ => rfl,
    fun _ _ _ _ _ => by simp [TransitionCocycle.trivial]⟩
end

theorem withLp_prod_ext {α β : Type} {x y : WithLp 2 (α × β)} (h1 : x.fst = y.fst) (h2 : x.snd = y.snd) :
    x = y := (WithLp.ext_iff 2).2 (Prod.ext h1 h2)

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

def ProjectionsMk (r s : ℕ) (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] : Prop :=
  ∀ g a p m, (FibreAlgebra.mk g a p m : FibreAlgebra r s V).gaugePart = g ∧ (FibreAlgebra.mk g a p m : FibreAlgebra r s V).adjointPart = a ∧
    (FibreAlgebra.mk g a p m : FibreAlgebra r s V).positivePart = p ∧ (FibreAlgebra.mk g a p m : FibreAlgebra r s V).negativePart = m

theorem gaugeToFibreAlgebra_adjoint (H : ProjectionsMk r s V) (P : QuaternionicRepresentation r s V) (g : GaugeAmbientAlgebra r s) : (P.gaugeToFibreAlgebra g).adjointPart = InfinitesimalGaugeAlgebra.adjointAction g := (H _ _ _ _).2.1
theorem gaugeToFibreAlgebra_negativeAction (H : ProjectionsMk r s V) (P : QuaternionicRepresentation r s V) (g : GaugeAmbientAlgebra r s) : (P.gaugeToFibreAlgebra g).negativePart = P.groupAction g := (H _ _ _ _).2.2.2
theorem gaugeToFibreAlgebra_positiveAction (H : ProjectionsMk r s V) (P : QuaternionicRepresentation r s V) (g : GaugeAmbientAlgebra r s) : (P.gaugeToFibreAlgebra g).positivePart = P.groupAction g := (H _ _ _ _).2.2.1
theorem gaugeToFibreAlgebra_gaugePart (H : ProjectionsMk r s V) (P : QuaternionicRepresentation r s V) (g : GaugeAmbientAlgebra r s) : (P.gaugeToFibreAlgebra g).gaugePart = g := (H _ _ _ _).1

theorem configAction_snd (w : FibreAlgebra r s V) (u : ConfigurationFibre r s V) : (w.actOnConfig u).snd = w.positivePart u.snd := rfl
theorem equationAction_snd (w : FibreAlgebra r s V) (y : EquationFibre r s V) : (w.actOnEquation y).snd = w.negativePart y.snd := rfl
theorem configAction_fst (w : FibreAlgebra r s V) (u : ConfigurationFibre r s V) : (w.actOnConfig u).fst = pullbackTensorMap 1 w.adjointPart u.fst := rfl

theorem bilinearTerm_fst_apply (τ : CotangentTensor (FibreAlgebra r s V)) (w : FibreAlgebra r s V) (i : Fin 4) :
    (FibreAlgebra.negDerivMulStar τ w).fst i = -InfinitesimalGaugeAlgebra.ofGaugeAlgebra ((τ i).gaugePart * star w.gaugePart) := rfl

theorem covariantDeriv_gaugePart (H : ProjectionsMk r s V) {Lg : FibreAlgebra r s V →L[ℝ] GaugeAmbientAlgebra r s} (hLg : ∀ w, Lg w = w.gaugePart) (P : QuaternionicRepresentation r s V)
    (e : Frame) (A : GaugePotential r s) {f : RealFourSpace → FibreAlgebra r s V} {U : Set RealFourSpace} (hU : IsOpen U)
    {x : RealFourSpace} (hx : x ∈ U) (hf : DifferentiableAt ℝ f x) {g0 : RealFourSpace → GaugeAmbientAlgebra r s}
    (hfg : ∀ y ∈ U, (f y).gaugePart = g0 y) (i : Fin 4) :
    ((P.fibreAlgebraCovariantDeriv e A f x) i).gaugePart = e.directionalDeriv i g0 x + (InfinitesimalGaugeAlgebra.toGaugeAlgebra (A x i) * g0 x - g0 x * InfinitesimalGaugeAlgebra.toGaugeAlgebra (A x i)) := by
  have mul_g : ∀ w w' : FibreAlgebra r s V, (w.mul w').gaugePart = w.gaugePart * w'.gaugePart := fun w w' => (H _ _ _ _).1
  have key : Lg (e.directionalDeriv i f x) = e.directionalDeriv i g0 x := by
    rw [← Frame.directionalDeriv_continuousLinearMap Lg hf i, Frame.directionalDeriv_congr (show (fun y => Lg (f y)) =ᶠ[𝓝 x] g0 from
      eventually_of_mem (hU.mem_nhds hx) fun y hy => by show Lg (f y) = g0 y; rw [hLg]; exact hfg y hy) i]
  rw [← hLg]
  show Lg (e.directionalDeriv i f x + ((FibreAlgebra.mk _ _ _ _ : FibreAlgebra r s V).mul (f x) - (f x).mul (FibreAlgebra.mk _ _ _ _))) = _
  rw [map_add, map_sub, key, hLg, hLg, mul_g, mul_g, (H _ _ _ _).1, hfg x hx]

theorem fderiv_eq_zero_of_frameDeriv_mul_star (e : Frame) {U : Set RealFourSpace} (he : e.IsSmoothOn U) {g : RealFourSpace → GaugeAmbientAlgebra r s}
    (hg : ContDiffOn ℝ ∞ g U) (hu : ∀ y ∈ U, g y ∈ unitary (GaugeAmbientAlgebra r s)) {x : RealFourSpace} (hx : x ∈ U)
    (h : ∀ i, InfinitesimalGaugeAlgebra.ofGaugeAlgebra (e.directionalDeriv i g x * star (g x)) = 0) : fderiv ℝ g x = 0 := by
  have hd : DifferentiableAt ℝ g x := he.differentiableAt hg hx
  have hdi : ∀ i, e.directionalDeriv i g x = 0 := by
    intro i
    have hs : DifferentiableAt ℝ (fun y => GaugeAlgebraBracketFormulas.starCLM (g y)) x :=
      GaugeAlgebraBracketFormulas.starCLM.differentiableAt.comp x hd
    have h1 : e.directionalDeriv i (fun y => g y * GaugeAlgebraBracketFormulas.starCLM (g y)) x = 0 := by
      rw [Frame.directionalDeriv_congr (show (fun y => g y * GaugeAlgebraBracketFormulas.starCLM (g y)) =ᶠ[𝓝 x] fun _ => (1 : GaugeAmbientAlgebra r s) from
        eventually_of_mem (he.isOpen.mem_nhds hx) fun y hy => by
          show g y * GaugeAlgebraBracketFormulas.starCLM (g y) = 1
          rw [GaugeAlgebraBracketFormulas.starCLM_apply]; exact Unitary.mul_star_self_of_mem (hu y hy))]
      simp
    rw [Frame.directionalDeriv_mul hd hs, Frame.directionalDeriv_continuousLinearMap GaugeAlgebraBracketFormulas.starCLM hd i, GaugeAlgebraBracketFormulas.starCLM_apply,
      GaugeAlgebraBracketFormulas.starCLM_apply] at h1
    have hX : star (e.directionalDeriv i g x * star (g x)) = -(e.directionalDeriv i g x * star (g x)) := by
      rw [star_mul, star_star]
      exact eq_neg_iff_add_eq_zero.2 (by rw [add_comm]; exact h1)
    have hX0 : e.directionalDeriv i g x * star (g x) = 0 := by
      rw [← InfinitesimalGaugeAlgebra.toGaugeAlgebra_ofGaugeAlgebra_of_star_eq_neg hX, h i, map_zero]
    calc e.directionalDeriv i g x = e.directionalDeriv i g x * (star (g x) * g x) := by
          rw [Unitary.star_mul_self_of_mem (hu x hx), mul_one]
      _ = e.directionalDeriv i g x * star (g x) * g x := by rw [mul_assoc]
      _ = 0 := by rw [hX0, zero_mul]
  refine ContinuousLinearMap.ext fun w => ?_
  show fderiv ℝ g x w = 0
  rw [← he.frame_apply_coframe hx w, Frame.apply_eq_sum_basisVector, map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [map_smul, show fderiv ℝ g x (e.basisVector i x) = e.directionalDeriv i g x from rfl, hdi i, smul_zero]

theorem bilinearTerm_covariantDeriv_eq_zero (H : ProjectionsMk r s V) {Lg : FibreAlgebra r s V →L[ℝ] GaugeAmbientAlgebra r s} (hLg : ∀ w, Lg w = w.gaugePart)
    (P : QuaternionicRepresentation r s V) (e : Frame) (A : GaugePotential r s) {f : RealFourSpace → FibreAlgebra r s V} {U : Set RealFourSpace} (hU : IsOpen U)
    {x : RealFourSpace} (hx : x ∈ U) (hf : DifferentiableAt ℝ f x) {g0 : RealFourSpace → GaugeAmbientAlgebra r s}
    (hfg : ∀ y ∈ U, (f y).gaugePart = g0 y) (hd : fderiv ℝ g0 x = 0) (hc : ∀ h, g0 x * h = h * g0 x) :
    FibreAlgebra.negDerivMulStar (P.fibreAlgebraCovariantDeriv e A f x) (f x) = 0 := by
  have hgi : ∀ i, ((P.fibreAlgebraCovariantDeriv e A f x) i).gaugePart = 0 := by
    intro i
    rw [covariantDeriv_gaugePart H hLg P e A hU hx hf hfg i, hc, sub_self, add_zero]
    show fderiv ℝ g0 x _ = 0
    rw [hd]; rfl
  unfold FibreAlgebra.negDerivMulStar
  refine withLp_prod_ext ?_ ?_
  · ext i; simp [hgi i]
  · simp

end ConstantCentralGauge
end MonopoleEquations
