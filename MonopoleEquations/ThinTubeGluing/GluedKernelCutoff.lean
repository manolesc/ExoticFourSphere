import MonopoleEquations.ThinTubeGluing.NormalizedModelSolutions
import MonopoleEquations.ThinTubeGluing.GaugeEquivariantOperators
import MonopoleEquations.ConnectionsAndCurvature.GeometricHypothesisInstances
import MonopoleEquations.GaugeRepresentations.QuaternionicUnitaryRepresentations
import MonopoleEquations.SectionSpacesAndFibreAlgebras.OrientationAndChargeInstances
import MonopoleEquations.SectionSpacesAndFibreAlgebras.FibreAlgebraComponentMaps
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory Filter Set Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations DeckPeriodicTubeSolutions
namespace GluedKernelCutoff

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X}

theorem isEquivariantPointwisePerturbation_add {B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜} {N N' : ℝ → 𝒜.LocalFamily (RepresentationSpace → EquationFibre 2 2 RepresentationSpace)} (h : IsEquivariantPointwisePerturbation B N)
    (h' : IsEquivariantPointwisePerturbation B N') : IsEquivariantPointwisePerturbation B (fun s => N s + N' s) := by
  refine ⟨⟨fun a => ?_, fun t a b x hx v => ?_⟩, fun t a x hx g hg v => ?_⟩
  · exact (h.isSmoothFibreMapFamily.contDiffOn a).add (h'.isSmoothFibreMapFamily.contDiffOn a)
  · simp only [Pi.add_apply, map_add, h.isSmoothFibreMapFamily.apply_transition_eq t a b x hx v, h'.isSmoothFibreMapFamily.apply_transition_eq t a b x hx v]
  · simp only [Pi.add_apply, h.apply_groupAction_eq t a x hx g hg v, h'.apply_groupAction_eq t a x hx g hg v, FibreAlgebra.actOnEquation, WithLp.add_fst,
      WithLp.add_snd, map_add, ← WithLp.toLp_add, Prod.mk_add_mk]
end

section
variable {A W W' : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W']
theorem orthogonalSumProd_apply (f : A →L[ℝ] W) (g : A →L[ℝ] W') (a : A) : orthogonalSumProd f g a = WithLp.toLp 2 (f a, g a) := rfl
@[simp] theorem orthogonalSumProd_fst (f : A →L[ℝ] W) (g : A →L[ℝ] W') (a : A) : (orthogonalSumProd f g a).fst = f a := rfl
@[simp] theorem orthogonalSumProd_snd (f : A →L[ℝ] W) (g : A →L[ℝ] W') (a : A) : (orthogonalSumProd f g a).snd = g a := rfl
@[simp] theorem orthogonalSumFst_apply (x : OrthogonalSum W W') : orthogonalSumFst W W' x = x.fst := rfl
@[simp] theorem orthogonalSumSnd_apply (x : OrthogonalSum W W') : orthogonalSumSnd W W' x = x.snd := rfl
theorem norm_directSum_snd_le (x : OrthogonalSum W W') : ‖x.snd‖ ≤ ‖x‖ := by
  rw [WithLp.prod_norm_eq_of_L2]
  exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ‖x.fst‖])
theorem norm_directSum_fst_le (x : OrthogonalSum W W') : ‖x.fst‖ ≤ ‖x‖ := by
  rw [WithLp.prod_norm_eq_of_L2]
  exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ‖x.snd‖])
end

@[simp] theorem fieldSymmetryAction_snd (k : SpinGaugeMonoid 2 2) (u : FieldSpace) : (fieldSymmetryAction k u).snd = bifundamentalDoubletFirstRep.positiveAction k u.snd := rfl

theorem negativeAction_one_one (g : GaugeAmbientAlgebra 2 2) : bifundamentalDoubletFirstRep.negativeAction ((1 : ℍ), (1 : ℍ), g) = bifundamentalDoubletFirstRep.groupAction g := by
  have hV : bifundamentalDoubletFirstRep.IsQuaternionicUnitary := (Fact.out : BifundamentalDoubletFirstRepIsQuaternionicUnitary)
  simp [QuaternionicRepresentation.negativeAction, hV.quaternionMul_one]

theorem positiveAction_one_one (g : GaugeAmbientAlgebra 2 2) : bifundamentalDoubletFirstRep.positiveAction ((1 : ℍ), (1 : ℍ), g) = bifundamentalDoubletFirstRep.groupAction g := by
  have hV : bifundamentalDoubletFirstRep.IsQuaternionicUnitary := (Fact.out : BifundamentalDoubletFirstRepIsQuaternionicUnitary)
  simp [QuaternionicRepresentation.positiveAction, hV.quaternionMul_one]

theorem actOnEquation_gaugeToFibreAlgebra (g : GaugeAmbientAlgebra 2 2) (w : EquationSpace) : (bifundamentalDoubletFirstRep.gaugeToFibreAlgebra g).actOnEquation w = equationSymmetryAction (1, 1, g) w := by
  rw [equationSymmetryAction, orthogonalSumProd_apply]
  simp only [FibreAlgebra.actOnEquation, QuaternionicRepresentation.gaugeToFibreAlgebra, negativeAction_one_one, ContinuousLinearMap.comp_apply, orthogonalSumFst_apply, orthogonalSumSnd_apply,
    FibreAlgebraLinearMaps.adjointPart_mk, FibreAlgebraLinearMaps.negativePart_mk]

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [T2Space X] [CompactSpace X] [IsManifold (𝓡 4) ∞ X]
  {𝒜 : FiniteAtlas X} {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

theorem isSmoothSectionOn_univ_iff (κ : TransitionCocycle 𝒜 W) (u : 𝒜.LocalFamily W) : κ.IsSmoothSectionOn univ u ↔ κ.IsSmoothSection u := by
  have hUO : ∀ a, 𝒜.chartTargetOver univ a = 𝒜.chartTarget a := fun a => by simp [FiniteAtlas.chartTargetOver]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun a => by simpa [hUO] using h1 a, fun a b x hx => h2 a b x ⟨hx, by rw [hUO]; exact hx.1⟩⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun a => by rw [hUO]; exact h1 a, fun a b x hx => h2 a b x hx.1⟩

theorem isSmoothSection_sub {κ : TransitionCocycle 𝒜 W} {u u' : 𝒜.LocalFamily W} (hu : κ.IsSmoothSection u) (hu' : κ.IsSmoothSection u') :
    κ.IsSmoothSection (fun a x => u a x - u' a x) := by
  refine ⟨fun a => (hu.1 a).sub (hu'.1 a), fun a b x hx => ?_⟩
  simp only
  rw [hu.2 a b x hx, hu'.2 a b x hx, map_sub]

theorem isSmoothSection_add {κ : TransitionCocycle 𝒜 W} {u u' : 𝒜.LocalFamily W} (hu : κ.IsSmoothSection u) (hu' : κ.IsSmoothSection u') :
    κ.IsSmoothSection (u + u') := by
  refine ⟨fun a => (hu.1 a).add (hu'.1 a), fun a b x hx => ?_⟩
  simp only [Pi.add_apply]
  rw [hu.2 a b x hx, hu'.2 a b x hx, map_add]

theorem isContinuous_norm_sq_of_isSmoothSection {κ : TransitionCocycle 𝒜 W} (hκ : κ.IsOrthogonalCocycle) {u : 𝒜.LocalFamily W} (hu : κ.IsSmoothSection u) :
    𝒜.IsContinuous (fun a x => ‖u a x‖ ^ 2) := by
  refine ⟨fun a b x hx => ?_, fun a => ((hu.1 a).continuousOn.norm).pow 2⟩
  simp only
  rw [hu.2 a b x hx, hκ.norm_apply_eq a b x hx]
end

theorem normalizedIntegral_congr [Fact CoverCoordinateDeckProperties] (L : DeckLattice) {ρ₁ ρ₂ : ℝ} {u u' : RealFourSpace → ℝ} (h : ∀ x, ρ₁ ≤ threeHalvesRadius x → threeHalvesRadius x < ρ₂ → u x = u' x) :
    L.normalizedIntegral ρ₁ ρ₂ u = L.normalizedIntegral ρ₁ ρ₂ u' := by
  have hc : MeasurableSet L.fundamentalCell := ((Fact.out : CoverCoordinateDeckProperties).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 L).2.2.2.2.2.2.2.2.1
  have hs : Continuous threeHalvesRadius := (Fact.out : CoverCoordinateDeckProperties).2.2.2.1
  have hm : MeasurableSet (L.fundamentalCell ∩ {x | ρ₁ ≤ threeHalvesRadius x ∧ threeHalvesRadius x < ρ₂}) :=
    hc.inter ((measurableSet_le measurable_const hs.measurable).inter (measurableSet_lt hs.measurable measurable_const))
  unfold DeckLattice.normalizedIntegral
  congr 1
  refine setIntegral_congr_fun hm fun x hx => ?_
  show u x * _ = u' x * _
  rw [h x hx.2.1 hx.2.2]

theorem isCloseToModel_mono {k k' : ℕ} {θ θ' J J' : ℝ} {N₀ : RealFourSpace → MatterSpace → EquationSpace} {L : DeckLattice} {e : Frame} {N : RealFourSpace → MatterSpace → EquationSpace}
    (h : IsCloseToModel k θ J N₀ L e N) (hk : k' ≤ k) (hθ : θ ≤ θ') (hJ : J' ≤ J) : IsCloseToModel k' θ' J' N₀ L e N := by
  have hb : box 4 J' ⊆ box 4 J := fun x hx => ⟨hx.1, hx.2.1, hx.2.2.trans hJ⟩
  exact ⟨h.mesh_le.trans hθ, fun x hx j hj => (h.norm_iteratedFDeriv_frame_sub_le x (hb hx) j (hj.trans hk)).trans hθ,
    fun x hx v j hj => (h.norm_iteratedFDeriv_rhs_sub_le x (hb hx) v j (hj.trans hk)).trans hθ⟩

theorem jetBound_sub_of_eqOn {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {f g : RealFourSpace → W} {K U : Set RealFourSpace}
    (hU : IsOpen U) (hK : K ⊆ U) (h : EqOn f g U) (k : ℕ) {θ : ℝ} (hθ : 0 ≤ θ) : JetNormLeOn K k θ (f - g) := by
  intro x hx j _
  have h0 : (f - g) =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [hU.mem_nhds (hK hx)] with y hy
    simp [h hy]
  rw [(h0.iteratedFDeriv ℝ j).eq_of_nhds, iteratedFDeriv_zero_fun]
  simpa using hθ

theorem infinitesimalGaugeAction_add (e : Frame) (c : RealFourSpace → FieldSpace) {ξ ξ' : RealFourSpace → GaugeAlgebra} {x : RealFourSpace} (hξ : DifferentiableAt ℝ ξ x)
    (hξ' : DifferentiableAt ℝ ξ' x) : infinitesimalGaugeAction e c (ξ + ξ') x = infinitesimalGaugeAction e c ξ x + infinitesimalGaugeAction e c ξ' x := by
  have hc : covariantDeriv e (adjointConnection (potentialPart c)) (ξ + ξ') x = covariantDeriv e (adjointConnection (potentialPart c)) ξ x + covariantDeriv e (adjointConnection (potentialPart c)) ξ' x := by
    simp only [covariantDeriv, covariantDerivAlong, Frame.directionalDeriv, fderiv_add hξ hξ', Pi.add_apply, map_add, ContinuousLinearMap.add_apply]
    rw [← WithLp.toLp_add]
    congr 1
    funext i
    simp only [Pi.add_apply]
    abel
  simp only [infinitesimalGaugeAction, QuaternionicRepresentation.infinitesimalGaugeAction, hc, Pi.add_apply, map_add, ContinuousLinearMap.add_apply, neg_add]
  rfl

theorem contDiff_complexCoord [Fact CoverCoordinateDeckProperties] : ContDiff ℝ ∞ planeComplexCoord := (Fact.out : CoverCoordinateDeckProperties).2.2.2.2.2.2.2.2.1
theorem isOpen_tube_and_convex [Fact CoverCoordinateDeckProperties] (ρ : ℝ) : IsOpen (tube ρ) ∧ Convex ℝ (tube ρ) :=
  (Fact.out : CoverCoordinateDeckProperties).2.2.2.2.2.2.2.2.2.2.1 ρ
theorem area_pos [Fact CoverCoordinateDeckProperties] (L : DeckLattice) : 0 < L.area := ((Fact.out : CoverCoordinateDeckProperties).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 L).1

def cutoffUpToRadius (R t : ℝ) : ℝ := Real.smoothTransition (2 * (t - R) + 1)
def cutoffPastRadius (R t : ℝ) : ℝ := Real.smoothTransition (2 * (t - R) - 1 / 2)
def gluedUnitarizer (R : ℝ) (y : Fin 4 → ℝ) (zU : ℂ → FieldSpace) (x : RealFourSpace) : FieldSpace →L[ℝ] GaugeAlgebra :=
  cutoffUpToRadius R (threeHalvesRadius x) • (linearUnitarizer (bifundamentalDoubletFirstRep.positiveAction (branchedFrameChange y (planeComplexCoord x)) firstRepBasePointAtOne) (pullback zU x).snd ∘L orthogonalSumSnd _ _)

theorem cutoffUpToRadius_eq_zero {R t : ℝ} (h : t ≤ R - 1 / 2) : cutoffUpToRadius R t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)
theorem cutoffUpToRadius_eq_one {R t : ℝ} (h : R ≤ t) : cutoffUpToRadius R t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)
theorem contDiff_cutoffUpToRadius (R : ℝ) : ContDiff ℝ ∞ (cutoffUpToRadius R) :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul (contDiff_id.sub contDiff_const)).add contDiff_const)
theorem cutoffPastRadius_eq_zero {R t : ℝ} (h : t ≤ R + 1 / 4) : cutoffPastRadius R t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)
theorem cutoffPastRadius_eq_one {R t : ℝ} (h : R + 3 / 4 ≤ t) : cutoffPastRadius R t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)
theorem contDiff_cutoffPastRadius (R : ℝ) : ContDiff ℝ ∞ (cutoffPastRadius R) :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul (contDiff_id.sub contDiff_const)).sub contDiff_const)
theorem cutoffPastRadius_nonneg (R t : ℝ) : 0 ≤ cutoffPastRadius R t := Real.smoothTransition.nonneg _
theorem cutoffPastRadius_le_one (R t : ℝ) : cutoffPastRadius R t ≤ 1 := Real.smoothTransition.le_one _

theorem deriv_cutoffPastRadius_eq_zero {R t : ℝ} (h : t < R + 1 / 4 ∨ R + 3 / 4 < t) : deriv (cutoffPastRadius R) t = 0 := by
  rcases h with h | h
  · have : cutoffPastRadius R =ᶠ[𝓝 t] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds h] with s hs using cutoffPastRadius_eq_zero (le_of_lt hs)
    rw [this.deriv_eq, deriv_const]
  · have : cutoffPastRadius R =ᶠ[𝓝 t] fun _ => 1 := by
      filter_upwards [Ioi_mem_nhds h] with s hs using cutoffPastRadius_eq_one (le_of_lt hs)
    rw [this.deriv_eq, deriv_const]

theorem exists_abs_deriv_cutoffPastRadius_le (R : ℝ) : ∃ C, 0 ≤ C ∧ ∀ t, |deriv (cutoffPastRadius R) t| ≤ C := by
  have hc : Continuous (deriv (cutoffPastRadius R)) := (contDiff_cutoffPastRadius R).continuous_deriv (by simp)
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := R + 1 / 4) (b := R + 3 / 4)).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun t => ?_⟩
  by_cases h : t < R + 1 / 4 ∨ R + 3 / 4 < t
  · rw [deriv_cutoffPastRadius_eq_zero h, abs_zero]; exact le_max_right _ _
  · push_neg at h
    have := hC t ⟨h.1, h.2⟩
    rw [Real.norm_eq_abs] at this
    exact this.trans (le_max_left _ _)

end GluedKernelCutoff
end MonopoleEquations
