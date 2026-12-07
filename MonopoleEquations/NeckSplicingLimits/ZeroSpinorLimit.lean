import MonopoleEquations.NeckSplicingLimits.BlowUpSequencesEnergyAtoms
import MonopoleEquations.BubblingCompactness.ConcentrationCompactnessStatements
import MonopoleEquations.BubblingCompactness.RemovableSingularityAndBubbling
import MonopoleEquations.BubblingCompactness.LocalSolutionJetNorms
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace ZeroSpinorLimit
variable {ι : Type}

theorem tendstoSmoothLocally_frame_mono {l : Filter ι} {U U' : Set RealFourSpace} {f : ι → Frame} {g : Frame}
    (h : TendstoSmoothLocally l U f g) (hU' : IsOpen U') (hs : U' ⊆ U) : TendstoSmoothLocally l U' f g :=
  ⟨hU', h.contDiffOn.mono hs, fun x hx k => h.tendsto_iteratedFDeriv x (hs hx) k⟩

theorem tendstoSmoothLocally_tendsto_apply {l : Filter ι} {U : Set RealFourSpace} {f : ι → RealFourSpace → ℝ} {g : RealFourSpace → ℝ}
    (h : TendstoSmoothLocally l U f g) {x : RealFourSpace} (hx : x ∈ U) : Tendsto (fun n => f n x) l (𝓝 (g x)) := by
  obtain ⟨ρ, hρ, hc⟩ := h.tendsto_iteratedFDeriv x hx 0
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hc (ε / 2) (by positivity)] with n hn
  have h1 := hn.2 0 le_rfl x (mem_ball_self hρ)
  have h0 : ‖iteratedFDeriv ℝ 0 (f n) x - iteratedFDeriv ℝ 0 g x‖ = ‖f n x - g x‖ := by
    rw [iteratedFDeriv_zero_eq_comp, iteratedFDeriv_zero_eq_comp]
    simp only [Function.comp_apply, ← map_sub, LinearIsometryEquiv.norm_map]
  rw [dist_eq_norm, ← h0]
  linarith

section
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

theorem covariantDerivAlong_zero (e : Frame) (Γ : Connection W) (i : Fin 4) (x : RealFourSpace) :
    covariantDerivAlong e Γ i (0 : RealFourSpace → W) x = 0 := by
  simp [covariantDerivAlong, Frame.directionalDeriv]

theorem iteratedCovariantDerivAlong_zero (e : Frame) (Γ : Connection W) (I : List (Fin 4)) :
    iteratedCovariantDerivAlong e Γ I (0 : RealFourSpace → W) = 0 := by
  induction I with
  | nil => rfl
  | cons i I ih => funext x; simp only [iteratedCovariantDerivAlong, ih]; exact covariantDerivAlong_zero e Γ i x

theorem covariantDerivAlong_eq_zero_of_eqOn_zero (e : Frame) (Γ : Connection W) {U : Set RealFourSpace} (hU : IsOpen U) (i : Fin 4) {u : RealFourSpace → W}
    (hu : ∀ x ∈ U, u x = 0) : ∀ x ∈ U, covariantDerivAlong e Γ i u x = 0 := by
  intro x hx
  have h1 : u =ᶠ[𝓝 x] fun _ => (0 : W) := by
    filter_upwards [hU.mem_nhds hx] with y hy using hu y hy
  have h2 : fderiv ℝ u x = 0 := by rw [h1.fderiv_eq]; simp
  simp [covariantDerivAlong, Frame.directionalDeriv, h2, hu x hx]

theorem iteratedCovariantDerivAlong_eq_zero_of_eqOn_zero (e : Frame) (Γ : Connection W) {U : Set RealFourSpace} (hU : IsOpen U) {u : RealFourSpace → W}
    (hu : ∀ x ∈ U, u x = 0) (I : List (Fin 4)) : ∀ x ∈ U, iteratedCovariantDerivAlong e Γ I u x = 0 := by
  induction I with
  | nil => simpa [iteratedCovariantDerivAlong] using hu
  | cons i I ih => exact covariantDerivAlong_eq_zero_of_eqOn_zero e Γ hU i ih

theorem jetsBoundedByScale_of_eqOn_zero (e : Frame) (Γ : Connection W) {U : Set RealFourSpace} (hU : IsOpen U) {u : RealFourSpace → W}
    (hu : ∀ y ∈ U, u y = 0) {x : RealFourSpace} (hx : x ∈ U) (w d : ℕ) : JetsBoundedByScale e Γ u w d x 1 := fun I _ => by
  rw [iteratedCovariantDerivAlong_eq_zero_of_eqOn_zero e Γ hU hu I x hx, norm_zero, one_pow]; exact zero_le_one
end

theorem flat_isSmoothOn {U : Set RealFourSpace} (hU : IsOpen U) : Frame.flat.IsSmoothOn U :=
  ⟨hU, contDiffOn_const, fun _ _ => ⟨ContinuousLinearEquiv.refl ℝ RealFourSpace, rfl⟩⟩

theorem flat_structureCoeff (i j k : Fin 4) (x : RealFourSpace) : Frame.flat.structureCoeff i j k x = 0 := by
  have : VectorField.lieBracket ℝ (Frame.flat.basisVector i) (Frame.flat.basisVector j) x = 0 := by
    have hv : ∀ a, Frame.flat.basisVector a = fun _ => EuclideanSpace.single a (1 : ℝ) := fun a => rfl
    simp [VectorField.lieBracket, hv]
  simp [Frame.structureCoeff, this]

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem eventuallySmoothLocally_mono {l : Filter ι} {D : ι → LocalConfiguration r s V} {U U' : Set RealFourSpace} (h : EventuallySmoothLocally l D U)
    (hs : U' ⊆ U) : EventuallySmoothLocally l D U' := fun x hx => h x (hs hx)

theorem eventuallyJetBoundedLocally_mono (P : QuaternionicRepresentation r s V) {l : Filter ι} {D : ι → LocalConfiguration r s V} {U U' : Set RealFourSpace}
    (h : EventuallyJetBoundedLocally P l D U) (hs : U' ⊆ U) : EventuallyJetBoundedLocally P l D U' := fun x hx => h x (hs hx)

theorem curvatureResidual_eq_of_spinor_eq_zero (P : QuaternionicRepresentation r s V) (τ : GaugeFactor r s → ℝ) (D : LocalConfiguration r s V) (hΦ : D.spinor = 0) (a : Fin 3)
    (x : RealFourSpace) : D.curvatureResidual P τ a x = selfDualFieldStrength D.frame D.potential x a := by
  simp [LocalConfiguration.curvatureResidual, QuaternionicRepresentation.curvatureResidual, QuaternionicRepresentation.scaledMomentMap, hΦ]

theorem norm_curvatureResidual_le_of_spinor_eq_zero (P : QuaternionicRepresentation r s V) (τ : GaugeFactor r s → ℝ) (D : LocalConfiguration r s V) (hΦ : D.spinor = 0) (a : Fin 3)
    (x : RealFourSpace) : ‖D.curvatureResidual P τ a x‖ ≤ ‖selfDualFieldStrength D.frame D.potential x‖ := by
  rw [curvatureResidual_eq_of_spinor_eq_zero P τ D hΦ]; exact PiLp.norm_apply_le _ _

theorem chiralSecondOrderResidual_eq_zero_of_spinor_eq_zero (P : QuaternionicRepresentation r s V) (D : LocalConfiguration r s V) (hΦ : D.spinor = 0) (x : RealFourSpace) : D.chiralSecondOrderResidual P x = 0 := by
  have h1 : P.chiralOperator D.frame D.potential D.spinor = 0 := by
    funext y; simp [QuaternionicRepresentation.chiralOperator, covariantFirstOrderOperator, hΦ, covariantDerivAlong_zero]
  simp [LocalConfiguration.chiralSecondOrderResidual, h1, QuaternionicRepresentation.chiralOperatorAdjoint, covariantFirstOrderOperator, covariantDerivAlong_zero]

theorem jetNormSq_zero_eq_of_spinor_eq_zero (P : QuaternionicRepresentation r s V) (D : LocalConfiguration r s V) (hΦ : D.spinor = 0) (x : RealFourSpace) :
    D.jetNormSq P 0 x = D.fieldStrengthNormSq x := by
  rw [LocalSolutionJetBounds.jetNormSq_zero P D x, hΦ]; simp [iteratedCovariantDerivNormSq, iteratedCovariantDerivAlong_zero]

end ZeroSpinorLimit
end MonopoleEquations
