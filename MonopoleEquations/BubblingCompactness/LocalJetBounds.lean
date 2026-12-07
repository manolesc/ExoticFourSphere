import MonopoleEquations.BubblingCompactness.FieldSpinorCompactnessStatements
import MonopoleEquations.BubblingCompactness.CoupledFieldSystem
import MonopoleEquations.BubblingCompactness.IsolatedPointsFinite
import MonopoleEquations.BubblingCompactness.UniformContDiffBoundOperations
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace FieldSpinorConcentration
open SmoothLocalConvergenceGaugeFields LocalSolutionJetBounds

section
variable {r s : ℕ} {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

theorem covariantDerivAlong_zero (e : Frame) (Γ : Connection W) (i : Fin 4) : covariantDerivAlong e Γ i (0 : RealFourSpace → W) = 0 := by
  funext x
  simp [covariantDerivAlong, Frame.directionalDeriv]

theorem iteratedCovariantDerivAlong_zero (e : Frame) (Γ : Connection W) (I : List (Fin 4)) : iteratedCovariantDerivAlong e Γ I (0 : RealFourSpace → W) = 0 := by
  induction I with
  | nil => rfl
  | cons i I ih => simp only [iteratedCovariantDerivAlong, ih, covariantDerivAlong_zero]

theorem iteratedCovariantDerivNormSq_zero (e : Frame) (Γ : Connection W) (k : ℕ) (x : RealFourSpace) : iteratedCovariantDerivNormSq e Γ k (0 : RealFourSpace → W) x = 0 := by
  simp [iteratedCovariantDerivNormSq, iteratedCovariantDerivAlong_zero]

theorem fderiv_act_toGaugeAlgebra_eq_associatedConnection {act : GaugeAmbientAlgebra r s → W →L[ℝ] W} {ρ : InfinitesimalGaugeAlgebra r s →L[ℝ] W →L[ℝ] W} (h : IsSmoothOrthogonalAction act ρ)
    (A : GaugePotential r s) : (fun y i => fderiv ℝ act 1 (InfinitesimalGaugeAlgebra.toGaugeAlgebra (A y i))) = associatedConnection ρ A := by
  funext y i
  exact h.fderiv_one_eq (A y i)

theorem associatedConnection_isMetricOn {ρ : InfinitesimalGaugeAlgebra r s →L[ℝ] W →L[ℝ] W} (hρ : IsSkewAdjointRepresentation ρ) {A : GaugePotential r s} {S : Set RealFourSpace}
    (hA : ContDiffOn ℝ ∞ A S) : (associatedConnection ρ A).IsMetricOn S := by
  refine ⟨?_, fun x _ i v w => hρ.inner_apply_left_eq_neg _ v w⟩
  show ContDiffOn ℝ ∞ (fun x i => ρ (A x i)) S
  exact contDiffOn_pi.2 fun i => ρ.contDiff.comp_contDiffOn ((piLpProj (InfinitesimalGaugeAlgebra r s) i).contDiff.comp_contDiffOn hA)

abbrev TrivialFieldSpace := EuclideanSpace ℝ (Fin 0)

theorem trivialFieldSpace_eq_zero (v : TrivialFieldSpace) : v = 0 := by
  ext i; exact i.elim0

theorem isAnticommutingSymbol_zero : IsAnticommutingSymbol (fun _ : Fin 4 => (0 : TrivialFieldSpace →L[ℝ] TrivialFieldSpace)) :=
  ⟨fun i j v w => by rw [trivialFieldSpace_eq_zero v, trivialFieldSpace_eq_zero w]; simp⟩

end

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {ι : Type}
  {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

theorem fieldSpinorJetNormSq_zero_eq (ρ : InfinitesimalGaugeAlgebra r s →L[ℝ] W →L[ℝ] W) (D : LocalConfiguration r s V) (ψ : RealFourSpace → W) (y : RealFourSpace) :
    fieldSpinorJetNormSq ρ D.frame D.potential ψ 0 y = D.fieldStrengthNormSq y + iteratedCovariantDerivNormSq D.frame (associatedConnection ρ D.potential) 1 ψ y := by
  simp only [fieldSpinorJetNormSq, LocalConfiguration.fieldStrengthNormSq, LocalConfiguration.fieldStrengthComponent]
  first
  | (simp [iteratedCovariantDerivNormSq, iteratedCovariantDerivAlong]; done)
  | rfl
  | (simp [iteratedCovariantDerivNormSq, iteratedCovariantDerivAlong, real_inner_self_eq_norm_sq]; done)
  | (norm_num [iteratedCovariantDerivNormSq, iteratedCovariantDerivAlong]; done)

def withZeroSpinor (D : LocalConfiguration r s V) : LocalConfiguration r s V := ⟨D.domain, D.frame, D.potential, 0⟩

theorem fieldSpinorJetNormSq_eq_jetNormSq_add (P : QuaternionicRepresentation r s V) (ρ : InfinitesimalGaugeAlgebra r s →L[ℝ] W →L[ℝ] W) (D : LocalConfiguration r s V) (ψ : RealFourSpace → W) (k : ℕ)
    (y : RealFourSpace) : fieldSpinorJetNormSq ρ D.frame D.potential ψ k y = (withZeroSpinor D).jetNormSq P k y + iteratedCovariantDerivNormSq D.frame (associatedConnection ρ D.potential) (k + 1) ψ y := by
  simp only [fieldSpinorJetNormSq, LocalConfiguration.jetNormSq, withZeroSpinor, iteratedCovariantDerivNormSq_zero, add_zero]
  rfl

structure LocalJetBounds (P : QuaternionicRepresentation r s V) (ρ : InfinitesimalGaugeAlgebra r s →L[ℝ] W →L[ℝ] W) (D : LocalConfiguration r s V) (ψ : RealFourSpace → W)
    (S : Set RealFourSpace) (C : ℕ → ℝ → ℝ) (κ : ℝ) : Prop where
  restrict_isSmooth : (D.restrict S).IsSmooth
  contDiffOn_section : ContDiffOn ℝ ∞ ψ S
  jetDensityInequalities : ∀ N, JetDensityInequalities C N D.frame S κ (fieldSpinorJetNormSq ρ D.frame D.potential ψ)
  integrableOn_fieldStrengthNormSq : IntegrableOn D.fieldStrengthNormSq S
  integral_fieldStrengthNormSq_le : (∫ y in S, D.fieldStrengthNormSq y) ≤ κ
  norm_spinor_le : ∀ y ∈ S, ‖D.spinor y‖ ≤ κ
  norm_section_le : ∀ y ∈ S, ‖ψ y‖ ≤ κ
  norm_selfDualFieldStrength_le : ∀ y ∈ S, ‖selfDualFieldStrength D.frame D.potential y‖ ≤ κ
  jetNormSq_le_fieldSpinorJetNormSq : ∀ y ∈ S, ∀ k, D.jetNormSq P k y ≤ fieldSpinorJetNormSq ρ D.frame D.potential ψ k y
  norm_sumCovariantDerivSq_le : ∀ y ∈ S, ‖sumCovariantDerivSq D.frame (associatedConnection ρ D.potential) ψ y‖ ≤
    κ * (1 + √(fieldSpinorJetNormSq ρ D.frame D.potential ψ 0 y) * √(√(fieldSpinorJetNormSq ρ D.frame D.potential ψ 0 y)))

variable {P : QuaternionicRepresentation r s V} {ρ : InfinitesimalGaugeAlgebra r s →L[ℝ] W →L[ℝ] W}

theorem jetDensityInequalities_of_subset [Fact JetInequalitiesRestrictLocalLimit] {C : ℕ → ℝ → ℝ} {N : ℕ} {κ : ℝ} {e : Frame} {S T : Set RealFourSpace}
    {j : ℕ → RealFourSpace → ℝ} (h : JetDensityInequalities C N e S κ j) (hT : IsOpen T) (hTS : T ⊆ S) :
    JetDensityInequalities C N e T κ j :=
  ((Fact.out : JetInequalitiesRestrictLocalLimit) C N κ e j S).1 h T hTS hT N le_rfl κ le_rfl

theorem LocalJetBounds.mono [Fact JetInequalitiesRestrictLocalLimit] {D : LocalConfiguration r s V} {ψ : RealFourSpace → W} {S T : Set RealFourSpace} {C : ℕ → ℝ → ℝ}
    {κ : ℝ} (h : LocalJetBounds P ρ D ψ S C κ) (hT : IsOpen T) (hTS : T ⊆ S) : LocalJetBounds P ρ D ψ T C κ where
  restrict_isSmooth := by
    have h0 := h.restrict_isSmooth
    cases h0
    constructor
    all_goals first
      | exact hT
      | assumption
      | (refine ContDiffOn.mono ?_ hTS; assumption)
      | exact ‹Frame.IsSmoothOn _ _›.mono hT hTS
      | exact ⟨hT, ‹Frame.IsSmoothOn _ _›.contDiffOn.mono hTS,
          fun y hy => ‹Frame.IsSmoothOn _ _›.isInvertible y (hTS hy)⟩
      | (intro y hy; apply_assumption; exact hTS hy)
  contDiffOn_section := h.contDiffOn_section.mono hTS
  jetDensityInequalities N := jetDensityInequalities_of_subset (h.jetDensityInequalities N) hT hTS
  integrableOn_fieldStrengthNormSq := h.integrableOn_fieldStrengthNormSq.mono_set hTS
  integral_fieldStrengthNormSq_le := le_trans (setIntegral_mono_set h.integrableOn_fieldStrengthNormSq (ae_of_all _ fun y =>
    (show (0 : ℝ) ≤ D.fieldStrengthNormSq y by
      simp only [LocalConfiguration.fieldStrengthNormSq, LocalConfiguration.fieldStrengthComponent]
      first
      | positivity
      | exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _))
    hTS.eventuallyLE) h.integral_fieldStrengthNormSq_le
  norm_spinor_le y hy := h.norm_spinor_le y (hTS hy)
  norm_section_le y hy := h.norm_section_le y (hTS hy)
  norm_selfDualFieldStrength_le y hy := h.norm_selfDualFieldStrength_le y (hTS hy)
  jetNormSq_le_fieldSpinorJetNormSq y hy := h.jetNormSq_le_fieldSpinorJetNormSq y (hTS hy)
  norm_sumCovariantDerivSq_le y hy := h.norm_sumCovariantDerivSq_le y (hTS hy)

theorem LocalJetBounds.scale_nonneg {D : LocalConfiguration r s V} {ψ : RealFourSpace → W} {S : Set RealFourSpace} {C : ℕ → ℝ → ℝ} {κ : ℝ}
    (h : LocalJetBounds P ρ D ψ S C κ) : 0 ≤ κ := (h.jetDensityInequalities 0).scale_nonneg

theorem LocalJetBounds.coupledFieldSystemOn_of_subset [Fact JetInequalitiesRestrictLocalLimit] {D : LocalConfiguration r s V} {ψ : RealFourSpace → W} {S T : Set RealFourSpace} {C : ℕ → ℝ → ℝ}
    {κ : ℝ} (h : LocalJetBounds P ρ D ψ S C κ) (hρ : IsSkewAdjointRepresentation ρ) (hT : IsOpen T) (hTS : T ⊆ S) :
    CoupledFieldSystemOn (fun _ : Fin 4 => (0 : TrivialFieldSpace →L[ℝ] TrivialFieldSpace)) C κ D.frame T D.potential (associatedConnection ρ D.potential) ψ (0 : Connection TrivialFieldSpace)
      (0 : RealFourSpace → TrivialFieldSpace) (fieldSpinorJetNormSq ρ D.frame D.potential ψ) where
  jetDensityInequalities := jetDensityInequalities_of_subset (h.jetDensityInequalities 1) hT hTS
  contDiffOn_potential := h.restrict_isSmooth.potential_contDiffOn.mono hTS
  isMetricOn_connection := associatedConnection_isMetricOn hρ (h.restrict_isSmooth.potential_contDiffOn.mono hTS)
  isMetricOn_spinorConnection := ⟨contDiffOn_const, fun x _ i v w => by simp⟩
  contDiffOn_section := h.contDiffOn_section.mono hTS
  contDiffOn_spinor := contDiffOn_const
  energyDensity_eq y _ := by rw [fieldSpinorJetNormSq_zero_eq]; simp [LocalConfiguration.fieldStrengthNormSq, LocalConfiguration.fieldStrengthComponent]
  pointwise_norm_bounds y hy := by
    have hk := h.scale_nonneg
    refine ⟨h.norm_selfDualFieldStrength_le y (hTS hy), h.norm_section_le y (hTS hy), h.norm_sumCovariantDerivSq_le y (hTS hy), ?_, ?_⟩
    · rw [trivialFieldSpace_eq_zero (covariantFirstOrderOperator D.frame (0 : Connection TrivialFieldSpace) (fun _ : Fin 4 => (0 : TrivialFieldSpace →L[ℝ] TrivialFieldSpace)) (0 : RealFourSpace → TrivialFieldSpace) y),
        norm_zero]
      positivity
    · rw [trivialFieldSpace_eq_zero (sumCovariantDerivSq D.frame (0 : Connection TrivialFieldSpace) (0 : RealFourSpace → TrivialFieldSpace) y), norm_zero]
      positivity

def LocallyEventuallyJetBounds (P : QuaternionicRepresentation r s V) (ρ : InfinitesimalGaugeAlgebra r s →L[ℝ] W →L[ℝ] W) (l : Filter ι) (D : ι → LocalConfiguration r s V)
    (ψ : ι → RealFourSpace → W) (U : Set RealFourSpace) : Prop :=
  ∀ x ∈ U, ∃ R > 0, ∃ (C : ℕ → ℝ → ℝ) (κ : ℝ), ∀ᶠ n in l, LocalJetBounds P ρ (D n) (ψ n) (ball x R) C κ

variable {l : Ultrafilter ι} {D : ι → LocalConfiguration r s V} {ψ : ι → RealFourSpace → W} {U : Set RealFourSpace} {e' : Frame}

theorem exists_ball_localJetBounds_frameBoundedOn [Fact TendstoSmoothLocallyProperties] [Fact JetInequalitiesRestrictLocalLimit] (hH : LocallyEventuallyJetBounds P ρ (l : Filter ι) D ψ U)
    (he' : e'.IsSmoothOn U) (hcv : TendstoSmoothLocally (l : Filter ι) U (fun n => (D n).frame) e') {x : RealFourSpace}
    (hx : x ∈ U) : ∃ R > 0, R ≤ 1 ∧ closedBall x R ⊆ U ∧ ∃ (C : ℕ → ℝ → ℝ) (κ K : ℝ),
      ∀ᶠ n in (l : Filter ι), LocalJetBounds P ρ (D n) (ψ n) (ball x R) C κ ∧ FrameBoundedOn (D n).frame (ball x R) 2 K := by
  obtain ⟨ρ1, h1, C, κ, hH1⟩ := hH x hx
  obtain ⟨ρ4, h4, hsub4⟩ := Metric.isOpen_iff.1 he'.isOpen x hx
  obtain ⟨Ei, hEi⟩ := he'.isInvertible x hx
  have hc : ContinuousAt ContinuousLinearMap.inverse (e' x) := by
    have h0 := (contDiffAt_map_inverse (n := 0) Ei).continuousAt
    rwa [hEi] at h0
  obtain ⟨δ, hδ, hδc⟩ := Metric.continuousAt_iff.1 hc 1 one_pos
  have hce : ContinuousAt e' x := he'.contDiffOn.continuousOn.continuousAt (he'.isOpen.mem_nhds hx)
  obtain ⟨ρ5, h5, hc5⟩ := Metric.continuousAt_iff.1 hce (δ / 2) (by positivity)
  obtain ⟨ρ6, h6, hcv6⟩ := hcv.tendsto_iteratedFDeriv x hx 0
  have hev6 := hcv6 (δ / 4) (by positivity)
  obtain ⟨m, hm0, m1, m2, m4, m5, m6⟩ : ∃ m, 0 < m ∧ m ≤ ρ1 ∧ m ≤ 1 ∧ m ≤ ρ4 ∧ m ≤ ρ5 ∧ m ≤ ρ6 :=
    ⟨min (min (min ρ1 1) ρ4) (min ρ5 ρ6), by positivity, by simp, by simp, by simp, by simp,
      by simp⟩
  set R := m / 2 with hR
  have hR0 : 0 < R := by positivity
  have hb1 : ball x R ⊆ ball x ρ1 := ball_subset_ball (by linarith)
  have hsub : closedBall x R ⊆ U := (closedBall_subset_ball (by linarith)).trans hsub4
  have hev : ∀ᶠ n in (l : Filter ι), LocalJetBounds P ρ (D n) (ψ n) (ball x R) C κ :=
    hH1.mono fun n hn => hn.mono isOpen_ball hb1
  have hinv : ∀ᶠ n in (l : Filter ι), ∀ y ∈ ball x R,
      ‖((D n).frame y).inverse‖ ≤ ‖(e' x).inverse‖ + 1 := by
    filter_upwards [hev6] with n hn6
    intro y hy
    have hy6 : y ∈ ball x ρ6 := ball_subset_ball (by linarith) hy
    have hd1 : dist ((D n).frame y) (e' y) ≤ δ / 4 := by
      have := hn6.2 0 le_rfl y hy6
      rwa [norm_iteratedFDeriv_zero_sub_eq, ← dist_eq_norm] at this
    have hd2 : dist (e' y) (e' x) < δ / 2 := hc5 (lt_of_lt_of_le (mem_ball.1 hy) (by linarith))
    have hd : dist ((D n).frame y) (e' x) < δ := by
      have := dist_triangle ((D n).frame y) (e' y) (e' x); linarith
    have h := hδc hd
    rw [dist_eq_norm] at h
    have := norm_le_norm_add_norm_sub' ((D n).frame y).inverse (e' x).inverse
    linarith
  have hboth := (hev.and hinv).mono fun n hn => And.intro hn.1.restrict_isSmooth.frame_isSmoothOn hn.2
  have hcpt : IsCompact (closedBall x R) := isCompact_closedBall x R
  have hbc : ball x R ⊆ closedBall x R := ball_subset_closedBall
  have hfr : UniformlyBoundedFrames (l : Filter ι) (fun _ => ball x R) (fun n => (D n).frame) := by
    first
    | exact (Fact.out : TendstoSmoothLocallyProperties) hcv hsub hboth
    | exact (Fact.out : TendstoSmoothLocallyProperties) hcv hcpt hsub hboth
    | (apply (Fact.out : TendstoSmoothLocallyProperties) <;> first
        | assumption
        | exact hcv
        | exact hsub
        | exact hcpt
        | exact hboth
        | exact hbc
        | exact he')
    | exact?
  obtain ⟨K, hK⟩ := hfr 2
  exact ⟨R, hR0, by linarith, hsub, C, κ, K, (hev.and hK).mono fun n hn => ⟨hn.1, hn.2.2⟩⟩

end FieldSpinorConcentration
end MonopoleEquations
