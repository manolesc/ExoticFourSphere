import MonopoleEquations.BubblingCompactness.InducedConnectionFrameConvergence
open scoped ContDiff Topology RealInnerProductSpace
open Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace InducedConnectionSectionLimits
open SmoothLocalConvergenceGaugeFields

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {P : QuaternionicRepresentation r s V}
  {ι : Type} {l : Ultrafilter ι} {D : ι → LocalConfiguration r s V} {g : ι → RealFourSpace → GaugeAmbientAlgebra r s} {D' : LocalConfiguration r s V}
  {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {act : GaugeAmbientAlgebra r s → W →L[ℝ] W} {ψ : ι → RealFourSpace → W}

def LocallyUniformlyBoundedJets (l : Ultrafilter ι) (D : ι → LocalConfiguration r s V) (act : GaugeAmbientAlgebra r s → W →L[ℝ] W) (ψ : ι → RealFourSpace → W)
    (U : Set RealFourSpace) : Prop :=
  ∀ x ∈ U, ∃ ρ > 0, ∀ k, ∃ C : ℝ, ∀ᶠ n in (l : Filter ι), ContDiffOn ℝ ∞ (ψ n) (ball x ρ) ∧
    ∀ I : List (Fin 4), I.length ≤ k → ∀ y ∈ ball x ρ, ‖iteratedCovariantDerivAlong (D n).frame (inducedConnection act (D n).potential) I (ψ n) y‖ ≤ C

theorem isSmooth_restrict_mono {D : LocalConfiguration r s V} {S S' : Set RealFourSpace} (h : (D.restrict S).IsSmooth) (hS' : IsOpen S')
    (hs : S' ⊆ S) : (D.restrict S').IsSmooth :=
  ⟨Frame.IsSmoothOn.mono h.frame_isSmoothOn hS' hs, h.potential_contDiffOn.mono hs, h.spinor_contDiffOn.mono hs⟩

theorem isSmoothUnitaryOn_mono {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {u : E → GaugeAmbientAlgebra r s}
    {S S' : Set E} (h : IsSmoothUnitaryOn u S) (hs : S' ⊆ S) : IsSmoothUnitaryOn u S' :=
  ⟨h.contDiffOn.mono hs, fun y hy => h.mem_unitary y (hs hy)⟩

theorem exists_closedBall_uniform_bounds (hG : ConvergesAfterGauge P (l : Filter ι) D g D') (hψ : LocallyUniformlyBoundedJets l D act ψ D'.domain) {x : RealFourSpace}
    (hx : x ∈ D'.domain) : ∃ ρ > 0, closedBall x ρ ⊆ D'.domain ∧
      (∀ᶠ n in (l : Filter ι), ((D n).restrict (ball x ρ)).IsSmooth ∧ IsSmoothUnitaryOn (g n) (ball x ρ)) ∧
      ∀ k, ∃ C : ℝ, ∀ᶠ n in (l : Filter ι), ContDiffOn ℝ ∞ (ψ n) (ball x ρ) ∧
        ∀ I : List (Fin 4), I.length ≤ k → ∀ y ∈ ball x ρ,
          ‖iteratedCovariantDerivAlong (D n).frame (inducedConnection act (D n).potential) I (ψ n) y‖ ≤ C := by
  obtain ⟨ρ₁, h₁, hok⟩ := hG.eventuallySmoothLocally x hx
  obtain ⟨ρ₂, h₂, hun⟩ := hG.eventuallyUnitaryLocally x hx
  obtain ⟨ρ₃, h₃, hj⟩ := hψ x hx
  obtain ⟨ρ₄, h₄, hsub⟩ := Metric.isOpen_iff.1 hG.frame_isSmoothOn.isOpen x hx
  set ρ := min (min ρ₁ ρ₂) (min ρ₃ (ρ₄ / 2)) with hρ
  have hρ0 : 0 < ρ := lt_min (lt_min h₁ h₂) (lt_min h₃ (by linarith))
  have s1 : ball x ρ ⊆ ball x ρ₁ := ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _))
  have s2 : ball x ρ ⊆ ball x ρ₂ := ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _))
  have s3 : ball x ρ ⊆ ball x ρ₃ := ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _))
  have s4 : ρ ≤ ρ₄ / 2 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨ρ, hρ0, (closedBall_subset_ball (by linarith)).trans hsub, ?_, fun k => ?_⟩
  · filter_upwards [hok, hun] with n h1 h2
    exact ⟨isSmooth_restrict_mono h1 isOpen_ball s1, isSmoothUnitaryOn_mono h2 s2⟩
  · obtain ⟨C, hC⟩ := hj k
    exact ⟨C, hC.mono fun n hn => ⟨hn.1.mono s3, fun I hI y hy => hn.2 I hI y (s3 hy)⟩⟩

def gaugeTransformedSection (act : GaugeAmbientAlgebra r s → W →L[ℝ] W) (g : ι → RealFourSpace → GaugeAmbientAlgebra r s) (ψ : ι → RealFourSpace → W) (n : ι) (x : RealFourSpace) : W :=
  act (g n x) (ψ n x)

theorem norm_iteratedCovariantDerivAlong_gaugeTransformedSection [Fact CurvatureGaugeCovariant] (h : IsSmoothUnitaryAction act) {B : Set RealFourSpace} {n : ι} (hok : ((D n).restrict B).IsSmooth)
    (hg : IsSmoothUnitaryOn (g n) B) (hψ : ContDiffOn ℝ ∞ (ψ n) B) (I : List (Fin 4)) :
    ∀ y ∈ B, ‖iteratedCovariantDerivAlong (D n).frame (inducedConnection act ((D n).applyGaugeTransform P (g n)).potential) I (gaugeTransformedSection act g ψ n) y‖ =
      ‖iteratedCovariantDerivAlong (D n).frame (inducedConnection act (D n).potential) I (ψ n) y‖ := by
  intro y hy
  have he : (D n).frame.IsSmoothOn B := hok.frame_isSmoothOn
  have hA : ContDiffOn ℝ ∞ (D n).potential B := hok.potential_contDiffOn
  have hgd := ((Fact.out : CurvatureGaugeCovariant) r s (D n).frame B (D n).potential (g n) he hA hg).2.2.1
  rw [show ((D n).applyGaugeTransform P (g n)).potential = gaugeTransform (D n).frame (g n) (D n).potential from rfl]
  rw [show gaugeTransformedSection act g ψ n = fun y => act (g n y) (ψ n y) from rfl]
  rw [iteratedCovariantDerivAlong_inducedConnection_action h he hA hg hgd hψ I hy]
  exact (h.isometry_and_mul_of_mem_unitary _ (hg.mem_unitary y hy)).1 _

end InducedConnectionSectionLimits
end MonopoleEquations
