import MonopoleEquations.BubblingCompactness.FiniteRemovableSetExtension
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace LocalConfigurationLimit

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {P : QuaternionicRepresentation r s V} {ι : Type} {l : Ultrafilter ι}

theorem fderiv_action_at_one_eq_associatedConnection {Gp : GaugeAmbientAlgebra r s → DeformationDomainFiber r s V →L[ℝ] DeformationDomainFiber r s V} {Lp : InfinitesimalGaugeAlgebra r s →L[ℝ] DeformationDomainFiber r s V →L[ℝ] DeformationDomainFiber r s V}
    (hact : IsSmoothOrthogonalAction Gp Lp) (A : GaugePotential r s) :
    (fun y i => fderiv ℝ Gp 1 (InfinitesimalGaugeAlgebra.toGaugeAlgebra (A y i))) = associatedConnection Lp A := by
  funext y i; exact hact.fderiv_one_eq _

theorem exists_contDiffOn_tendstoSmoothLocally_gaugeAction [Fact AssociatedSectionConverges] [Fact GaugeInvariantsConverge] [Fact TendstoSmoothLocallyProperties] (hP : P.IsQuaternionicUnitary)
    {Gp : GaugeAmbientAlgebra r s → DeformationDomainFiber r s V →L[ℝ] DeformationDomainFiber r s V} {Lp : InfinitesimalGaugeAlgebra r s →L[ℝ] DeformationDomainFiber r s V →L[ℝ] DeformationDomainFiber r s V}
    (hact : IsSmoothOrthogonalAction Gp Lp) (hGp : ∀ g u, Gp g u = P.positiveGaugeAction g u) (D : ι → LocalConfiguration r s V) (g : ι → RealFourSpace → GaugeAmbientAlgebra r s)
    {U0 Z : Set RealFourSpace} (hU0 : IsOpen U0) (hZ : Z.Finite) (hZU : Z ⊆ U0) (e' : Frame) (A' : GaugePotential r s) (Φ' : RealFourSpace → V)
    (he' : e'.IsSmoothOn U0) (hA' : ContDiffOn ℝ ∞ A' U0) (hGC : ConvergesAfterGauge P l D g ⟨U0 \ Z, e', A', Φ'⟩)
    (u : ι → RealFourSpace → DeformationDomainFiber r s V)
    (hb1 : ∀ x ∈ U0 \ Z, ∃ ρ > 0, ∀ k, ∃ C : ℝ, ∀ᶠ i in (l : Filter ι),
      ContDiffOn ℝ ∞ (u i) (ball x ρ) ∧ ∀ I : List (Fin 4), I.length ≤ k → ∀ y ∈ ball x ρ,
        ‖iteratedCovariantDerivAlong (D i).frame (associatedConnection Lp (D i).potential) I (u i) y‖ ≤ C)
    (hb2 : ∀ z0 ∈ Z, ∃ ρ > 0, ∀ I : List (Fin 4), ∃ C : ℝ, ∀ y ∈ ball z0 ρ \ {z0},
      ∀ᶠ i in (l : Filter ι), ‖iteratedCovariantDerivAlong (D i).frame (associatedConnection Lp (D i).potential) I (u i) y‖ ≤ C) :
    ∃ F : RealFourSpace → DeformationDomainFiber r s V, ContDiffOn ℝ ∞ F U0 ∧
      TendstoSmoothLocally (l : Filter ι) (U0 \ Z) (fun i x => P.positiveGaugeAction (g i x) (u i x)) F := by
  have hEF := (Fact.out : AssociatedSectionConverges) r s V P (fun _ => 0) hP ι l
  have hGI := (Fact.out : GaugeInvariantsConverge) r s V P (fun _ => 0) hP ι l
  obtain ⟨ψ', hconv, -, -⟩ := hEF D g _ (DeformationDomainFiber r s V) Gp u hGC hact.contDiff hact.map_one hact.norm_apply_and_map_mul_of_mem_unitary
    (by simpa only [fderiv_action_at_one_eq_associatedConnection hact] using hb1)
  have hconv' : TendstoSmoothLocally (l : Filter ι) (U0 \ Z) (fun i x => P.positiveGaugeAction (g i x) (u i x)) ψ' :=
    hconv.congr_of_forall_eq (fun i x => hGp _ _) (fun _ => rfl)
  have hloc : ∀ z0 ∈ Z, ∃ ε > 0, ball z0 ε ⊆ U0 ∧ ∃ h : RealFourSpace → DeformationDomainFiber r s V, ContDiffOn ℝ ∞ h (ball z0 ε) ∧
      EqOn h ψ' (ball z0 ε \ {z0}) := by
    intro z0 hz0
    obtain ⟨ε1, hε1, hball⟩ := Metric.isOpen_iff.1 hU0 z0 (hZU hz0)
    obtain ⟨ε, hε, hle, hsep⟩ := exists_ball_inter_finite_subset_singleton hZ hε1
    obtain ⟨ρ2, hρ2, hb2'⟩ := hb2 z0 hz0
    have hO : ball z0 (min ε ρ2) ⊆ U0 :=
      (ball_subset_ball ((min_le_left _ _).trans hle)).trans hball
    have hsub : ball z0 (min ε ρ2) \ {z0} ⊆ U0 \ Z := fun y hy =>
      ⟨hO hy.1, fun hyZ => hy.2 (hsep y (ball_subset_ball (min_le_left _ _) hy.1) hyZ)⟩
    have hopen : IsOpen (ball z0 (min ε ρ2) \ {z0}) := isOpen_ball.sdiff isClosed_singleton
    obtain ⟨-, -, hres, -⟩ := hGI D g _ hGC
    have hGC2 := hres _ hsub hopen
    obtain ⟨ψ'', hconv2, -, hext⟩ := hEF D g _ (DeformationDomainFiber r s V) Gp u hGC2 hact.contDiff hact.map_one hact.norm_apply_and_map_mul_of_mem_unitary
      (by simpa only [fderiv_action_at_one_eq_associatedConnection hact, LocalConfiguration.restrict] using fun x (hx : x ∈ ball z0 (min ε ρ2) \ {z0}) => hb1 x (hsub hx))
    obtain ⟨h, hh, hhe⟩ := hext (ball z0 (min ε ρ2)) z0 isOpen_ball rfl
      (isSmoothOn_mono he' isOpen_ball hO) (hA'.mono hO)
      ⟨ρ2, hρ2, by simpa only [fderiv_action_at_one_eq_associatedConnection hact] using hb2'⟩
    have hconv2' : TendstoSmoothLocally (l : Filter ι) (ball z0 (min ε ρ2) \ {z0})
        (fun i x => P.positiveGaugeAction (g i x) (u i x)) ψ'' := hconv2.congr_of_forall_eq (fun i x => hGp _ _) (fun _ => rfl)
    refine ⟨min ε ρ2, lt_min hε hρ2, hO, h, hh, fun y hy => ?_⟩
    rw [hhe hy]; exact tendstoSmoothLocally_unique hconv2' (hconv'.mono hsub hopen) hy
  obtain ⟨F, hF, hFe⟩ := exists_contDiffOn_extension_of_finite_removable hU0 hZ hconv'.contDiffOn hloc
  exact ⟨F, hF, tendstoSmoothLocally_congr hconv' fun x hx => (hFe hx).symm⟩

end LocalConfigurationLimit
end MonopoleEquations
