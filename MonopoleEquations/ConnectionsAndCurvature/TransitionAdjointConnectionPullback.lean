import MonopoleEquations.ConnectionsAndCurvature.TransitionConnectionForms
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace TransitionConnectionCovariance
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem snd_snd_mem_unitary {z : SpinGaugeMonoid r s} (hz : z ∈ unitary (SpinGaugeMonoid r s)) : z.2.2 ∈ unitary (GaugeAmbientAlgebra r s) := by
  rw [Unitary.mem_iff] at hz ⊢
  exact ⟨congrArg (fun w => w.2.2) hz.1, congrArg (fun w => w.2.2) hz.2⟩

theorem exists_potential_eq_adjointAction_sub {e e' : Frame} {U U' : Set RealFourSpace} {ψ : RealFourSpace → RealFourSpace} {k : RealFourSpace → SpinGaugeMonoid r s}
    {A A' : GaugePotential r s} (h : IsTransition e U e' U' ψ k) (hA : ∀ x ∈ U, A x = transitionPotential e ψ k A' x) {x : RealFourSpace}
    (hx : x ∈ U) (i : Fin 4) :
    ∃ ξ : InfinitesimalGaugeAlgebra r s, InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ * (k x).2.2 = e.directionalDeriv i (fun y => (k y).2.2) x ∧
      A x i = InfinitesimalGaugeAlgebra.adjointAction (k x).2.2 (∑ j, SpinGaugeMonoid.frameChange k x (EuclideanSpace.single i 1) j • A' (ψ x) j) - ξ := by
  have he := h.isLocalIsometry.source_smoothOn
  have hkd : DifferentiableAt ℝ k x := he.differentiableAt h.contDiffOn hx
  have hgd : DifferentiableAt ℝ (fun y => (k y).2.2) x := hkd.snd.snd
  have hev : ∀ᶠ y in 𝓝 x, (k y).2.2 ∈ unitary (GaugeAmbientAlgebra r s) := by
    filter_upwards [he.isOpen.mem_nhds hx] with y hy using snd_snd_mem_unitary (h.mem_unitary y hy)
  have hsk : star (e.directionalDeriv i (fun y => (k y).2.2) x * star (k x).2.2) =
      -(e.directionalDeriv i (fun y => (k y).2.2) x * star (k x).2.2) :=
    (star_fderiv_mul_star_eq_neg_of_unitary hgd.hasFDerivAt hev (e.basisVector i x)).1
  have hg := snd_snd_mem_unitary (h.mem_unitary x hx)
  refine ⟨InfinitesimalGaugeAlgebra.ofGaugeAlgebra (e.directionalDeriv i (fun y => (k y).2.2) x * star (k x).2.2), ?_, ?_⟩
  · rw [InfinitesimalGaugeAlgebra.toGaugeAlgebra_ofGaugeAlgebra_of_star_eq_neg hsk, mul_assoc, Unitary.star_mul_self_of_mem hg, mul_one]
  · rw [hA x hx]
    simp only [transitionPotential, gaugeTransform, pullbackPotential, cotangentTensorMap_apply, ContinuousLinearMap.id_apply, SpinGaugeMonoid.gaugePart]
    rfl

theorem pullback_quaternionMul_add_infinitesimalAction (P : QuaternionicRepresentation r s V) (sp' : RealFourSpace → Fin 4 → ℍ) (A' : GaugePotential r s) (ψ : RealFourSpace → RealFourSpace)
    (O : RealFourSpace → (RealFourSpace →L[ℝ] RealFourSpace)) (x : RealFourSpace) (i : Fin 4) :
    Connection.pullback (fun y j => P.quaternionMul (sp' y j) + P.infinitesimalAction (A' y j)) ψ O x i =
      P.quaternionMul (∑ j, O x (EuclideanSpace.single i 1) j • sp' (ψ x) j) +
        P.infinitesimalAction (∑ j, O x (EuclideanSpace.single i 1) j • A' (ψ x) j) := by
  simp only [Connection.pullback, smul_add, Finset.sum_add_distrib, map_sum, map_smul]

theorem connection_transform_ring_identity {R : Type*} [Ring R] {QD G Qs ρξ Qsp ρAd Qa' ρA : R}
    (f1 : Qsp * Qs = Qs * Qa' - QD) (f2 : ρAd * Qs = Qs * ρAd) (f2' : ρξ * Qs = Qs * ρξ)
    (f3 : G * Qa' = Qa' * G) (f4 : G * ρA = ρAd * G) :
    QD * G + Qs * (ρξ * G) + (Qsp + (ρAd - ρξ)) * (Qs * G) = Qs * G * (Qa' + ρA) := by
  rw [← sub_eq_zero]
  have k : QD * G + Qs * (ρξ * G) + (Qsp + (ρAd - ρξ)) * (Qs * G) - Qs * G * (Qa' + ρA) =
      (Qsp * Qs - (Qs * Qa' - QD)) * G + (ρAd * Qs - Qs * ρAd) * G - (ρξ * Qs - Qs * ρξ) * G -
        Qs * (G * Qa' - Qa' * G) - Qs * (G * ρA - ρAd * G) := by noncomm_ring
  rw [k, f1, f2, f2', f3, f4]; simp

theorem isParallel_quaternionMul_add_infinitesimalAction (P : QuaternionicRepresentation r s V) (hP : P.IsQuaternionicUnitary) {e e' : Frame} {U U' : Set RealFourSpace} {ψ : RealFourSpace → RealFourSpace}
    {k : RealFourSpace → SpinGaugeMonoid r s} {A A' : GaugePotential r s} (h : IsTransition e U e' U' ψ k)
    (hA : ∀ x ∈ U, A x = transitionPotential e ψ k A' x) (σ : SpinGaugeMonoid r s →L[ℝ] ℍ) (sp sp' : RealFourSpace → Fin 4 → ℍ)
    (hu : ∀ x ∈ U, star (σ (k x)) * σ (k x) = 1)
    (hsp : ∀ x ∈ U, ∀ i, sp x i = σ (k x) * (∑ j, SpinGaugeMonoid.frameChange k x (EuclideanSpace.single i 1) j •
      sp' (ψ x) j) * star (σ (k x)) - e.directionalDeriv i (fun y => σ (k y)) x * star (σ (k x))) :
    IsParallel e U (Connection.pullback (fun y j => P.quaternionMul (sp' y j) + P.infinitesimalAction (A' y j)) ψ (SpinGaugeMonoid.frameChange k))
      (fun y j => P.quaternionMul (sp y j) + P.infinitesimalAction (A y j)) (fun x => P.quaternionMul (σ (k x)) * P.groupAction (k x).2.2) := by
  have he := h.isLocalIsometry.source_smoothOn
  have hact : Differentiable ℝ P.groupAction := hP.contDiff_groupAction.differentiable (by simp)
  refine ⟨((P.quaternionMul.contDiff.comp σ.contDiff).comp_contDiffOn h.contDiffOn).mul
    (hP.contDiff_groupAction.comp_contDiffOn ((contDiff_snd.comp contDiff_snd).comp_contDiffOn h.contDiffOn)),
    fun x hx i => ?_⟩
  obtain ⟨ξ, hξ, hAx⟩ := exists_potential_eq_adjointAction_sub h hA hx i
  have hkd : DifferentiableAt ℝ k x := he.differentiableAt h.contDiffOn hx
  have hsd : DifferentiableAt ℝ (fun y => σ (k y)) x := σ.differentiableAt.comp x hkd
  have hgd : DifferentiableAt ℝ (fun y => (k y).2.2) x := hkd.snd.snd
  have hg := snd_snd_mem_unitary (h.mem_unitary x hx)
  have hd : e.directionalDeriv i (fun x => P.quaternionMul (σ (k x)) * P.groupAction (k x).2.2) x =
      P.quaternionMul (e.directionalDeriv i (fun y => σ (k y)) x) * P.groupAction (k x).2.2 +
        P.quaternionMul (σ (k x)) * (P.infinitesimalAction ξ * P.groupAction (k x).2.2) := by
    rw [Frame.directionalDeriv_mul (f := fun y => P.quaternionMul (σ (k y))) (g := fun y => P.groupAction (k y).2.2)
      (P.quaternionMul.differentiableAt.comp x hsd) ((hact _).comp x hgd), Frame.directionalDeriv_continuousLinearMap P.quaternionMul hsd,
      Frame.directionalDeriv_comp (hact _) hgd, ← hξ, hP.fderiv_groupAction_left_mul]
  show e.directionalDeriv i (fun x => P.quaternionMul (σ (k x)) * P.groupAction (k x).2.2) x +
      (P.quaternionMul (sp x i) + P.infinitesimalAction (A x i)) ∘L (P.quaternionMul (σ (k x)) * P.groupAction (k x).2.2) =
    (P.quaternionMul (σ (k x)) * P.groupAction (k x).2.2) ∘L
      Connection.pullback (fun y j => P.quaternionMul (sp' y j) + P.infinitesimalAction (A' y j)) ψ (SpinGaugeMonoid.frameChange k) x i
  rw [← ContinuousLinearMap.mul_def, ← ContinuousLinearMap.mul_def, hd, hsp x hx i, hAx,
    pullback_quaternionMul_add_infinitesimalAction, map_sub P.infinitesimalAction]
  have f1 : P.quaternionMul (σ (k x) * (∑ j, SpinGaugeMonoid.frameChange k x (EuclideanSpace.single i 1) j • sp' (ψ x) j) *
      star (σ (k x)) - e.directionalDeriv i (fun y => σ (k y)) x * star (σ (k x))) * P.quaternionMul (σ (k x)) =
      P.quaternionMul (σ (k x)) * P.quaternionMul (∑ j, SpinGaugeMonoid.frameChange k x (EuclideanSpace.single i 1) j • sp' (ψ x) j) -
        P.quaternionMul (e.directionalDeriv i (fun y => σ (k y)) x) := by
    rw [← hP.quaternionMul_mul, sub_mul, mul_assoc _ (star (σ (k x))), hu x hx, mul_one,
      mul_assoc _ (star (σ (k x))), hu x hx, mul_one, map_sub, hP.quaternionMul_mul]
  exact connection_transform_ring_identity f1 (hP.infinitesimalAction_mul_quaternionMul_comm _ _) (hP.infinitesimalAction_mul_quaternionMul_comm _ _) (hP.groupAction_commute_quaternionMul _ _) (hP.groupAction_mul_infinitesimalAction hg _)

theorem isParallel_adjointConnection_pullback {e e' : Frame} {U U' : Set RealFourSpace} {ψ : RealFourSpace → RealFourSpace}
    {k : RealFourSpace → SpinGaugeMonoid r s} {A A' : GaugePotential r s} (h : IsTransition e U e' U' ψ k)
    (hA : ∀ x ∈ U, A x = transitionPotential e ψ k A' x) :
    IsParallel e U ((adjointConnection A').pullback ψ (SpinGaugeMonoid.frameChange k)) (adjointConnection A) fun x => InfinitesimalGaugeAlgebra.adjointAction (SpinGaugeMonoid.gaugePart k x) := by
  have he := h.isLocalIsometry.source_smoothOn
  refine ⟨InfinitesimalGaugeAlgebra.contDiff_adjointAction.comp_contDiffOn ((contDiff_snd.comp contDiff_snd).comp_contDiffOn
    h.contDiffOn), fun x hx i => ?_⟩
  obtain ⟨ξ, hξ, hAx⟩ := exists_potential_eq_adjointAction_sub h hA hx i
  have hkd : DifferentiableAt ℝ k x := he.differentiableAt h.contDiffOn hx
  have hgd : DifferentiableAt ℝ (fun y => (k y).2.2) x := hkd.snd.snd
  have hg := snd_snd_mem_unitary (h.mem_unitary x hx)
  have hd : e.directionalDeriv i (fun x => InfinitesimalGaugeAlgebra.adjointAction (SpinGaugeMonoid.gaugePart k x)) x = InfinitesimalGaugeAlgebra.bracket ξ * InfinitesimalGaugeAlgebra.adjointAction (k x).2.2 := by
    rw [show (fun x => InfinitesimalGaugeAlgebra.adjointAction (SpinGaugeMonoid.gaugePart k x)) = fun x => InfinitesimalGaugeAlgebra.adjointAction (k x).2.2 from rfl,
      Frame.directionalDeriv_comp (InfinitesimalGaugeAlgebra.contDiff_adjointAction.differentiable (by simp) _) hgd, ← hξ, InfinitesimalGaugeAlgebra.fderiv_adjointAction_toGaugeAlgebra_mul]
  have hpull : (adjointConnection A').pullback ψ (SpinGaugeMonoid.frameChange k) x i =
      InfinitesimalGaugeAlgebra.bracket (∑ j, SpinGaugeMonoid.frameChange k x (EuclideanSpace.single i 1) j • A' (ψ x) j) := by
    simp only [Connection.pullback, adjointConnection, map_sum, map_smul]
  have f4 : InfinitesimalGaugeAlgebra.adjointAction (k x).2.2 * InfinitesimalGaugeAlgebra.bracket (∑ j, SpinGaugeMonoid.frameChange k x (EuclideanSpace.single i 1) j • A' (ψ x) j) =
      InfinitesimalGaugeAlgebra.bracket (InfinitesimalGaugeAlgebra.adjointAction (k x).2.2 (∑ j, SpinGaugeMonoid.frameChange k x (EuclideanSpace.single i 1) j • A' (ψ x) j)) *
        InfinitesimalGaugeAlgebra.adjointAction (k x).2.2 := ContinuousLinearMap.ext fun ζ => by
    rw [ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply, InfinitesimalGaugeAlgebra.adjointAction_bracket_of_mem_unitary hg]
  show e.directionalDeriv i (fun x => InfinitesimalGaugeAlgebra.adjointAction (SpinGaugeMonoid.gaugePart k x)) x + InfinitesimalGaugeAlgebra.bracket (A x i) ∘L InfinitesimalGaugeAlgebra.adjointAction (k x).2.2 =
    InfinitesimalGaugeAlgebra.adjointAction (k x).2.2 ∘L (adjointConnection A').pullback ψ (SpinGaugeMonoid.frameChange k) x i
  rw [← ContinuousLinearMap.mul_def, ← ContinuousLinearMap.mul_def, hd, hpull, hAx, map_sub, f4]
  noncomm_ring

end TransitionConnectionCovariance
end MonopoleEquations
