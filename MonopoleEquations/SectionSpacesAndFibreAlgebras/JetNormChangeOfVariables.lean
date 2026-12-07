import MonopoleEquations.SectionSpacesAndFibreAlgebras.AtlasJetNormScale
open scoped Topology ContDiff
open MeasureTheory Set Filter
noncomputable section
namespace MonopoleEquations
namespace JetNormChartComparison

theorem jetNorm_nonneg {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] (k : ℕ) (f : RealFourSpace → A)
    (x : RealFourSpace) : 0 ≤ jetNormSq k f x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem integralJetNormSq_nonneg {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] (K : Set RealFourSpace) (k : ℕ)
    (f : RealFourSpace → A) : 0 ≤ integralJetNormSq K k f :=
  integral_nonneg fun x => jetNorm_nonneg k f x

theorem jetNormSq_congr {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {f g : RealFourSpace → A} {x : RealFourSpace}
    (h : f =ᶠ[𝓝 x] g) (k : ℕ) : jetNormSq k f x = jetNormSq k g x := by
  unfold jetNormSq
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [(h.iteratedFDeriv (𝕜 := ℝ) j).eq_of_nhds]

theorem continuousOn_jetNormSq [Fact LocalJetEstimates] {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] {U : Set RealFourSpace} (hU : IsOpen U) {f : RealFourSpace → W} (hf : ContDiffOn ℝ ∞ f U)
    (k : ℕ) : ContinuousOn (jetNormSq k f) U :=
  (((Fact.out : LocalJetEstimates) W W W ∅ U k isCompact_empty hU (empty_subset _)).2.2.2.2 f f hf hf).1

theorem exists_setIntegral_comp_le_mul_setIntegral {ψ φ : RealFourSpace → RealFourSpace} {V L Kb : Set RealFourSpace} (hV : IsOpen V) (hφ : ContDiffOn ℝ ∞ φ V)
    (hL : IsCompact L) (hψ : ContinuousOn ψ L) (hKb : IsCompact Kb)
    (hmap : ∀ x ∈ L, ψ x ∈ V ∩ Kb) (hinv : ∀ x ∈ L, φ (ψ x) = x) :
    ∃ M, 0 ≤ M ∧ ∀ h : RealFourSpace → ℝ, (∀ y, 0 ≤ h y) → ContinuousOn h Kb →
      ∫ x in L, h (ψ x) ≤ M * ∫ y in Kb, h y := by
  have hs : IsCompact (ψ '' L) := hL.image_of_continuousOn hψ
  have hsV : ψ '' L ⊆ V := by rintro _ ⟨x, hx, rfl⟩; exact (hmap x hx).1
  have hsK : ψ '' L ⊆ Kb := by rintro _ ⟨x, hx, rfl⟩; exact (hmap x hx).2
  have himg : φ '' (ψ '' L) = L := by
    ext x; constructor
    · rintro ⟨y, ⟨x', hx', rfl⟩, rfl⟩; rw [hinv x' hx']; exact hx'
    · intro hx; exact ⟨ψ x, ⟨x, hx, rfl⟩, hinv x hx⟩
  have hinj : InjOn φ (ψ '' L) := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨x', hx', rfl⟩ h
    rw [hinv x hx, hinv x' hx'] at h; rw [h]
  have hder : ∀ y ∈ ψ '' L, HasFDerivWithinAt φ (fderiv ℝ φ y) (ψ '' L) y := fun y hy =>
    ((hφ.differentiableOn (by simp) y (hsV hy)).differentiableAt
      (hV.mem_nhds (hsV hy))).hasFDerivAt.hasFDerivWithinAt
  have hdet : ContinuousOn (fun y => |(fderiv ℝ φ y).det|) V :=
    (ContinuousLinearMap.continuous_det.comp_continuousOn
      (hφ.continuousOn_fderiv_of_isOpen hV (by simp))).abs
  obtain ⟨M, hM⟩ := hs.exists_bound_of_continuousOn (hdet.mono hsV)
  refine ⟨max M 0, le_max_right _ _, fun h h0 hh => ?_⟩
  have e1 := integral_image_eq_integral_abs_det_fderiv_smul volume hs.measurableSet hder hinj
    (fun x => h (ψ x))
  rw [himg] at e1
  have e2 : ∫ y in ψ '' L, |(fderiv ℝ φ y).det| • h (ψ (φ y)) =
      ∫ y in ψ '' L, |(fderiv ℝ φ y).det| * h y := by
    refine setIntegral_congr_fun hs.measurableSet fun y hy => ?_
    obtain ⟨x, hx, rfl⟩ := hy
    simp [hinv x hx]
  rw [e1, e2]
  have i1 : IntegrableOn (fun y => |(fderiv ℝ φ y).det| * h y) (ψ '' L) :=
    ((hdet.mono hsV).mul (hh.mono hsK)).integrableOn_compact hs
  have i2 : IntegrableOn (fun y => max M 0 * h y) (ψ '' L) :=
    (continuousOn_const.mul (hh.mono hsK)).integrableOn_compact hs
  calc ∫ y in ψ '' L, |(fderiv ℝ φ y).det| * h y ≤ ∫ y in ψ '' L, max M 0 * h y :=
        setIntegral_mono_on i1 i2 hs.measurableSet fun y hy =>
          mul_le_mul_of_nonneg_right ((show |(fderiv ℝ φ y).det| ≤ M by simpa using hM y hy).trans (le_max_left _ _)) (h0 y)
    _ = max M 0 * ∫ y in ψ '' L, h y := integral_const_mul _ _
    _ ≤ max M 0 * ∫ y in Kb, h y :=
        mul_le_mul_of_nonneg_left (setIntegral_mono_set (hh.integrableOn_compact hKb)
          (ae_of_all _ fun y => h0 y) hsK.eventuallyLE) (le_max_right _ _)

end JetNormChartComparison
end MonopoleEquations
