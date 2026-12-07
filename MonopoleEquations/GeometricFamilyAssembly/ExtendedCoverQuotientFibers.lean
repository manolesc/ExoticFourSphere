import MonopoleEquations.GeometricFamilyAssembly.QuotientFiberCardinality
open scoped ContDiff Topology Real ComplexConjugate Manifold
open Set Filter
noncomputable section
namespace MonopoleEquations
open FourManifoldQuotient
namespace BranchedCoverQuotientCharts
open BubbleGluing

lemma evenCoordsToComplex_angleShift (a b : ℝ) (x : RealFourSpace) : TubeModelGeometry.evenCoordsToComplex (TubeModelGeometry.angleShift a b x) = TubeModelGeometry.evenCoordsToComplex x := by
  apply Complex.ext <;> simp [TubeModelGeometry.evenCoordsToComplex]
lemma evenCoordsToComplex_negPlaneInvolution (x : RealFourSpace) : TubeModelGeometry.evenCoordsToComplex (TubeModelGeometry.negPlaneInvolution x) = -TubeModelGeometry.evenCoordsToComplex x := by
  apply Complex.ext <;> simp [TubeModelGeometry.evenCoordsToComplex]

lemma norm_fillingGluingMap_snd (A : Matrix (Fin 2) (Fin 2) ℤ) (p : CircleProdCircle × ℂ) : ‖(fillingGluingMap A p).2‖ = ‖p.2‖ := by
  simp [fillingGluingMap, Circle.norm_coe]

lemma norm_branchedCoverMap_snd (y : RealFourSpace) : ‖(TubeModelGeometry.branchedCoverMap y).2‖ = evenCoordsNorm y ^ 2 / TubeModelGeometry.invTubeRadius ^ 2 := by
  have r0p := invTubeRadius_pos
  simp only [TubeModelGeometry.branchedCoverMap, TubeModelGeometry.adaptedChartMap, evenCoordsNorm, norm_pow, norm_div, Complex.norm_real, Real.norm_of_nonneg r0p.le]
  ring

section
variable {c : ConstantChoice} {g : GluingData} {X' : ExtendedCollar g} {C₀ C R η : ℝ} (G : CollarGeometry c g X' C₀ C R η)
  {Y : Type} [TopologicalSpace Y] [ChartedSpace RealFourSpace Y] [ClosedFourManifold Y] (M : QuotientModel g X'.collar Y)
  {A : Matrix (Fin 2) (Fin 2) ℤ} {S : Type} [TopologicalSpace S] [ChartedSpace RealFourSpace S] (Fl : QuotientFilling M.tubularInvolution A S)

include G in
lemma quotientMap_extendedCoverMap_eq_iff_isDeckOrFoldRelated (hPi : ExtendedCoverMapProperties) (hZ : ExtendedCoverCoordsPropertiesHold) (hg : g.IsAdmissible) (x : RealFourSpace)
    (hx : x ∈ G.chartDomain ∨ ∃ y ∈ prongChartDomain, TubeModelGeometry.evenCoordsToComplex y ≠ 0 ∧ x = X'.collarChart y) :
    expChart x ∈ g.extendedCoverDomain ∧ M.tubularInvolution.involution (M.extendedCoverMap (expChart x)) ≠ M.extendedCoverMap (expChart x) ∧ ∀ x', expChart x' ∈ g.extendedCoverDomain →
      (IsDeckOrFoldRelated g x x' → Fl.quotientMap (M.extendedCoverMap (expChart x)) = Fl.quotientMap (M.extendedCoverMap (expChart x'))) ∧
      (M.tubularInvolution.involution (M.extendedCoverMap (expChart x')) ≠ M.extendedCoverMap (expChart x') → Fl.quotientMap (M.extendedCoverMap (expChart x)) = Fl.quotientMap (M.extendedCoverMap (expChart x')) → IsDeckOrFoldRelated g x x') := by
  have hdom : expChart x ∈ g.extendedCoverDomain := by
    rcases hx with hx | ⟨y, hy, -, rfl⟩
    · obtain ⟨a, ha, -⟩ := G.exists_hasExtendedCoverCoords_depth_gt x hx; exact ⟨a, ha⟩
    · obtain ⟨a, ha, -⟩ := G.exists_hasExtendedCoverCoords_not_mem_modelFrameRegion y hy; exact ⟨a, ha⟩
  have hnf : M.tubularInvolution.involution (M.extendedCoverMap (expChart x)) ≠ M.extendedCoverMap (expChart x) := by
    intro h
    obtain ⟨y₀, hy₀, hpz0, hp⟩ := exists_eq_extendedCoverMap_of_involution_eq_self X' M hPi hg _ h
    have dom0 : expChart (X'.collarChart y₀) ∈ g.extendedCoverDomain := by
      obtain ⟨a, ha, -⟩ := G.exists_hasExtendedCoverCoords_not_mem_modelFrameRegion y₀ hy₀; exact ⟨a, ha⟩
    have hdeck := (extendedCoverMap_expChart_eq_iff_isDeckRelated M hPi hg dom0 hdom).1 hp.symm
    rcases hx with hx | ⟨y, hy, hpz, rfl⟩
    · have := G.evenCoordsNorm_gt_of_isDeckOrFoldRelated x hx y₀ hy₀ (Or.inl hdeck)
      simp [evenCoordsNorm, hpz0] at this
      linarith
    · obtain ⟨a, b, h | h⟩ := (isDeckOrFoldRelated_collarChart_iff X' hy₀ hy).1 (Or.inl hdeck)
      · apply hpz; rw [h, evenCoordsToComplex_angleShift, hpz0]
      · apply hpz; rw [h, evenCoordsToComplex_angleShift, evenCoordsToComplex_negPlaneInvolution, hpz0, neg_zero]
  refine ⟨hdom, hnf, fun x' hx' => ⟨?_, fun hnf' heq => ?_⟩⟩
  · rintro (hd | ⟨x'', hf, hd⟩)
    · rw [(extendedCoverMap_expChart_eq_iff_isDeckRelated M hPi hg hdom hx').2 hd]
    · rw [← (involution_extendedCoverMap_eq_iff_exists_fold_deck M hPi hZ hg hdom hx').2 ⟨x'', hf, hd⟩, quotientMap_involution_of_ne M Fl _ hnf]
  · rcases eq_or_eq_involution_of_quotientMap_eq M Fl _ _ hnf hnf' heq.symm with h | h
    · exact Or.inl ((extendedCoverMap_expChart_eq_iff_isDeckRelated M hPi hg hdom hx').1 h.symm)
    · exact Or.inr ((involution_extendedCoverMap_eq_iff_exists_fold_deck M hPi hZ hg hdom hx').1 h.symm)
end

end BranchedCoverQuotientCharts
end MonopoleEquations
