import MonopoleEquations.SectionSpacesAndFibreAlgebras.FirstOrderOperatorJetInduction
open scoped Topology RealInnerProductSpace ContDiff
open Filter MeasureTheory
noncomputable section
namespace MonopoleEquations
namespace FirstOrderOperatorEstimate

variable {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [FiniteDimensional ℝ W']

theorem exists_integralJetNormSq_succ_le [Fact LocalJetEstimates] [Fact EllipticEstimateCompactSupport] {U : Set RealFourSpace} {e : Frame} {γ : Fin 4 → W →L[ℝ] W'}
    {b : RealFourSpace → W →L[ℝ] W'} (he : e.IsSmoothOn U) (hb : ContDiffOn ℝ ∞ b U)
    (hγ : ∀ i j v w, ⟪γ i v, γ j w⟫ + ⟪γ j v, γ i w⟫ = if i = j then 2 * ⟪v, w⟫ else 0) (k : ℕ) :
    ∀ K K', CompactNesting K K' U → ∃ C, ∀ f : RealFourSpace → W, ContDiff ℝ ∞ f →
      integralJetNormSq K (k + 1) f ≤ C * (integralJetNormSq K' k (firstOrderOperator e γ b f) + integralJetNormSq K' k f) := by
  induction k with
  | zero => exact fun K K' N => integralJetNormSq_one_le_firstOrderOperator he hb hγ N
  | succ k ih => exact fun K K' N => integralJetNormSq_add_two_le_of_add_one_le he hb k ih N

end FirstOrderOperatorEstimate

open FirstOrderOperatorEstimate in
theorem interiorEllipticEstimate [Fact LocalJetEstimates] [Fact EllipticEstimateCompactSupport] : InteriorEllipticEstimate := by
  intro W _ _ _ W' _ _ _ K K' U k e γ b N he hb hγ
  obtain ⟨L, hL, hK'L, hLU⟩ := exists_compact_between N.isCompact_outer N.isOpen N.subset_open
  obtain ⟨χ, hχ, hχ1, hχ0⟩ := exists_contDiff_eq_one_nhdsSet_eq_zero_off N.isCompact_outer hK'L
  obtain ⟨C, hC⟩ := exists_integralJetNormSq_succ_le he hb hγ k K K' N
  refine ⟨C, fun f hf => ?_⟩
  set F : RealFourSpace → W := fun y => χ y • f y with hFd
  have hF : ContDiff ℝ ∞ F := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ U
    · exact hχ.contDiffAt.smul (hf.contDiffAt (N.isOpen.mem_nhds hx))
    · have hxL : x ∉ L := fun h => hx (hLU h)
      refine (contDiffAt_const (c := (0 : W))).congr_of_eventuallyEq ?_
      filter_upwards [hL.isClosed.isOpen_compl.mem_nhds hxL] with y hy
      simp [F, hχ0 y hy]
  have hev : ∀ x ∈ K', F =ᶠ[𝓝 x] f := fun x hx => by
    filter_upwards [hχ1.filter_mono (nhds_le_nhdsSet hx)] with y hy
    simp [F, hy]
  have hevP : ∀ x ∈ K', firstOrderOperator e γ b F =ᶠ[𝓝 x] (fun x => ∑ i, γ i (e.directionalDeriv i f x) + b x (f x)) := fun x hx => by
    filter_upwards [(hev x hx).eventuallyEq_nhds, hev x hx] with y hy1 hy2
    simp only [firstOrderOperator, Frame.directionalDeriv, hy1.fderiv_eq, hy2]
  have h := hC F hF
  rwa [integralJetNormSq_congr N.isCompact_inner (fun x hx => hev x (interior_subset (N.subset_interior hx))), integralJetNormSq_congr N.isCompact_outer hevP,
    integralJetNormSq_congr N.isCompact_outer hev] at h

instance instFactFlatEllipticEstimate [Fact LocalJetEstimates] [Fact EllipticEstimateCompactSupport] : Fact InteriorEllipticEstimate :=
  ⟨interiorEllipticEstimate⟩

end MonopoleEquations
