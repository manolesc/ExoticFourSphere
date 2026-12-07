import MonopoleEquations.ThickenedFiniteIndexSystems.SignedZeroCountChartCoordinates
open scoped Topology ContDiff
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace SignedZeroCount
open ParametrizedGaugeSystem EquivariantKernelBundle

variable {X Y L L' G Λ H : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [NormedAddCommGroup L] [NormedSpace ℝ L]
  [CompleteSpace L] [NormedAddCommGroup L'] [NormedSpace ℝ L'] [CompleteSpace L'] [Group G]
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [CompleteSpace Λ] [NormedAddCommGroup H] [NormedSpace ℝ H]
  [CompleteSpace H]
  {𝒢 : ParametrizedGaugeSystem X Y L L' G} {Θ : EquivariantKernelBundle X Y G Λ H} {r : ℕ} {R : ℝ → X →L[ℝ] (Y × L') × RealCoordinateSpace 0}
  {D : Set (ℝ × X × Λ)} {W : ℝ × X × Λ → Set (ℝ × X × Λ)} {K : FibredBundleSection r (Θ.toGaugeSystem 𝒢).orbitZeroSet}
  {cen : K.chartIndexType → ℝ × X × Λ} {ψ : K.chartIndexType → ℝ × RealCoordinateSpace r → X × Λ} {fr : K.chartIndexType → ℝ × RealCoordinateSpace r → RealCoordinateSpace r →L[ℝ] Λ}


theorem fieldEquation_eq_zero_and_sign_sliceDetFDeriv_eq_relativeSign [Fact ThickeningIsAdmissible] [Fact OrthonormalFrameProperties] [Fact ConstantReferenceSignProperties] [Fact ThickenedReferenceOperatorProperties] [Fact OrbitDirectionsEquivariant]
    [Fact IndexCalculus] [Fact IndexStability] [Fact ApproximableIsClosedIdeal] (h𝒢 : 𝒢.IsAdmissible) (hΘ : Θ.IsSmoothEquivariantSurjectiveFiniteKernel 𝒢 r)
    (hR : 𝒢.InvariantOrientation 0 R) (hK : Θ.IsThickenedModel 𝒢 R D W K cen ψ fr) (i : K.chartIndexType) {v : ℝ × RealCoordinateSpace r}
    (hv : v ∈ (K.chart i).target) (h0 : (ψ i v).2 = 0) :
    𝒢.fieldEquation v.1 (ψ i v).1 = 0 ∧
    (K.sliceDetFDeriv i ((K.chart i).symm v) ≠ 0 ↔ (𝒢.deformationOperator v.1 (ψ i v).1).IsInvertible) ∧
    ((𝒢.deformationOperator v.1 (ψ i v).1).IsInvertible → (SignType.sign (K.sliceDetFDeriv i ((K.chart i).symm v)) : ℤ) =
      relativeSign (R v.1) ((𝒢.deformationOperator v.1 (ψ i v).1).prod 0)) := by
  obtain ⟨hZ, hO, hfr, -, -⟩ := mem_zeroSet_and_isFrame_of_mem_chart_target hK i hv
  have hb := (hK.framedChart i).isLiftedChart.isBasis_fibreDeriv v hv
  have hpos := hK.framedChart_pos i v hv
  rw [sliceDetFDeriv_eq_det_frameCoordinates h𝒢 hΘ hK i hv h0]
  obtain ⟨x, hx⟩ : ∃ x, ψ i v = (x, 0) := ⟨_, Prod.ext rfl h0⟩
  rw [hx] at hZ hO hfr hb hpos ⊢
  dsimp only at hZ hO hfr hb hpos ⊢
  set t := v.1
  set u := fibreFderiv (ψ i) v
  set φ := fr i v
  have hE := (Fact.out : ThickeningIsAdmissible) X Y L L' G 𝒢 h𝒢 Λ H Θ r hΘ
  have hF : 𝒢.fieldEquation t x = 0 := by
    have h1 := congrArg Prod.fst hZ.2
    simpa [EquivariantKernelBundle.toGaugeSystem, EquivariantKernelBundle.fieldEquation] using h1
  have hΩ : (t, x) ∈ 𝒢.domain := hΘ.domain_subset hO
  have hd := (hE.2.2.2 t x hO).1
  have hDF := (hE.2.2.2 t x hO).2
  have hb' := hb
  unfold ParametrizedGaugeSystem.IsKernelBasisModOrbit at hb'
  rw [hd] at hb'
  have hrange : ∀ p, (Θ.toGaugeSystem 𝒢).linearizedEquation t (x, 0) p = 0 ↔
      ∃ q, u.coprod ((𝒢.infinitesimalAction t x).prod (0 : L →L[ℝ] Λ)) q = p := by
    intro p
    have h2 := SetLike.ext_iff.1 hb'.2 p
    rw [LinearMap.mem_range, LinearMap.mem_ker] at h2
    exact h2.symm
  have hFE := ((Fact.out : OrthonormalFrameProperties) X Y L L' G 𝒢 h𝒢 Λ H Θ r hΘ).2.1 t x φ hO hfr
  have hDFd := (((Fact.out : OrbitDirectionsEquivariant) X Y L L' G 𝒢 h𝒢).2.2.2.2 t x hΩ).1 hF
  have hij := injective_frameCoordinates_comp_iff_injective_prod u (𝒢.infinitesimalAction t x) (𝒢.linearizedEquation t x) (𝒢.gaugeFixing t x) (Θ.perturbation t x) (Θ.kernelOperator t x) (Θ.frameCoordinates t φ) φ
    ((Θ.toGaugeSystem 𝒢).linearizedEquation t (x, 0)) hDF hb'.1 hrange (h𝒢.isInvertible_gaugeFixing_comp_infinitesimalAction t x hΩ) hDFd (fun ξ hξ => (hFE.2.1 ξ hξ).1)
  have hinv := isInvertible_iff_injective_of_isFiniteRankLimit_sub (𝒢.deformationOperator t x) (R t) (hR.isInvertible_and_isFiniteRankLimit_sub t x hΩ).1 (hR.isInvertible_and_isFiniteRankLimit_sub t x hΩ).2
  have hiff : (Θ.frameCoordinates t φ ∘L (ContinuousLinearMap.snd ℝ X Λ ∘L u)).det ≠ 0 ↔
      (𝒢.deformationOperator t x).IsInvertible := by
    rw [det_ne_zero_iff_injective, hij, hinv]; rfl
  refine ⟨hF, hiff, fun hT => ?_⟩
  have hA := hiff.2 hT
  obtain ⟨B, hBA, hB0, hBs⟩ := exists_leftInverse_det_pos_iff _ hA
  have hRef := (Fact.out : ThickenedReferenceOperatorProperties) X Y L L' G 𝒢 h𝒢 Λ H Θ r hΘ R hR t x φ hO hfr
  have hsurj : Function.Surjective ((Θ.toGaugeSystem 𝒢).linearizedEquation t (x, 0)) := (hE.2.1 (t, (x, 0)) hZ.1).2
  have hsp := (Fact.out : ConstantReferenceSignProperties) (X × Λ) (Y × H) L L' G (Θ.toGaugeSystem 𝒢) hE.1 r _ t (x, 0) hZ hsurj
    hRef.1 (hRef.2.1 0)
  have hPu : (B ∘L Θ.frameCoordinates t φ ∘L ContinuousLinearMap.snd ℝ X Λ) ∘L u = 1 :=
    ContinuousLinearMap.ext fun a => DFunLike.congr_fun hBA a
  have hPd : (B ∘L Θ.frameCoordinates t φ ∘L ContinuousLinearMap.snd ℝ X Λ) ∘L (Θ.toGaugeSystem 𝒢).infinitesimalAction t (x, 0) = 0 := by
    rw [hd]; ext1 l; simp
  have h5 := ((hsp.2 u hb).2.1 _ hPu hPd).2
  have h6 := hRef.2.2.2.2.2 hT B hB0
  rw [hpos, h6] at h5
  exact sign_eq_of_one_eq_mul_sign hA hBs (relativeSign_eq_one_or_neg_one _ _) h5

end SignedZeroCount
end MonopoleEquations
