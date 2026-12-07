import MonopoleEquations.ThickenedFiniteIndexSystems.LinearPerturbationSliceZeros
open scoped Topology ContDiff
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace LinearPerturbationZeroCount
open ParametrizedGaugeSystem EquivariantKernelBundle

variable {X Y L L' G Λ H : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [NormedAddCommGroup L] [NormedSpace ℝ L]
  [CompleteSpace L] [NormedAddCommGroup L'] [NormedSpace ℝ L'] [CompleteSpace L'] [Group G]
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [CompleteSpace Λ] [NormedAddCommGroup H] [NormedSpace ℝ H]
  [CompleteSpace H]
  {𝒢 : ParametrizedGaugeSystem X Y L L' G} {Θ : EquivariantKernelBundle X Y G Λ H} {r : ℕ} {R : ℝ → X →L[ℝ] (Y × L') × RealCoordinateSpace 0}
  {D : Set (ℝ × X × Λ)} {W : ℝ × X × Λ → Set (ℝ × X × Λ)} {K : FibredBundleSection r (Θ.toGaugeSystem 𝒢).orbitZeroSet}
  {cen : K.chartIndexType → ℝ × X × Λ} {ψ : K.chartIndexType → ℝ × RealCoordinateSpace r → X × Λ} {fr : K.chartIndexType → ℝ × RealCoordinateSpace r → RealCoordinateSpace r →L[ℝ] Λ}

theorem sign_sliceDetFDeriv_eq_relativeSign [Fact OrthonormalFrameProperties] [Fact ThickenedModelDerivDetSign] [Fact SignedZeroCountEqSumSigns] (hR : 𝒢.InvariantOrientation 0 R) (h𝒢 : 𝒢.IsAdmissible) (hΘ : Θ.IsSmoothEquivariantSurjectiveFiniteKernel 𝒢 r) (hK : Θ.IsThickenedModel 𝒢 R D W K cen ψ fr)
    {O : Set (ℝ × X)} {τ : ℝ → X → Λ} {χ : (Θ.toGaugeSystem 𝒢).orbitZeroSet → ℝ} {σ : K.chartIndexType → (Θ.toGaugeSystem 𝒢).orbitZeroSet → StandardInnerSpace r}
    (h : K.IsCompactSupportSection σ) {a : ℝ} {O' : Set X} (hτ : Θ.IsEquivariantKernelSection 𝒢 O τ) (hcut : Θ.IsCutoffSectionCoordinates 𝒢 K ψ fr τ χ σ)
    (hOO : ∀ x ∈ O', (a, x) ∈ O)
    (hZ : ∀ y ∈ (K.perturb σ h).sliceZeros a, (∀ᶠ y' in 𝓝 y, χ y' = 1) ∧
      ∀ w, y.1 = (Θ.toGaugeSystem 𝒢).toOrbitSpace w → w.2.1 ∈ O')
    (hgood : (𝒢.linearPerturbationAt a (fun x => -Θ.perturbation a x (τ a x)) O').IsOrientedIndexZero (fun _ => R a)) (hreg : (𝒢.linearPerturbationAt a (fun x => -Θ.perturbation a x (τ a x)) O').IsRegularAt 1)
    {y : (Θ.toGaugeSystem 𝒢).orbitZeroSet} (hy : y ∈ (K.perturb σ h).sliceZeros a) :
    ((1 : ℝ), (ψ (K.chartIndexAt y) (K.chart (K.chartIndexAt y) y)).1) ∈ (𝒢.linearPerturbationAt a (fun x => -Θ.perturbation a x (τ a x)) O').zeroSet ∧
    (K.perturb σ h).sliceDetFDeriv (K.chartIndexAt y) y ≠ 0 ∧ (SignType.sign ((K.perturb σ h).sliceDetFDeriv (K.chartIndexAt y) y) : ℤ) =
      relativeSign (R a) (((𝒢.linearPerturbationAt a (fun x => -Θ.perturbation a x (τ a x)) O').deformationOperator 1 (ψ (K.chartIndexAt y) (K.chart (K.chartIndexAt y) y)).1).prod 0) := by
  obtain ⟨hv1, hsym, hx0, hξ, hF⟩ := fieldEquation_eq_perturbation_of_mem_perturb_sliceZeros h𝒢 hΘ hK h hτ hcut hOO hZ hy
  obtain ⟨hsrc, hv, hsy, hvt⟩ := chart_chartIndex_self_spec (K := K) y
  obtain ⟨hχ, -⟩ := hZ y hy
  set i := K.chartIndexAt y
  set v := K.chart i y
  have hfz : ((1 : ℝ), (ψ i v).1) ∈ (𝒢.linearPerturbationAt a (fun x => -Θ.perturbation a x (τ a x)) O').zeroSet := (mem_zeroSet_linearPerturbationAt_one_iff τ a O' _).2 ⟨hx0, hF⟩
  have hCS := ((Fact.out : SignedZeroCountEqSumSigns) X Y L L' G _ _ hgood 1).1 (ψ i v).1 1 hfz (hreg.2 _ hfz)
  rw [linearPerturbationAt_deformationOperator_one O] at hCS
  have hinv : ((Θ.perturbBySection 𝒢 O τ).deformationOperator v.1 (ψ i v).1).IsInvertible := by
    rw [hv1]; exact (isInvertible_prod_zero_iff _).1 hCS.1
  have hJ := (Fact.out : ThickenedModelDerivDetSign) X Y L L' G 𝒢 h𝒢 Λ H Θ r hΘ R hR D W K cen ψ fr hK O τ hτ i v hv
    (by rw [hv1]; exact hOO _ hx0) (by rw [hv1]; exact hξ)
  have hc : Continuous fun u : RealCoordinateSpace r => (v.1, u) := continuous_const.prodMk continuous_id
  have h1 : ∀ᶠ u in 𝓝 v.2, (v.1, u) ∈ (K.chart i).target :=
    hc.continuousAt.preimage_mem_nhds ((K.chart i).open_target.mem_nhds hv)
  have h2 : ∀ᶠ u in 𝓝 v.2, χ ((K.chart i).symm (v.1, u)) = 1 := by
    have ht : Tendsto (fun u => (K.chart i).symm (v.1, u)) (𝓝 v.2) (𝓝 y) := by
      have h3 : Tendsto (fun u => (K.chart i).symm (v.1, u)) (𝓝 v.2) (𝓝 ((K.chart i).symm v)) :=
        ((K.chart i).continuousAt_symm hv).comp (x := v.2) hc.continuousAt
      rwa [hsy] at h3
    exact ht.eventually hχ
  have hE : (fun u => K.localSection i ((K.chart i).symm (v.1, u)) + σ i ((K.chart i).symm (v.1, u))) =ᶠ[𝓝 v.2]
      (fun u => K.localSection i ((K.chart i).symm (v.1, u)) -
        Θ.frameCoordinates v.1 (fr i (v.1, u)) (τ v.1 (ψ i (v.1, u)).1)) := by
    filter_upwards [h1, h2] with u hu1 hu2
    simp only [hcut i (v.1, u) hu1, hu2, one_smul, sub_eq_add_neg]
  have heq : (K.perturb σ h).sliceDetFDeriv i y = (fderiv ℝ (fun u => K.localSection i ((K.chart i).symm (v.1, u)) -
      Θ.frameCoordinates v.1 (fr i (v.1, u)) (τ v.1 (ψ i (v.1, u)).1)) v.2).det := by
    show (fderiv ℝ (fun u => K.localSection i ((K.chart i).symm (K.time y, u)) + σ i ((K.chart i).symm (K.time y, u)))
      v.2).det = _
    rw [← hvt, hE.fderiv_eq]
  rw [heq]
  refine ⟨hfz, hJ.2.1.2 hinv, ?_⟩
  rw [hJ.2.2 hinv, linearPerturbationAt_deformationOperator_one O, hv1]

end LinearPerturbationZeroCount
end MonopoleEquations
