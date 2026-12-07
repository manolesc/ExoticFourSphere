import MonopoleEquations.ThickenedFiniteIndexSystems.LinearizationGraphShear
open scoped Topology ContDiff
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace LinearizationSign
open ParametrizedGaugeSystem EquivariantKernelBundle ContinuousLinearMap CompactPerturbationInvertibility

variable {X Y L L' G Λ H : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [NormedAddCommGroup L] [NormedSpace ℝ L]
  [CompleteSpace L] [NormedAddCommGroup L'] [NormedSpace ℝ L'] [CompleteSpace L'] [Group G]
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [CompleteSpace Λ] [NormedAddCommGroup H] [NormedSpace ℝ H]
  [CompleteSpace H]
  {𝒢 : ParametrizedGaugeSystem X Y L L' G} {Θ : EquivariantKernelBundle X Y G Λ H} {r : ℕ} {R : ℝ → X →L[ℝ] (Y × L') × RealCoordinateSpace 0}
  {O : Set (ℝ × X)} {τ : ℝ → X → Λ}
  {D : Set (ℝ × X × Λ)} {W : ℝ × X × Λ → Set (ℝ × X × Λ)} {K : FibredBundleSection r (Θ.toGaugeSystem 𝒢).orbitZeroSet}
  {cen : K.chartIndexType → ℝ × X × Λ} {ψ : K.chartIndexType → ℝ × RealCoordinateSpace r → X × Λ} {fr : K.chartIndexType → ℝ × RealCoordinateSpace r → RealCoordinateSpace r →L[ℝ] Λ}

theorem fderiv_localSection_sub_frameCoordinates [Fact OrthonormalFrameProperties] (h𝒢 : 𝒢.IsAdmissible) (hΘ : Θ.IsSmoothEquivariantSurjectiveFiniteKernel 𝒢 r)
    (hK : Θ.IsThickenedModel 𝒢 R D W K cen ψ fr) (hτ : Θ.IsEquivariantKernelSection 𝒢 O τ) (i : K.chartIndexType) {v : ℝ × RealCoordinateSpace r}
    (hv : v ∈ (K.chart i).target) (hO : (v.1, (ψ i v).1) ∈ O) (h0 : (ψ i v).2 = τ v.1 (ψ i v).1) :
    fderiv ℝ (fun u => K.localSection i ((K.chart i).symm (v.1, u)) -
      Θ.frameCoordinates v.1 (fr i (v.1, u)) (τ v.1 (ψ i (v.1, u)).1)) v.2 =
      Θ.frameCoordinates v.1 (fr i v) ∘L (snd ℝ X Λ ∘L
        ((1 - inr ℝ X Λ ∘L (fderiv ℝ (τ v.1) (ψ i v).1 ∘L fst ℝ X Λ)) ∘L fibreFderiv (ψ i) v)) := by
  have hFE := (Fact.out : OrthonormalFrameProperties) X Y L L' G 𝒢 h𝒢 Λ H Θ r hΘ
  have hU : ∀ᶠ u in 𝓝 v.2, (v.1, u) ∈ (K.chart i).target :=
    ((continuous_const.prodMk continuous_id).continuousAt (x := v.2)).preimage_mem_nhds
      ((K.chart i).open_target.mem_nhds hv)
  have heq : (fun u => K.localSection i ((K.chart i).symm (v.1, u)) -
      Θ.frameCoordinates v.1 (fr i (v.1, u)) (τ v.1 (ψ i (v.1, u)).1)) =ᶠ[𝓝 v.2]
      fun u => Θ.frameCoordinates v.1 (fr i (v.1, u)) ((ψ i (v.1, u)).2 - τ v.1 (ψ i (v.1, u)).1) :=
    hU.mono fun u hu => by
    obtain ⟨-, hO, hfr, -, -⟩ := SignedZeroCount.mem_zeroSet_and_isFrame_of_mem_chart_target hK i hu
    have hco := (hFE.2.1 v.1 (ψ i (v.1, u)).1 (fr i (v.1, u)) hO hfr).1
    show K.localSection i ((K.chart i).symm (v.1, u)) - Θ.frameCoordinates v.1 (fr i (v.1, u)) (τ v.1 (ψ i (v.1, u)).1) =
      Θ.frameCoordinates v.1 (fr i (v.1, u)) ((ψ i (v.1, u)).2 - τ v.1 (ψ i (v.1, u)).1)
    rw [map_sub, ← hK.frame_localSection_eq i _ hu]
    congr 1
    exact (DFunLike.congr_fun hco _).symm
  rw [heq.fderiv_eq]
  have hmem : (K.chart i).target ∈ 𝓝 v := (K.chart i).open_target.mem_nhds hv
  have hpair : DifferentiableAt ℝ (fun u : RealCoordinateSpace r => ((v.1, u) : ℝ × RealCoordinateSpace r)) v.2 :=
    (differentiableAt_const _).prodMk differentiableAt_id
  have hψd : HasFDerivAt (fun u => ψ i (v.1, u)) (fibreFderiv (ψ i) v) v.2 := by
    have hd : DifferentiableAt ℝ (ψ i) (v.1, v.2) :=
      ((hK.framedChart i).isLiftedChart.contDiffOn.contDiffAt hmem).differentiableAt (by simp)
    have : DifferentiableAt ℝ (fun u => ψ i (v.1, u)) v.2 := hd.comp v.2 hpair
    exact this.hasFDerivAt
  have hfrd : DifferentiableAt ℝ (fr i) (v.1, v.2) :=
    ((hK.framedChart i).contDiffOn_frame.contDiffAt hmem).differentiableAt (by simp)
  have hB : DifferentiableAt ℝ (fun u => Θ.frameCoordinates v.1 (fr i (v.1, u))) v.2 := by
    have hc : DifferentiableAt ℝ (fun p : ℝ × (RealCoordinateSpace r →L[ℝ] Λ) => Θ.frameCoordinates p.1 p.2)
        (v.1, fr i (v.1, v.2)) := (hFE.2.2.1.differentiable (by simp)) _
    have hin : DifferentiableAt ℝ (fun u : RealCoordinateSpace r => ((v.1, fr i (v.1, u)) : ℝ × (RealCoordinateSpace r →L[ℝ] Λ)))
        v.2 := (differentiableAt_const _).prodMk (hfrd.comp v.2 hpair)
    have h3 := DifferentiableAt.comp (g := fun p : ℝ × (RealCoordinateSpace r →L[ℝ] Λ) => Θ.frameCoordinates p.1 p.2) v.2 hc hin
    exact h3
  have hτd : HasFDerivAt (τ v.1) (fderiv ℝ (τ v.1) (ψ i v).1) (ψ i (v.1, v.2)).1 :=
    (differentiableAt_section hτ hO).hasFDerivAt
  have hτψ := HasFDerivAt.comp (g := τ v.1) v.2 hτd hψd.fst
  have hD := hB.hasFDerivAt.clm_apply (hψd.snd.sub hτψ)
  refine hD.fderiv.trans ?_
  refine ContinuousLinearMap.ext fun a => ?_
  simp [h0]

theorem sign_det_eq_relativeSign_deformationOperator [Fact ThickeningIsAdmissible] [Fact OrthonormalFrameProperties] [Fact ConstantReferenceSignProperties] [Fact ThickenedReferenceOperatorProperties] [Fact KernelSectionCalculus] [Fact OperationsPreserveAdmissibility]
    [Fact RelativeSignCalculus] [Fact SignIsLocallyConstantHom] [Fact SignFiniteRankEqDetSign] [Fact IndexCalculus] [Fact IndexStability] [Fact ApproximableIsClosedIdeal]
    (h𝒢 : 𝒢.IsAdmissible) (hΘ : Θ.IsSmoothEquivariantSurjectiveFiniteKernel 𝒢 r) (hR : 𝒢.InvariantOrientation 0 R) (hτ : Θ.IsEquivariantKernelSection 𝒢 O τ) {t : ℝ} {x : X}
    (hO : (t, x) ∈ O) (hZ : (t, x, τ t x) ∈ (Θ.toGaugeSystem 𝒢).zeroSet) {φ : RealCoordinateSpace r →L[ℝ] Λ} (hfr : Θ.IsOrthonormalKernelFrame t x φ)
    {u : RealCoordinateSpace r →L[ℝ] X × Λ} (hb : (Θ.toGaugeSystem 𝒢).IsKernelBasisModOrbit t (x, τ t x) u)
    (hpos : (Θ.toGaugeSystem 𝒢).orientationSign (fun _ => Θ.referenceOperator (R t) t x φ) t (x, τ t x) u = 1)
    {A : RealCoordinateSpace r →L[ℝ] RealCoordinateSpace r} (hAdef : A = Θ.frameCoordinates t φ ∘L (snd ℝ X Λ ∘L
        ((1 - inr ℝ X Λ ∘L (fderiv ℝ (τ t) x ∘L fst ℝ X Λ)) ∘L u))) :
    (Θ.perturbBySection 𝒢 O τ).fieldEquation t x = 0 ∧ (A.det ≠ 0 ↔ ((Θ.perturbBySection 𝒢 O τ).deformationOperator t x).IsInvertible) ∧
    (((Θ.perturbBySection 𝒢 O τ).deformationOperator t x).IsInvertible → (SignType.sign A.det : ℤ) =
      relativeSign (R t) (((Θ.perturbBySection 𝒢 O τ).deformationOperator t x).prod 0)) := by
  have hOΘ := hτ.subset_domain hO
  have hΩ : (t, x) ∈ 𝒢.domain := hΘ.domain_subset hOΘ
  have hXi := ((Fact.out : KernelSectionCalculus) X Y L L' G 𝒢 h𝒢 Λ H Θ r hΘ O).1 τ hτ
  have hRτ : (Θ.perturbBySection 𝒢 O τ).InvariantOrientation 0 R :=
    (((Fact.out : OperationsPreserveAdmissibility) X Y L L' G 𝒢 h𝒢).2.2.1 O _ hτ.isOpenInvariant (fun z hz => hΘ.domain_subset (hτ.subset_domain hz))
      hXi.2.1).2.2 0 R hR
  have hRi := hRτ.isInvertible_and_isFiniteRankLimit_sub t x hO
  have hcτ : IsFiniteRankLimit (fderiv ℝ (τ t) x) := hXi.2.2.1 t x hO
  have hd := infinitesimalAction_graph h𝒢 hΘ hτ hO
  have hsh := linearizedEquation_graph_eq_shear h𝒢 hΘ hτ hO
  have hDF := linearizedEquation_perturbBySection_zeroSection h𝒢 hΘ hτ hO
  set Dτ := fderiv ℝ (τ t) x with hDτ
  set 𝒢τ := Θ.perturbBySection 𝒢 O τ with h𝒢τ
  set N : X × Λ →L[ℝ] X × Λ := inr ℝ X Λ ∘L (Dτ ∘L fst ℝ X Λ) with hN
  have hNc : IsFiniteRankLimit N := isFiniteRankLimit_comp_left _ (isFiniteRankLimit_comp_right _ hcτ)
  have hNN : ∀ p, N (N p) = 0 := fun p => by simp [N, Prod.mk_zero_zero]
  have hN1 : ∀ p : X × Λ, (1 - N) p = (p.1, p.2 - Dτ p.1) := fun p => by
    refine Prod.ext ?_ ?_ <;> simp [N]
  have hNinj : Function.Injective (1 - N : X × Λ →L[ℝ] X × Λ) := by
    have := (one_sub_smul_mem_invertibleCompactPerturbations N hNc hNN 1).1
    rw [one_smul] at this
    exact this.injective
  have hE := (Fact.out : ThickeningIsAdmissible) X Y L L' G 𝒢 h𝒢 Λ H Θ r hΘ
  have hF : 𝒢τ.fieldEquation t x = 0 := by
    have h1 : 𝒢.fieldEquation t x - Θ.perturbation t x (τ t x) = 0 := congrArg Prod.fst hZ.2
    show 𝒢.fieldEquation t x + -Θ.perturbation t x (τ t x) = 0
    rw [← sub_eq_add_neg, h1]
  have hco : ∀ q, ((1 - N) ∘L u).coprod ((𝒢.infinitesimalAction t x).prod (0 : L →L[ℝ] Λ)) q =
      (1 - N) (u.coprod ((Θ.toGaugeSystem 𝒢).infinitesimalAction t (x, τ t x)) q) := fun q => by
    rw [hd, coprod_apply, coprod_apply, map_add, hN1 ((𝒢.infinitesimalAction t x).prod (Dτ ∘L 𝒢.infinitesimalAction t x) q.2)]
    simp
  have hker : ∀ p, (Θ.toGaugeSystem 𝒢).linearizedEquation t (x, τ t x) p = 0 ↔
      ∃ q, u.coprod ((Θ.toGaugeSystem 𝒢).infinitesimalAction t (x, τ t x)) q = p := by
    intro p
    have h2 := SetLike.ext_iff.1 hb.2 p
    rw [LinearMap.mem_range, LinearMap.mem_ker] at h2
    exact h2.symm
  have hrange : ∀ p, (Θ.toGaugeSystem 𝒢τ).linearizedEquation t (x, 0) p = 0 ↔
      ∃ q, ((1 - N) ∘L u).coprod ((𝒢.infinitesimalAction t x).prod (0 : L →L[ℝ] Λ)) q = p := by
    intro p
    have hp : (1 - N) (p.1, p.2 + Dτ p.1) = p := by rw [hN1]; simp
    have h3 := hker (p.1, p.2 + Dτ p.1)
    rw [hsh, ← hN1, hp] at h3
    rw [h3]
    refine exists_congr fun q => ?_
    rw [hco]
    constructor
    · intro h; rw [h, hp]
    · intro h; exact hNinj (h.trans hp.symm)
  have hinj : Function.Injective (((1 - N) ∘L u).coprod ((𝒢.infinitesimalAction t x).prod (0 : L →L[ℝ] Λ))) := by
    intro q q' h
    rw [hco, hco] at h
    exact hb.1 (hNinj h)
  have hFE := ((Fact.out : OrthonormalFrameProperties) X Y L L' G 𝒢 h𝒢 Λ H Θ r hΘ).2.1 t x φ hOΘ hfr
  have hDFd : 𝒢τ.linearizedEquation t x ∘L 𝒢.infinitesimalAction t x = 0 := by
    ext l
    have h4 := (hrange (𝒢.infinitesimalAction t x l, 0)).2 ⟨(0, l), by simp⟩
    rw [hDF] at h4
    simpa using congrArg Prod.fst h4
  have hij := SignedZeroCount.injective_frameCoordinates_comp_iff_injective_prod ((1 - N) ∘L u) (𝒢.infinitesimalAction t x) (𝒢τ.linearizedEquation t x) (𝒢.gaugeFixing t x) (Θ.perturbation t x) (Θ.kernelOperator t x)
    (Θ.frameCoordinates t φ) φ ((Θ.toGaugeSystem 𝒢τ).linearizedEquation t (x, 0)) hDF hinj hrange (h𝒢.isInvertible_gaugeFixing_comp_infinitesimalAction t x hΩ) hDFd
    (fun ξ hξ => (hFE.2.1 ξ hξ).1)
  have hinv := SignedZeroCount.isInvertible_iff_injective_of_isFiniteRankLimit_sub (𝒢τ.deformationOperator t x) (R t) hRi.1 hRi.2
  have hiff : A.det ≠ 0 ↔ (𝒢τ.deformationOperator t x).IsInvertible := by
    rw [SignedZeroCount.det_ne_zero_iff_injective, hAdef, hij, hinv]; rfl
  refine ⟨hF, hiff, fun hT => ?_⟩
  have hA := hiff.2 hT
  obtain ⟨B, hBA, hB0, hBs⟩ := SignedZeroCount.exists_leftInverse_det_pos_iff _ hA
  have hRef := (Fact.out : ThickenedReferenceOperatorProperties) X Y L L' G 𝒢 h𝒢 Λ H Θ r hΘ R hR t x φ hOΘ hfr
  have hsurj : Function.Surjective ((Θ.toGaugeSystem 𝒢).linearizedEquation t (x, τ t x)) := (hE.2.1 (t, (x, τ t x)) hZ.1).2
  have hsp := (Fact.out : ConstantReferenceSignProperties) (X × Λ) (Y × H) L L' G (Θ.toGaugeSystem 𝒢) hE.1 r _ t (x, τ t x) hZ hsurj
    hRef.1 (hRef.2.1 (τ t x))
  set Pf : X × Λ →L[ℝ] RealCoordinateSpace r := (B ∘L Θ.frameCoordinates t φ ∘L snd ℝ X Λ) ∘L (1 - N) with hPf
  have hPu : Pf ∘L u = 1 := by
    rw [hAdef] at hBA
    exact ContinuousLinearMap.ext fun a => DFunLike.congr_fun hBA a
  have hPd : Pf ∘L (Θ.toGaugeSystem 𝒢).infinitesimalAction t (x, τ t x) = 0 := by
    rw [hd]; ext1 l
    simp [Pf, N]
  obtain ⟨h5i, h5⟩ := (hsp.2 u hb).2.1 _ hPu hPd
  have h6 := relativeSign_referenceOperator_eq_mul_ite_det_pos Θ 𝒢τ (R t) t x φ hRi.1 hRi.2 hT hDF hFE.2.2.1 (hΘ.isFiniteRankLimit_perturbation_and_fderiv t x 0 hOΘ).1 B hB0
  have hU : ((Θ.toGaugeSystem 𝒢).deformationOperator t (x, τ t x)).prod Pf =
      (((Θ.toGaugeSystem 𝒢τ).deformationOperator t (x, 0)).prod (B ∘L Θ.frameCoordinates t φ ∘L snd ℝ X Λ)) ∘L (1 - N) := by
    refine ContinuousLinearMap.ext fun p => ?_
    refine Prod.ext (Prod.ext ?_ ?_) rfl
    · show (Θ.toGaugeSystem 𝒢).linearizedEquation t (x, τ t x) p = (Θ.toGaugeSystem 𝒢τ).linearizedEquation t (x, 0) ((1 - N) p)
      rw [hN1, hsh]
    · show 𝒢.gaugeFixing t x p.1 = 𝒢.gaugeFixing t x ((1 - N) p).1
      rw [hN1]
  have hC : IsFiniteRankLimit (((Θ.toGaugeSystem 𝒢).deformationOperator t (x, τ t x)).prod Pf - Θ.referenceOperator (R t) t x φ) := by
    refine isFiniteRankLimit_of_eq (isFiniteRankLimit_add (hRef.2.1 (τ t x))
      (isFiniteRankLimit_comp_left (inr ℝ ((Y × H) × L') (RealCoordinateSpace r)) (isFiniteRankLimit_of_finiteDimensional Pf))) ?_
    refine ContinuousLinearMap.ext fun p => ?_
    refine Prod.ext ?_ ?_
    · simp
    · simp
      abel
  rw [hU] at h5i hC h5
  rw [hpos, relativeSign_comp_one_sub_of_sq_eq_zero _ _ N hNc hNN hRef.1 h5i hC, h6] at h5
  exact SignedZeroCount.sign_eq_of_one_eq_mul_sign hA hBs (SignedZeroCount.relativeSign_eq_one_or_neg_one _ _) h5

end LinearizationSign
end MonopoleEquations
