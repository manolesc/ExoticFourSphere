import MonopoleEquations.ThickenedFiniteIndexSystems.SignedZeroCountLinearAlgebra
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

theorem mem_zeroSet_and_isFrame_of_mem_chart_target (hK : Θ.IsThickenedModel 𝒢 R D W K cen ψ fr) (i : K.chartIndexType) {v : ℝ × RealCoordinateSpace r}
    (hv : v ∈ (K.chart i).target) :
    (v.1, ψ i v) ∈ (Θ.toGaugeSystem 𝒢).zeroSet ∧ (v.1, (ψ i v).1) ∈ Θ.domain ∧ Θ.IsOrthonormalKernelFrame v.1 (ψ i v).1 (fr i v) ∧
      K.time ((K.chart i).symm v) = v.1 ∧ K.chart i ((K.chart i).symm v) = v := by
  have hZ := (hK.framedChart i).isLiftedChart.mem_zeroSet v hv
  exact ⟨hZ, hZ.1.1, (hK.framedChart i).isOrthonormalKernelFrame v hv, hK.time_eq _ _ (hK.chart_symm_eq i v hv), (K.chart i).right_inv hv⟩

theorem norm_localSection_sq_eq_innerProduct [Fact ThickeningIsAdmissible] [Fact OrthonormalFrameProperties] [Fact OrbitMapOpenSeparated] (h𝒢 : 𝒢.IsAdmissible)
    (hΘ : Θ.IsSmoothEquivariantSurjectiveFiniteKernel 𝒢 r) (hK : Θ.IsThickenedModel 𝒢 R D W K cen ψ fr) (y : (Θ.toGaugeSystem 𝒢).orbitZeroSet) (w : ℝ × X × Λ)
    (hy : y.1 = (Θ.toGaugeSystem 𝒢).toOrbitSpace w) :
    ‖K.localSection (K.chartIndexAt y) y‖ ^ 2 = Θ.innerProduct w.1 w.2.2 w.2.2 := by
  have hy' : y ∈ (K.chart (K.chartIndexAt y)).source := (K.exists_mem_chart_source y).choose_spec
  set i := K.chartIndexAt y
  set v := K.chart i y
  have hv : v ∈ (K.chart i).target := (K.chart i).map_source hy'
  have hsy : (K.chart i).symm v = y := (K.chart i).left_inv hy'
  have hs := hK.frame_localSection_eq i v hv
  rw [hsy] at hs
  obtain ⟨hZ, hO, hfr, -, -⟩ := mem_zeroSet_and_isFrame_of_mem_chart_target hK i hv
  have hsym := hK.chart_symm_eq i v hv
  rw [hsy, hy] at hsym
  have hE := (Fact.out : ThickeningIsAdmissible) X Y L L' G 𝒢 h𝒢 Λ H Θ r hΘ
  have hq := ((Fact.out : OrbitMapOpenSeparated) _ _ _ _ _ (Θ.toGaugeSystem 𝒢) hE.1).2.2.1
  obtain ⟨ht, g, hg⟩ := (hq w (v.1, ψ i v)).1 hsym
  have hF := (((Fact.out : OrthonormalFrameProperties) X Y L L' G 𝒢 h𝒢 Λ H Θ r hΘ).2.1 _ _ _ hO hfr)
  have hP : Θ.kernelOperator v.1 (ψ i v).1 (ψ i v).2 = 0 := congrArg Prod.snd hZ.2
  have hsi : K.localSection i y = Θ.frameCoordinates v.1 (fr i v) (ψ i v).2 := by
    rw [← hs]; exact (DFunLike.congr_fun hF.1 _).symm
  rw [hsi, (hF.2.1 _ hP).2]
  have h2 : (ψ i v).2 = Θ.extensionAction g w.2.2 := congrArg Prod.snd hg
  rw [h2, hΘ.innerProduct_map_action, ht]

theorem sliceDetFDeriv_eq_det_frameCoordinates [Fact OrthonormalFrameProperties] (h𝒢 : 𝒢.IsAdmissible) (hΘ : Θ.IsSmoothEquivariantSurjectiveFiniteKernel 𝒢 r)
    (hK : Θ.IsThickenedModel 𝒢 R D W K cen ψ fr) (i : K.chartIndexType) {v : ℝ × RealCoordinateSpace r} (hv : v ∈ (K.chart i).target)
    (h0 : (ψ i v).2 = 0) :
    K.sliceDetFDeriv i ((K.chart i).symm v) =
      (Θ.frameCoordinates v.1 (fr i v) ∘L (ContinuousLinearMap.snd ℝ X Λ ∘L fibreFderiv (ψ i) v)).det := by
  obtain ⟨-, -, -, ht, hφv⟩ := mem_zeroSet_and_isFrame_of_mem_chart_target hK i hv
  unfold FibredBundleSection.sliceDetFDeriv
  rw [ht, hφv]
  congr 1
  have hFE := (Fact.out : OrthonormalFrameProperties) X Y L L' G 𝒢 h𝒢 Λ H Θ r hΘ
  have hU : ∀ᶠ u in 𝓝 v.2, (v.1, u) ∈ (K.chart i).target :=
    ((continuous_const.prodMk continuous_id).continuousAt (x := v.2)).preimage_mem_nhds
      ((K.chart i).open_target.mem_nhds hv)
  have heq : (fun u => K.localSection i ((K.chart i).symm (v.1, u))) =ᶠ[𝓝 v.2]
      fun u => Θ.frameCoordinates v.1 (fr i (v.1, u)) ((ψ i (v.1, u)).2) := hU.mono fun u hu => by
    obtain ⟨-, hO, hfr, -, -⟩ := mem_zeroSet_and_isFrame_of_mem_chart_target hK i hu
    have hco := (hFE.2.1 v.1 (ψ i (v.1, u)).1 (fr i (v.1, u)) hO hfr).1
    show K.localSection i ((K.chart i).symm (v.1, u)) = Θ.frameCoordinates v.1 (fr i (v.1, u)) (ψ i (v.1, u)).2
    rw [← hK.frame_localSection_eq i _ hu]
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
  have hD := hB.hasFDerivAt.clm_apply hψd.snd
  rw [hD.fderiv]
  simp only [Prod.mk.eta, h0, map_zero, add_zero]

end SignedZeroCount
end MonopoleEquations
