import MonopoleEquations.BubbleTreeModels.SegmentTransportContinuity
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace SegmentTransportContinuity
variable {r s : ℕ}

theorem adjointAction_apply (h : GaugeAmbientAlgebra r s) (ξ : InfinitesimalGaugeAlgebra r s) : InfinitesimalGaugeAlgebra.adjointAction h ξ = InfinitesimalGaugeAlgebra.ofGaugeAlgebra (h * InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ * star h) := by
  simp [InfinitesimalGaugeAlgebra.adjointAction, InfinitesimalGaugeAlgebra.mulLeftRight]

theorem adjointAction_star_adjointAction_of_mem_unitary [Fact CurvatureGaugeCovariant] {u : GaugeAmbientAlgebra r s} (hu : u ∈ unitary (GaugeAmbientAlgebra r s)) (ξ : InfinitesimalGaugeAlgebra r s) :
    InfinitesimalGaugeAlgebra.adjointAction (star u) (InfinitesimalGaugeAlgebra.adjointAction u ξ) = ξ := by
  have hflat : Frame.flat.IsSmoothOn univ :=
    ⟨isOpen_univ, contDiffOn_const, fun _ _ => ⟨ContinuousLinearEquiv.refl ℝ RealFourSpace, by
      rw [ContinuousLinearEquiv.coe_refl]; rfl⟩⟩
  have H := ((Fact.out : CurvatureGaugeCovariant) r s Frame.flat univ
    (fun _ => (WithLp.toLp 2 fun _ => ξ : CotangentTensor (InfinitesimalGaugeAlgebra r s))) (fun _ => u) hflat contDiffOn_const
    ⟨contDiffOn_const, fun _ _ => hu⟩).2.2.2.2.1 (mem_univ (0 : RealFourSpace))
  have := congrArg (fun w : CotangentTensor (InfinitesimalGaugeAlgebra r s) => w 0) H
  simpa [gaugeTransform, Frame.directionalDeriv] using this

theorem coordinatePotential_gaugeTransform (e : Frame) (g : RealFourSpace → GaugeAmbientAlgebra r s) (A : GaugePotential r s) (u : RealFourSpace) (he : (e u).IsInvertible) :
    coordinatePotential e (gaugeTransform e g A) u = gaugeTransform Frame.flat g (coordinatePotential e A) u := by
  obtain ⟨M, hM⟩ := he
  refine PiLp.ext fun i => ?_
  simp only [coordinatePotential, pullbackPotential, gaugeTransform, Frame.coframe, id, cotangentTensorMap_apply_eq_sum, ContinuousLinearMap.id_apply,
    Frame.directionalDeriv, Frame.basisVector, Frame.flat, ← hM, ContinuousLinearMap.inverse_equiv, PiLp.toLp_apply,
    smul_sub, Finset.sum_sub_distrib]
  have key : ∑ j, (M.symm (EuclideanSpace.single i 1)) j • M (EuclideanSpace.single j 1) =
      EuclideanSpace.single i (1 : ℝ) := by
    simp only [← map_smul, ← map_sum, sum_smul_single_eq]
    simp
  congr 1
  · simp [map_sum, map_smul]
  · conv_rhs => rw [← key]
    simp [map_sum, map_smul, Finset.sum_mul, smul_mul_assoc]

theorem eq_adjointAction_star_gaugeTransform_flat_add [Fact CurvatureGaugeCovariant] (g : RealFourSpace → GaugeAmbientAlgebra r s) (B : GaugePotential r s) (u : RealFourSpace)
    (hu : g u ∈ unitary (GaugeAmbientAlgebra r s)) (i : Fin 4) :
    B u i = InfinitesimalGaugeAlgebra.adjointAction (star (g u)) (gaugeTransform Frame.flat g B u i +
      InfinitesimalGaugeAlgebra.ofGaugeAlgebra (fderiv ℝ g u (EuclideanSpace.single i 1) * star (g u))) := by
  have : gaugeTransform Frame.flat g B u i + InfinitesimalGaugeAlgebra.ofGaugeAlgebra (fderiv ℝ g u (EuclideanSpace.single i 1) * star (g u))
      = InfinitesimalGaugeAlgebra.adjointAction (g u) (B u i) := by
    simp only [gaugeTransform, PiLp.toLp_apply]
    rw [sub_add_eq_add_sub, add_sub_assoc]
    simp [Frame.directionalDeriv, Frame.basisVector, Frame.flat]
  rw [this, adjointAction_star_adjointAction_of_mem_unitary hu]

theorem continuousOn_adjointAction {X : Type} [TopologicalSpace X] {h : X → GaugeAmbientAlgebra r s} {v : X → InfinitesimalGaugeAlgebra r s} {S : Set X}
    (hh : ContinuousOn h S) (hv : ContinuousOn v S) :
    ContinuousOn (fun x => InfinitesimalGaugeAlgebra.adjointAction (h x) (v x)) S := by
  simp only [adjointAction_apply]
  exact InfinitesimalGaugeAlgebra.ofGaugeAlgebra.continuous.comp_continuousOn
    ((hh.mul (InfinitesimalGaugeAlgebra.toGaugeAlgebra.continuous.comp_continuousOn hv)).mul hh.star)

theorem continuousOn_of_gaugeTransform_continuousOn [Fact CurvatureGaugeCovariant] {g : RealFourSpace → GaugeAmbientAlgebra r s} {B C : GaugePotential r s} {W K : Set RealFourSpace} (hW : IsOpen W)
    (hKW : K ⊆ W) (hg : IsSmoothUnitaryOn g W) (hC : ContinuousOn C K)
    (heq : ∀ u ∈ K, C u = gaugeTransform Frame.flat g B u) : ContinuousOn B K := by
  have hg1 : ContinuousOn g K := hg.contDiffOn.continuousOn.mono hKW
  have hd : ContinuousOn (fderiv ℝ g) K :=
    (hg.contDiffOn.continuousOn_fderiv_of_isOpen hW (by simp)).mono hKW
  refine ContinuousOn.congr (f := fun u => WithLp.toLp 2 fun i => InfinitesimalGaugeAlgebra.adjointAction (star (g u))
    (C u i + InfinitesimalGaugeAlgebra.ofGaugeAlgebra (fderiv ℝ g u (EuclideanSpace.single i 1) * star (g u)))) ?_ ?_
  · refine (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.2 fun i => ?_)
    refine continuousOn_adjointAction hg1.star (((PiLp.continuous_apply 2 _ i).comp_continuousOn hC).add
      (InfinitesimalGaugeAlgebra.ofGaugeAlgebra.continuous.comp_continuousOn ((hd.clm_apply continuousOn_const).mul hg1.star)))
  · intro u hu
    refine PiLp.ext fun i => ?_
    simp only [PiLp.toLp_apply]
    rw [heq u hu]
    exact eq_adjointAction_star_gaugeTransform_flat_add g B u (hg.mem_unitary u (hKW hu)) i

theorem continuous_cotangentTensorMap_id : Continuous (fun p : (RealFourSpace →L[ℝ] RealFourSpace) × CotangentTensor (InfinitesimalGaugeAlgebra r s) =>
    pullbackTensorMap p.1 (ContinuousLinearMap.id ℝ (InfinitesimalGaugeAlgebra r s)) p.2) := by
  have : (fun p : (RealFourSpace →L[ℝ] RealFourSpace) × CotangentTensor (InfinitesimalGaugeAlgebra r s) => pullbackTensorMap p.1 (ContinuousLinearMap.id ℝ (InfinitesimalGaugeAlgebra r s)) p.2) =
      fun p => WithLp.toLp 2 fun i => ∑ j, (p.1 (EuclideanSpace.single i 1)) j • p.2 j := by
    funext p
    refine PiLp.ext fun i => ?_
    simp [cotangentTensorMap_apply_eq_sum]
  rw [this]
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => continuous_finsetSum _ fun j _ => ?_)
  have h1 : Continuous fun p : (RealFourSpace →L[ℝ] RealFourSpace) × CotangentTensor (InfinitesimalGaugeAlgebra r s) => (p.1 (EuclideanSpace.single i 1)) j :=
    (PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) j).comp
      (continuous_fst.clm_apply (continuous_const (y := EuclideanSpace.single i (1 : ℝ))))
  have h2 : Continuous fun p : (RealFourSpace →L[ℝ] RealFourSpace) × CotangentTensor (InfinitesimalGaugeAlgebra r s) => p.2 j :=
    (PiLp.continuous_apply 2 (fun _ : Fin 4 => InfinitesimalGaugeAlgebra r s) j).comp continuous_snd
  exact h1.smul h2

def coordinateComponents (p : (RealFourSpace →L[ℝ] RealFourSpace) × CotangentTensor (InfinitesimalGaugeAlgebra r s)) : CotangentTensor (InfinitesimalGaugeAlgebra r s) :=
  pullbackTensorMap p.1.inverse (ContinuousLinearMap.id ℝ (InfinitesimalGaugeAlgebra r s)) p.2
def invertibleFramePairs (r s : ℕ) : Set ((RealFourSpace →L[ℝ] RealFourSpace) × CotangentTensor (InfinitesimalGaugeAlgebra r s)) := {p | p.1.IsInvertible}
theorem isOpen_invertibleFramePairs : IsOpen (invertibleFramePairs r s) :=
  (ContinuousLinearEquiv.isOpen (𝕜 := ℝ) (E := RealFourSpace) (F := RealFourSpace)).preimage continuous_fst
theorem continuousOn_coordinateComponents : ContinuousOn (coordinateComponents (r := r) (s := s)) (invertibleFramePairs r s) := by
  intro p hp
  obtain ⟨M, hM⟩ := hp
  have h1 : ContinuousAt (fun q : (RealFourSpace →L[ℝ] RealFourSpace) × CotangentTensor (InfinitesimalGaugeAlgebra r s) => (q.1.inverse, q.2)) p := by
    refine ContinuousAt.prodMk ?_ continuousAt_snd
    have h0 : ContinuousAt (ContinuousLinearMap.inverse : (RealFourSpace →L[ℝ] RealFourSpace) → (RealFourSpace →L[ℝ] RealFourSpace)) p.1 := by
      rw [← hM]
      exact (contDiffAt_map_inverse (𝕜 := ℝ) (n := 0) M).continuousAt
    exact h0.comp continuousAt_fst
  exact (continuous_cotangentTensorMap_id.continuousAt.comp h1).continuousWithinAt

theorem eventually_mapsTo_and_tendstoUniformlyOn_comp {ι X Y Z : Type} [PseudoMetricSpace X] [PseudoMetricSpace Y] [ProperSpace Y]
    [PseudoMetricSpace Z] {l : Filter ι} (Φ : Y → Z) (S : Set Y) (hS : IsOpen S)
    (hΦ : ContinuousOn Φ S) {K : Set X} (hK : IsCompact K) (F : ι → X → Y) (F₀ : X → Y)
    (hF0 : ContinuousOn F₀ K) (hmaps : MapsTo F₀ K S) (hconv : TendstoUniformlyOn F F₀ l K) :
    (∀ᶠ n in l, MapsTo (F n) K S) ∧
      TendstoUniformlyOn (fun n u => Φ (F n u)) (fun u => Φ (F₀ u)) l K := by
  have hQ : IsCompact (F₀ '' K) := hK.image_of_continuousOn hF0
  obtain ⟨δ, hδ, hδS⟩ := hQ.exists_cthickening_subset_open hS (by
    rintro _ ⟨u, hu, rfl⟩; exact hmaps hu)
  have hC : IsCompact (cthickening δ (F₀ '' K)) := hQ.cthickening
  have huc : UniformContinuousOn Φ (cthickening δ (F₀ '' K)) :=
    hC.uniformContinuousOn_of_continuous (hΦ.mono hδS)
  rw [Metric.tendstoUniformlyOn_iff] at hconv ⊢
  have near : ∀ u ∈ K, ∀ y, dist (F₀ u) y < δ → y ∈ cthickening δ (F₀ '' K) := fun u hu y hy =>
    mem_cthickening_of_dist_le y (F₀ u) δ _ (mem_image_of_mem _ hu) (by rw [dist_comm]; exact hy.le)
  refine ⟨?_, fun ε hε => ?_⟩
  · filter_upwards [hconv δ hδ] with n hn u hu
    exact hδS (near u hu _ (hn u hu))
  · obtain ⟨η, hη, hηΦ⟩ := Metric.uniformContinuousOn_iff.1 huc ε hε
    filter_upwards [hconv (min η δ) (lt_min hη hδ)] with n hn u hu
    exact hηΦ _ (self_subset_cthickening _ (mem_image_of_mem _ hu)) _
      (near u hu _ ((hn u hu).trans_le (min_le_right _ _))) ((hn u hu).trans_le (min_le_left _ _))

theorem exists_isOpen_superset_eventually_isSmoothUnitaryOn {ι : Type} {l : Filter ι} {g : ι → RealFourSpace → GaugeAmbientAlgebra r s} {O K : Set RealFourSpace} (hO : IsOpen O)
    (hK : IsCompact K) (hKO : K ⊆ O) (hu : EventuallyUnitaryLocally l g O) :
    ∃ W, IsOpen W ∧ K ⊆ W ∧ W ⊆ O ∧ ∀ᶠ n in l, IsSmoothUnitaryOn (g n) W := by
  unfold EventuallyUnitaryLocally at hu
  choose! ρ hρ hev using hu
  obtain ⟨t, htK, hcov⟩ := hK.elim_nhds_subcover (fun x => ball x (ρ x))
    (fun x hx => ball_mem_nhds x (hρ x (hKO hx)))
  refine ⟨(⋃ x ∈ t, ball x (ρ x)) ∩ O, (isOpen_biUnion fun _ _ => isOpen_ball).inter hO,
    fun x hx => ⟨hcov hx, hKO hx⟩, inter_subset_right, ?_⟩
  filter_upwards [(Filter.eventually_all_finset t).2 fun x hx => hev x (hKO (htK x hx))] with n hn
  refine ⟨contDiffOn_of_locally_contDiffOn fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨z, hz, hxz⟩ := mem_iUnion₂.1 hx.1
    exact ⟨ball z (ρ z), isOpen_ball, hxz, (hn z hz).contDiffOn.mono inter_subset_right⟩
  · obtain ⟨z, hz, hxz⟩ := mem_iUnion₂.1 hx.1
    exact (hn z hz).mem_unitary x hxz

end SegmentTransportContinuity
end MonopoleEquations
