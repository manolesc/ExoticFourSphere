import MonopoleEquations.ThinTubeGluing.FieldDerivativeDifferenceBounds
open scoped ContDiff Topology
open Set Filter Metric
noncomputable section
namespace MonopoleEquations
namespace FrameJetLinearization
open PlanarFieldEquations DeckPeriodicTubeSolutions

def symbolContraction : (RealFourSpace →L[ℝ] RealFourSpace) →L[ℝ] ((RealFourSpace →L[ℝ] FieldSpace) →L[ℝ] DeformationTarget) :=
  ∑ i, (ContinuousLinearMap.compL ℝ (RealFourSpace →L[ℝ] FieldSpace) FieldSpace DeformationTarget (deformationSymbol i)) ∘L
    (ContinuousLinearMap.id ℝ (RealFourSpace →L[ℝ] FieldSpace)).flip ∘L (ContinuousLinearMap.apply ℝ RealFourSpace (stdBasisVector i))

theorem symbolContraction_apply (P : RealFourSpace →L[ℝ] RealFourSpace) (L : RealFourSpace →L[ℝ] FieldSpace) : symbolContraction P L = ∑ i, deformationSymbol i (L (P (stdBasisVector i))) := by
  simp [symbolContraction]

def spinorEquationEmbedding : (MatterSpace →L[ℝ] EquationSpace) →L[ℝ] (FieldSpace →L[ℝ] DeformationTarget) :=
  (ContinuousLinearMap.compL ℝ FieldSpace MatterSpace DeformationTarget).flip (orthogonalSumSnd _ _) ∘L (ContinuousLinearMap.compL ℝ MatterSpace EquationSpace DeformationTarget equationInclusion)

theorem spinorEquationEmbedding_apply (M : MatterSpace →L[ℝ] EquationSpace) (w : FieldSpace) : spinorEquationEmbedding M w = equationInclusion (M w.snd) := rfl

theorem contDiffOn_spinorEquationEmbedding_comp {f : RealFourSpace → MatterSpace →L[ℝ] EquationSpace} {U : Set RealFourSpace} (hf : ContDiffOn ℝ ∞ f U) :
    ContDiffOn ℝ ∞ (fun y => spinorEquationEmbedding (f y)) U := spinorEquationEmbedding.contDiff.comp_contDiffOn hf

theorem iteratedFDerivNormLe_neg {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {f : RealFourSpace → W} {x : RealFourSpace} {k : ℕ} {C : ℝ}
    (h : IteratedFDerivNormLe f x k C) : IteratedFDerivNormLe (fun y => -f y) x k C := by
  intro j hj
  have : iteratedFDeriv ℝ j (fun y => -f y) x = -iteratedFDeriv ℝ j f x := iteratedFDeriv_neg_apply
  rw [this, norm_neg]
  exact h j hj

theorem jetNormSq_le_of_iteratedFDerivNormLe {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {f : RealFourSpace → W} {x : RealFourSpace} {k : ℕ}
    {η θ' : ℝ} (h : IteratedFDerivNormLe f x k η) (h1 : η ≤ 1) (h2 : ((k : ℝ) + 1) * η ≤ θ') : jetNormSq k f x ≤ θ' := by
  have h0 := h.nonneg
  unfold jetNormSq
  calc ∑ j ∈ Finset.range (k + 1), ‖iteratedFDeriv ℝ j f x‖ ^ 2 ≤ ∑ j ∈ Finset.range (k + 1), η ^ 2 := by
        apply Finset.sum_le_sum
        intro j hj
        have := h j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
        gcongr
    _ = ((k : ℝ) + 1) * η ^ 2 := by simp
    _ ≤ ((k : ℝ) + 1) * η := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        nlinarith
    _ ≤ θ' := h2

end FrameJetLinearization

set_option maxHeartbeats 1600000 in
open FrameJetLinearization PlanarFieldEquations DeckPeriodicTubeSolutions in
theorem deformationOperatorContinuousInBackground [Fact DeformationOperatorCalculus] [Fact CoverCoordinateDeckProperties] : DeformationOperatorContinuousInBackground := by
  intro k J θ' N₀ z hθ' hN₀ hz
  obtain ⟨hwf, -, -, -, -, -, -, -, -, -, hTT, hbox, -⟩ := (Fact.out : CoverCoordinateDeckProperties)
  have hOp := (Fact.out : DeformationOperatorCalculus)
  have hwfc : ContDiff ℝ ∞ branchedCoverMetric.orthonormalFrame := contDiffOn_univ.1 hwf.contDiffOn
  have h0N : ∀ U : Set RealFourSpace, ContDiffOn ℝ ∞ (fun p : RealFourSpace × MatterSpace => (0 : RealFourSpace → MatterSpace → EquationSpace) p.1 p.2) (U ×ˢ univ) :=
    fun U => (contDiffOn_const (c := (0 : EquationSpace))).congr (fun _ _ => rfl)
  have h0eq : ∀ U : Set RealFourSpace, ∀ x ∈ U, ∀ g ∈ unitary (GaugeAmbientAlgebra 2 2), ∀ v,
      (0 : RealFourSpace → MatterSpace → EquationSpace) x (bifundamentalDoubletFirstRep.groupAction g v) = equationSymmetryAction (1, 1, g) ((0 : RealFourSpace → MatterSpace → EquationSpace) x v) := by
    intros; simp
  obtain ⟨b0, hb0s, hb0⟩ := (hOp.2 branchedCoverMetric.orthonormalFrame univ 0 z hwf (h0N univ) hz.contDiffOn (h0eq univ)).1
  obtain ⟨η, hη⟩ : ∃ η, η = min 1 (θ' / ((k : ℝ) + 1)) := ⟨_, rfl⟩
  have hη0 : 0 < η := by rw [hη]; positivity
  have hη1 : η ≤ 1 := hη ▸ min_le_left _ _
  have hη2 : ((k : ℝ) + 1) * η ≤ θ' := by
    have : η ≤ θ' / ((k : ℝ) + 1) := hη ▸ min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  obtain ⟨nN, hnN⟩ : ∃ nN, nN = ‖spinorEquationEmbedding‖ := ⟨_, rfl⟩
  have hnN0 : 0 ≤ nN := by rw [hnN]; positivity
  obtain ⟨nA, hnA⟩ : ∃ nA, nA = ‖symbolContraction‖ := ⟨_, rfl⟩
  have hnA0 : 0 ≤ nA := by rw [hnA]; positivity
  obtain ⟨θB, hθB, hB⟩ := exists_iteratedFDerivNormLe_linearizedDeformationMap_sub k J (η / 2) (by positivity) z hz
  obtain ⟨θN, hθN, hN⟩ := exists_iteratedFDerivNormLe_fderiv_apply_sub k J (η / 2 / (nN + 1)) (by positivity) N₀ z hN₀ hz
  refine ⟨min (min θB θN) (η / (nA + 1)), by positivity, ?_⟩
  intro L ρ e N c hJ hBg hCl hc hcz
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = min (min θB θN) (η / (nA + 1)) := ⟨_, rfl⟩
  rw [← hθ] at hCl hcz
  have hθB' : θ ≤ θB := hθ ▸ (min_le_left _ _).trans (min_le_left _ _)
  have hθN' : θ ≤ θN := hθ ▸ (min_le_left _ _).trans (min_le_right _ _)
  have hθA : θ ≤ η / (nA + 1) := hθ ▸ min_le_right _ _
  have hθ0 : 0 ≤ θ := by rw [hθ]; positivity
  have he : e.IsSmoothOn (tube ρ) := hBg.isTransition_screw.isLocalIsometry.source_smoothOn
  have hNs := hBg.contDiffOn_rhs
  have hU := (hTT ρ).1
  obtain ⟨b, hbs, hb⟩ := (hOp.2 e (tube ρ) 0 c he (h0N _) hc (h0eq _)).1
  have hfr : ∀ x ∈ box 4 J, IteratedFDerivNormLe (fun y => e y - branchedCoverMetric.orthonormalFrame y) x (k + 1) θ := fun x hx j hj => hCl.norm_iteratedFDeriv_frame_sub_le x hx j hj
  have hcz' : ∀ x ∈ box 4 J, IteratedFDerivNormLe (fun y => c y - z y) x k θ := fun x hx j hj => hcz x hx j hj
  have hrhs : ∀ x ∈ box 4 J, ∀ v : MatterSpace, IteratedFDerivNormLe (fun p : RealFourSpace × MatterSpace => N p.1 p.2 - N₀ p.1 p.2) (x, v) (k + 1) θ :=
    fun x hx v j hj => hCl.norm_iteratedFDeriv_rhs_sub_le x hx v j hj
  have PB := hB ρ e c hJ he hc (fun x hx => (hfr x hx).mono le_rfl hθB')
    (fun x hx => (hcz' x hx).mono le_rfl hθB')
  have PN := hN ρ N c hJ hNs hc (fun x hx v => (hrhs x hx v).mono le_rfl hθN')
    (fun x hx => (hcz' x hx).mono le_rfl hθN')
  have hO : IsOpen (tube ρ ×ˢ (univ : Set MatterSpace)) := hU.prod isOpen_univ
  have hDN : ContDiffOn ℝ ∞ (fun y => fderiv ℝ (N y) (c y).snd) (tube ρ) := contDiffOn_fderiv_apply_field hU hNs hc
  have hDN0 : ContDiff ℝ ∞ (fun y => fderiv ℝ (N₀ y) (z y).snd) := contDiff_fderiv_apply_field hN₀ hz
  have hdd : ContDiffOn ℝ ∞ (fun y => fderiv ℝ (N y) (c y).snd - fderiv ℝ (N₀ y) (z y).snd) (tube ρ) :=
    hDN.sub hDN0.contDiffOn
  have hbb : ContDiffOn ℝ ∞ (fun y => b0 y - b y) (tube ρ) := (hb0s.mono (subset_univ _)).sub hbs
  have hιN := contDiffOn_spinorEquationEmbedding_comp hdd
  have hew : ContDiffOn ℝ ∞ (fun y => e y - branchedCoverMetric.orthonormalFrame y) (tube ρ) := he.contDiffOn.sub hwfc.contDiffOn
  refine ⟨fun y => (-symbolContraction) (e y - branchedCoverMetric.orthonormalFrame y),
    fun y => (b0 y - b y) + spinorEquationEmbedding (fderiv ℝ (N y) (c y).snd - fderiv ℝ (N₀ y) (z y).snd),
    (-symbolContraction).contDiff.comp_contDiffOn hew, hbb.add hιN, fun x hx => ⟨?_, ?_⟩, ?_⟩
  · have hxU := mem_tube_of_mem_box hJ hx
    have J1 := iteratedFDerivNormLe_continuousLinearMap_comp (-symbolContraction) (hew.contDiffAt (hU.mem_nhds hxU)) ((hfr x hx).mono (k' := k) (by omega) le_rfl)
    refine jetNormSq_le_of_iteratedFDerivNormLe (J1.mono le_rfl ?_) hη1 hη2
    rw [norm_neg, ← hnA]
    calc nA * θ ≤ nA * (η / (nA + 1)) := mul_le_mul_of_nonneg_left hθA hnA0
      _ ≤ η := mul_div_add_one_le hnA0 hη0.le
  · have hxU := mem_tube_of_mem_box hJ hx
    have hn := hU.mem_nhds hxU
    have J1 : IteratedFDerivNormLe (fun y => b0 y - b y) x k (η / 2) := by
      refine iteratedFDerivNormLe_congr ?_ (iteratedFDerivNormLe_neg (PB x hx))
      filter_upwards [hn] with y hy
      rw [coeff_eq_linearizedDeformationMap (differentiableAt_of_contDiffOn_of_isOpen he.contDiffOn hU hy) (fun v hv => hb v y hy hv),
        coeff_eq_linearizedDeformationMap (hwfc.differentiable (by simp) y) (fun v hv => hb0 v y trivial hv), neg_sub]
    have J2 := iteratedFDerivNormLe_continuousLinearMap_comp spinorEquationEmbedding (hdd.contDiffAt hn) (PN x hx)
    have J := iteratedFDerivNormLe_add (hbb.contDiffAt hn) (hιN.contDiffAt hn) J1 J2
    refine jetNormSq_le_of_iteratedFDerivNormLe (J.mono le_rfl ?_) hη1 hη2
    rw [← hnN]
    have : nN * (η / 2 / (nN + 1)) ≤ η / 2 := mul_div_add_one_le hnN0 (by positivity)
    linarith
  · intro v x hx hv
    rw [deformationOperator_eq_sub_equationInclusion e N c v x, deformationOperator_eq_sub_equationInclusion branchedCoverMetric.orthonormalFrame N₀ z v x, hb v x hx hv, hb0 v x trivial hv]
    have hA : ((-symbolContraction) (e x - branchedCoverMetric.orthonormalFrame x)) (fderiv ℝ v x) = ∑ i, deformationSymbol i (fderiv ℝ v x (branchedCoverMetric.orthonormalFrame x (stdBasisVector i))) -
        ∑ i, deformationSymbol i (fderiv ℝ v x (e x (stdBasisVector i))) := by
      rw [ContinuousLinearMap.neg_apply, ContinuousLinearMap.neg_apply, symbolContraction_apply, ← Finset.sum_sub_distrib,
        ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [ContinuousLinearMap.sub_apply, map_sub, map_sub, neg_sub]
    have hB : ((b0 x - b x) + spinorEquationEmbedding (fderiv ℝ (N x) (c x).snd - fderiv ℝ (N₀ x) (z x).snd)) (v x) =
        b0 x (v x) - b x (v x) + (equationInclusion (fderiv ℝ (N x) (c x).snd (v x).snd) -
          equationInclusion (fderiv ℝ (N₀ x) (z x).snd (v x).snd)) := by
      rw [ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply, spinorEquationEmbedding_apply,
        ContinuousLinearMap.sub_apply, map_sub]
    simp only [symbolFrameOperator, firstOrderOp, Frame.directionalDeriv, Frame.basisVector]
    rw [hA, hB]
    simp only [stdBasisVector]
    abel

open FrameJetLinearization in
instance instFactDeformationDerivFormula [Fact DeformationOperatorCalculus] [Fact CoverCoordinateDeckProperties] : Fact DeformationOperatorContinuousInBackground := ⟨deformationOperatorContinuousInBackground⟩

end MonopoleEquations
