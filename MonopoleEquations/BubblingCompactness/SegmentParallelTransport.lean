import MonopoleEquations.RoundFourSphere.ParallelTransportStatements
open scoped ContDiff Topology RealInnerProductSpace Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace RadialGaugeUniqueness

variable {r s : ℕ}

theorem structureCoeff_flat (i j k : Fin 4) (x : RealFourSpace) : Frame.flat.structureCoeff i j k x = 0 := by
  have : VectorField.lieBracket ℝ (Frame.flat.basisVector i) (Frame.flat.basisVector j) x = 0 := by
    have hv : ∀ a, Frame.flat.basisVector a = fun _ => EuclideanSpace.single a (1 : ℝ) := fun a => rfl
    simp [VectorField.lieBracket, hv]
  simp [Frame.structureCoeff, this]

theorem star_toGaugeAlgebra (ξ : InfinitesimalGaugeAlgebra r s) : star (InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ) = -InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ := by
  refine Prod.ext (funext fun a => ?_) (funext fun c => ?_)
  · simp only [Prod.fst_star, Pi.star_apply, Prod.fst_neg, Pi.neg_apply]
    ext <;> simp [InfinitesimalGaugeAlgebra.toGaugeAlgebra, imaginaryQuaternion]
  · simp only [Prod.snd_star, Pi.star_apply, Prod.snd_neg, Pi.neg_apply]
    apply Complex.ext <;> simp [InfinitesimalGaugeAlgebra.toGaugeAlgebra]

theorem sum_smul_single_eq (w : RealFourSpace) : ∑ m, w m • EuclideanSpace.single m (1 : ℝ) = w := by
  ext k; simp [Finset.sum_apply, Pi.single_apply]

theorem directionalDeriv_flat {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] (i : Fin 4) (f : RealFourSpace → W) (x : RealFourSpace) :
    Frame.flat.directionalDeriv i f x = fderiv ℝ f x (EuclideanSpace.single i 1) := rfl

theorem fieldStrength_flat_eq (A : GaugePotential r s) (x : RealFourSpace) (i j : Fin 4) : fieldStrength Frame.flat A x i j =
    fderiv ℝ (fun y => A y j) x (EuclideanSpace.single i 1) -
      fderiv ℝ (fun y => A y i) x (EuclideanSpace.single j 1) + InfinitesimalGaugeAlgebra.bracket (A x i) (A x j) := by
  show Frame.flat.directionalDeriv i (fun y => A y j) x - Frame.flat.directionalDeriv j (fun y => A y i) x + InfinitesimalGaugeAlgebra.bracket (A x i) (A x j) -
      ∑ k, Frame.flat.structureCoeff i j k x • A x k = _
  simp [structureCoeff_flat, directionalDeriv_flat]

theorem segmentParallelTransport_mem_unitary [Fact SegmentTransportProperties] {A : GaugePotential r s} (hA : ContDiff ℝ ∞ A) (x y : RealFourSpace) :
    segmentParallelTransport A x y ∈ unitary (GaugeAmbientAlgebra r s) :=
  ((Fact.out : SegmentTransportProperties) r s univ A isOpen_univ convex_univ hA.contDiffOn).1 x trivial y trivial |>.1

theorem isSmoothUnitaryOn_segmentParallelTransport [Fact SegmentTransportProperties] {A : GaugePotential r s} (hA : ContDiff ℝ ∞ A) :
    IsSmoothUnitaryOn (fun w => segmentParallelTransport A w 0) univ := by
  have h := ((Fact.out : SegmentTransportProperties) r s univ A isOpen_univ convex_univ hA.contDiffOn).2.1
  rw [univ_prod_univ, contDiffOn_univ] at h
  refine ⟨?_, fun x _ => segmentParallelTransport_mem_unitary hA x 0⟩
  exact (h.comp (contDiff_id.prodMk contDiff_const)).contDiffOn

theorem segmentParallelTransport_smul_zero [Fact SegmentTransportProperties] {A : GaugePotential r s} (hA : ContDiff ℝ ∞ A) (w : RealFourSpace) {t : ℝ} (ht : 0 ≤ t) :
    segmentParallelTransport A (t • w) 0 = segmentParallelTransport A w 0 * star (segmentParallelTransport A w (t • w)) := by
  have H := ((Fact.out : SegmentTransportProperties) r s univ A isOpen_univ convex_univ hA.contDiffOn).1
  rcases le_total t 1 with h1 | h1
  · have hm : t • w ∈ segment ℝ w 0 := ⟨t, 1 - t, ht, by linarith, by ring, by simp⟩
    have e := (H w trivial 0 trivial).2.2.2 (t • w) hm
    rw [e, mul_assoc, Unitary.mul_star_self_of_mem (segmentParallelTransport_mem_unitary hA w (t • w)), mul_one]
  · have ht0 : 0 < t := by linarith
    have hm : w ∈ segment ℝ (t • w) 0 :=
      ⟨t⁻¹, 1 - t⁻¹, by positivity, by rw [sub_nonneg]; exact inv_le_one_of_one_le₀ h1, by ring,
        by simp [smul_smul, inv_mul_cancel₀ ht0.ne']⟩
    have e := (H (t • w) trivial 0 trivial).2.2.2 w hm
    rw [e, (H w trivial (t • w) trivial).2.1]

theorem starModule_real_quaternion : StarModule ℝ ℍ := ⟨fun c q => by ext <;> simp⟩
attribute [local instance] starModule_real_quaternion

theorem differentiableAt_segmentParallelTransport [Fact SegmentTransportProperties] {A : GaugePotential r s} (hA : ContDiff ℝ ∞ A) (w : RealFourSpace) :
    DifferentiableAt ℝ (fun w => segmentParallelTransport A w 0) w :=
  ((contDiffOn_univ.mp (isSmoothUnitaryOn_segmentParallelTransport hA).contDiffOn).differentiable (by simp)) w

theorem fderiv_segmentParallelTransport_apply_self [Fact SegmentTransportProperties] {A : GaugePotential r s} (hA : ContDiff ℝ ∞ A) (w : RealFourSpace) :
    fderiv ℝ (fun w => segmentParallelTransport A w 0) w w = segmentParallelTransport A w 0 * InfinitesimalGaugeAlgebra.toGaugeAlgebra (contract w (A w)) := by
  have H := ((Fact.out : SegmentTransportProperties) r s univ A isOpen_univ convex_univ hA.contDiffOn).2.2.1 w trivial w
  have hL : HasDerivAt (fun τ : ℝ => segmentParallelTransport A w (w + τ • w)) (-InfinitesimalGaugeAlgebra.toGaugeAlgebra (contract w (A w))) 0 := H
  have h2 : HasDerivAt (fun τ : ℝ => segmentParallelTransport A w 0 * star (segmentParallelTransport A w (w + τ • w)))
      (segmentParallelTransport A w 0 * InfinitesimalGaugeAlgebra.toGaugeAlgebra (contract w (A w))) 0 := by
    have := hL.star.const_mul (segmentParallelTransport A w 0)
    have e : star (-InfinitesimalGaugeAlgebra.toGaugeAlgebra (contract w (A w))) = InfinitesimalGaugeAlgebra.toGaugeAlgebra (contract w (A w)) := by
      rw [star_neg, star_toGaugeAlgebra, neg_neg]
    rw [e] at this
    exact this
  have hl : HasDerivAt (fun τ : ℝ => w + τ • w) ((1 : ℝ) • w) 0 :=
    ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add w
  have hg' : HasFDerivAt (fun w => segmentParallelTransport A w 0) (fderiv ℝ (fun w => segmentParallelTransport A w 0) w) (w + (0 : ℝ) • w) := by
    simpa using (differentiableAt_segmentParallelTransport hA w).hasFDerivAt
  have h3 := hg'.comp_hasDerivAt (0 : ℝ) hl
  rw [one_smul] at h3
  have heq : (fun τ : ℝ => segmentParallelTransport A w 0 * star (segmentParallelTransport A w (w + τ • w))) =ᶠ[𝓝 0]
      ((fun w => segmentParallelTransport A w 0) ∘ fun τ : ℝ => w + τ • w) := by
    filter_upwards [Ioi_mem_nhds (show (-1 : ℝ) < 0 by norm_num)] with τ hτ
    have e : w + τ • w = (1 + τ) • w := by module
    simp only [Function.comp_apply, e]
    rw [segmentParallelTransport_smul_zero hA w (by simp at hτ; linarith)]
  exact h3.unique (h2.congr_of_eventuallyEq heq.symm)

theorem continuousLinearMap_apply_eq_sum_smul_single {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] (L : RealFourSpace →L[ℝ] W) (w : RealFourSpace) :
    L w = ∑ m, w m • L (EuclideanSpace.single m 1) := by
  calc L w = L (∑ m, w m • EuclideanSpace.single m (1 : ℝ)) := by rw [sum_smul_single_eq]
    _ = _ := by simp [map_sum, map_smul]

theorem adjointAction_eq (g : GaugeAmbientAlgebra r s) (ξ : InfinitesimalGaugeAlgebra r s) : InfinitesimalGaugeAlgebra.adjointAction g ξ = InfinitesimalGaugeAlgebra.ofGaugeAlgebra (g * InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ * star g) := by
  simp [InfinitesimalGaugeAlgebra.adjointAction, InfinitesimalGaugeAlgebra.mulLeftRight]

theorem contract_gaugeTransform_eq_zero [Fact SegmentTransportProperties] {A : GaugePotential r s} (hA : ContDiff ℝ ∞ A) (w : RealFourSpace) :
    contract w (gaugeTransform Frame.flat (fun w => segmentParallelTransport A w 0) A w) = 0 := by
  set g : RealFourSpace → GaugeAmbientAlgebra r s := fun w => segmentParallelTransport A w 0 with hg
  have hd := fderiv_segmentParallelTransport_apply_self hA w
  rw [← hg] at hd
  show ∑ m, w m • (InfinitesimalGaugeAlgebra.adjointAction (g w) (A w m) - InfinitesimalGaugeAlgebra.ofGaugeAlgebra (Frame.flat.directionalDeriv m g w * star (g w))) = 0
  have e1 : ∑ m, w m • (InfinitesimalGaugeAlgebra.adjointAction (g w) (A w m) - InfinitesimalGaugeAlgebra.ofGaugeAlgebra (Frame.flat.directionalDeriv m g w * star (g w))) =
      InfinitesimalGaugeAlgebra.adjointAction (g w) (contract w (A w)) - InfinitesimalGaugeAlgebra.ofGaugeAlgebra (fderiv ℝ g w w * star (g w)) := by
    rw [continuousLinearMap_apply_eq_sum_smul_single (fderiv ℝ g w) w]
    simp [contract, directionalDeriv_flat, smul_sub, Finset.sum_sub_distrib, map_sum, map_smul, Finset.sum_mul]
  rw [e1, hd, adjointAction_eq, sub_self]

end RadialGaugeUniqueness
end MonopoleEquations
