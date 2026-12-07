import MonopoleEquations.BubblingCompactness.GaugeFixingStatements
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace StarShapedContraction

variable {r s : ℕ}

def starContraction (q : RealFourSpace) (p : ℝ × RealFourSpace) : RealFourSpace := q + Real.smoothTransition p.1 • (p.2 - q)

theorem contDiff_starContraction (q : RealFourSpace) : ContDiff ℝ ∞ (starContraction q) := by
  unfold starContraction
  exact contDiff_const.add
    ((Real.smoothTransition.contDiff.comp contDiff_fst).smul (contDiff_snd.sub contDiff_const))

theorem hasFDerivAt_starContraction (q : RealFourSpace) (t : ℝ) (x : RealFourSpace) :
    HasFDerivAt (starContraction q) (Real.smoothTransition t • (ContinuousLinearMap.snd ℝ ℝ RealFourSpace) +
      ((ContinuousLinearMap.fst ℝ ℝ RealFourSpace).smulRight (deriv Real.smoothTransition t • (x - q)))) (t, x) := by
  have hd : DifferentiableAt ℝ Real.smoothTransition t :=
    (Real.smoothTransition.contDiff (n := 1)).differentiable (by norm_num) t
  have hd' : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition t)
      (Prod.fst ((t, x) : ℝ × RealFourSpace)) := hd.hasDerivAt
  have hfst : HasFDerivAt (Prod.fst : ℝ × RealFourSpace → ℝ) (ContinuousLinearMap.fst ℝ ℝ RealFourSpace) (t, x) :=
    hasFDerivAt_fst
  have h1 : HasFDerivAt (fun p : ℝ × RealFourSpace => Real.smoothTransition p.1)
      (deriv Real.smoothTransition t • ContinuousLinearMap.fst ℝ ℝ RealFourSpace) (t, x) :=
    hd'.comp_hasFDerivAt (t, x) hfst
  have h2 : HasFDerivAt (fun p : ℝ × RealFourSpace => p.2 - q) (ContinuousLinearMap.snd ℝ ℝ RealFourSpace) (t, x) :=
    hasFDerivAt_snd.sub_const q
  have h3 := (h1.smul h2).const_add q
  refine h3.congr_fderiv ?_
  ext v <;> simp [smul_smul, mul_comm]

theorem fderiv_starContraction_apply_one_zero (q : RealFourSpace) (t : ℝ) (x : RealFourSpace) :
    fderiv ℝ (starContraction q) (t, x) (1, 0) = deriv Real.smoothTransition t • (x - q) := by
  rw [(hasFDerivAt_starContraction q t x).fderiv]; simp

theorem fderiv_starContraction_apply_zero_left (q : RealFourSpace) (t : ℝ) (x w : RealFourSpace) :
    fderiv ℝ (starContraction q) (t, x) (0, w) = Real.smoothTransition t • w := by
  rw [(hasFDerivAt_starContraction q t x).fderiv]; simp

theorem flat_structureCoeff_eq_zero (i j k : Fin 4) (x : RealFourSpace) : Frame.flat.structureCoeff i j k x = 0 := by
  have : VectorField.lieBracket ℝ (Frame.flat.basisVector i) (Frame.flat.basisVector j) x = 0 := by
    have hv : ∀ a, Frame.flat.basisVector a = fun _ => EuclideanSpace.single a (1 : ℝ) := fun a => rfl
    simp [VectorField.lieBracket, hv]
  simp [Frame.structureCoeff, this]

theorem bracket_eq_neg_swap (ξ η : InfinitesimalGaugeAlgebra r s) : InfinitesimalGaugeAlgebra.bracket ξ η = -InfinitesimalGaugeAlgebra.bracket η ξ := by
  simp [InfinitesimalGaugeAlgebra.bracket]

theorem fieldStrength_flat_eq_neg_swap (B : GaugePotential r s) (y : RealFourSpace) (m n : Fin 4) :
    fieldStrength Frame.flat B y m n = -fieldStrength Frame.flat B y n m := by
  show Frame.flat.directionalDeriv m (fun z => B z n) y - Frame.flat.directionalDeriv n (fun z => B z m) y + InfinitesimalGaugeAlgebra.bracket (B y m) (B y n) -
      ∑ k, Frame.flat.structureCoeff m n k y • B y k = -(Frame.flat.directionalDeriv n (fun z => B z m) y -
        Frame.flat.directionalDeriv m (fun z => B z n) y + InfinitesimalGaugeAlgebra.bracket (B y n) (B y m) -
      ∑ k, Frame.flat.structureCoeff n m k y • B y k)
  simp only [flat_structureCoeff_eq_zero, zero_smul, Finset.sum_const_zero, sub_zero]
  rw [bracket_eq_neg_swap (B y m) (B y n)]
  abel

theorem continuousOn_fieldStrength_flat {U : Set RealFourSpace} (hU : IsOpen U) {B : GaugePotential r s} (hB : ContDiffOn ℝ ∞ B U)
    (m n : Fin 4) : ContinuousOn (fun y => fieldStrength Frame.flat B y m n) U := by
  have comp : ∀ j, ContDiffOn ℝ ∞ (fun z => B z j) U := fun j =>
    (piLpProj (InfinitesimalGaugeAlgebra r s) j).contDiff.comp_contDiffOn hB
  have dd : ∀ i j, ContinuousOn (fun y => Frame.flat.directionalDeriv i (fun z => B z j) y) U := fun i j =>
    ((comp j).continuousOn_fderiv_of_isOpen hU (by simp)).clm_apply continuousOn_const
  have cj : ∀ j, ContinuousOn (fun z => B z j) U := fun j => (comp j).continuousOn
  have hbr : ContinuousOn (fun y => InfinitesimalGaugeAlgebra.bracket (B y m) (B y n)) U :=
    (InfinitesimalGaugeAlgebra.bracket.continuous.comp_continuousOn (cj m)).clm_apply (cj n)
  have : (fun y => fieldStrength Frame.flat B y m n) = fun y => Frame.flat.directionalDeriv m (fun z => B z n) y -
      Frame.flat.directionalDeriv n (fun z => B z m) y + InfinitesimalGaugeAlgebra.bracket (B y m) (B y n) := by
    funext y
    show _ - _ + _ - ∑ k, Frame.flat.structureCoeff m n k y • B y k = _
    simp [flat_structureCoeff_eq_zero]
  rw [this]
  exact ((dd m n).sub (dd n m)).add hbr

theorem continuousOn_adjointAction {T : Type} [TopologicalSpace T] {S : Set T} {g : T → GaugeAmbientAlgebra r s} {ξ : T → InfinitesimalGaugeAlgebra r s}
    (hg : ContinuousOn g S) (hξ : ContinuousOn ξ S) :
    ContinuousOn (fun t => InfinitesimalGaugeAlgebra.adjointAction (g t) (ξ t)) S := by
  have : (fun t => InfinitesimalGaugeAlgebra.adjointAction (g t) (ξ t)) = fun t => InfinitesimalGaugeAlgebra.ofGaugeAlgebra (g t * InfinitesimalGaugeAlgebra.toGaugeAlgebra (ξ t) * star (g t)) :=
    rfl
  rw [this]
  exact InfinitesimalGaugeAlgebra.ofGaugeAlgebra.continuous.comp_continuousOn
    ((hg.mul (InfinitesimalGaugeAlgebra.toGaugeAlgebra.continuous.comp_continuousOn hξ)).mul hg.star)

theorem sum_mul_smul_eq_zero_of_antisymm {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] (F : Fin 4 → Fin 4 → W)
    (hF : ∀ m n, F m n = -F n m) (v : Fin 4 → ℝ) : ∑ i, ∑ m, (v i * v m) • F m i = 0 := by
  have h : ∑ i, ∑ m, (v i * v m) • F m i = -∑ i, ∑ m, (v i * v m) • F m i := by
    conv_lhs => rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib, ← smul_neg]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun m _ => ?_
    rw [hF i m, mul_comm]
  have h2 : (2 : ℝ) • ∑ i, ∑ m, (v i * v m) • F m i = 0 := by
    rw [two_smul]; nth_rw 1 [h]; simp
  simpa using h2

theorem sum_smul_sum_single_eq_zero_of_antisymm (F : Fin 4 → Fin 4 → InfinitesimalGaugeAlgebra r s) (hF : ∀ m n, F m n = -F n m) (v : RealFourSpace) (a b : ℝ) :
    ∑ i, v i • (∑ m, ∑ n, ((a • v) m * (b • (EuclideanSpace.single i (1 : ℝ) : RealFourSpace)) n) • F m n) = 0 := by
  have h1 : ∀ i, (∑ m, ∑ n, ((a • v) m * (b • (EuclideanSpace.single i (1 : ℝ) : RealFourSpace)) n) • F m n) =
      ∑ m, (a * v m * b) • F m i := by
    intro i
    refine Finset.sum_congr rfl fun m _ => ?_
    simp [ite_smul]
  have h2 := sum_mul_smul_eq_zero_of_antisymm F hF v
  have h3 : ∑ i, v i • ∑ m, (a * v m * b) • F m i = (a * b) • ∑ i, ∑ m, (v i * v m) • F m i := by
    simp only [Finset.smul_sum, smul_smul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun m _ => ?_
    congr 1; ring
  simp only [h1]
  rw [h3, h2, smul_zero]

end StarShapedContraction

open StarShapedContraction in
theorem radialGaugeExists [Fact ContractionGaugeExists] [Fact FieldStrengthPullbackNaturality] : RadialGaugeExists := by
  intro r s e U q A he hst hA
  have hU : IsOpen U := he.isOpen
  have hflat : Frame.flat.IsSmoothOn U := ⟨hU, contDiffOn_const, fun x _ => by
    show (ContinuousLinearMap.id ℝ RealFourSpace).IsInvertible
    exact ⟨ContinuousLinearEquiv.refl ℝ RealFourSpace, rfl⟩⟩
  have hfr : ∀ x ∈ U, fderiv ℝ id x ∘L Frame.flat x = e (id x) ∘L e.coframe x := by
    intro x hx
    have h := (he.isInvertible x hx).self_comp_inverse
    simpa [Frame.flat, Frame.coframe] using h.symm
  have pc := (Fact.out : FieldStrengthPullbackNaturality) r s Frame.flat e U U id e.coframe A hflat he contDiffOn_id
    (mapsTo_id U) hfr hA
  have hB : ContDiffOn ℝ ∞ (coordinatePotential e A) U := pc.1
  have hH : ContDiffOn ℝ ∞ (starContraction q) (univ ×ˢ U) := (contDiff_starContraction q).contDiffOn
  have hmaps : MapsTo (starContraction q) (univ ×ˢ U) U := by
    rintro ⟨t, x⟩ ⟨-, hx⟩
    exact hst.add_smul_sub_mem hx (Real.smoothTransition.nonneg t) (Real.smoothTransition.le_one t)
  have hend : ∀ x ∈ U, starContraction q (0, x) = q ∧ starContraction q (1, x) = x := by
    intro x _
    constructor
    · simp [starContraction, Real.smoothTransition.zero_of_nonpos le_rfl]
    · simp [starContraction, Real.smoothTransition.one_of_one_le le_rfl]
  obtain ⟨g, hg, hform⟩ := (Fact.out : ContractionGaugeExists) r s U U q (starContraction q) (coordinatePotential e A) hU hU hB hH hmaps hend
  have hline : ∀ x ∈ U, ((1 : ℝ), x) ∈ Ioo (-1 : ℝ) 2 ×ˢ U := fun x hx =>
    ⟨⟨by norm_num, by norm_num⟩, hx⟩
  have hg1 : IsSmoothUnitaryOn (fun y => g (1, y)) U := by
    refine ⟨hg.contDiffOn.comp (contDiff_const.prodMk contDiff_id).contDiffOn hline, fun x hx =>
      hg.mem_unitary _ (hline x hx)⟩
  refine ⟨fun y => g (1, y), hg1, fun x hx => ?_⟩
  have hgauge : coordinatePotential e (gaugeTransform e (fun y => g (1, y)) A) x =
      gaugeTransform Frame.flat (fun y => g (1, y)) (coordinatePotential e A) x := pc.2.2.2 _ hg1.contDiffOn hx
  rw [hgauge]
  simp only [hform x hx, fderiv_starContraction_apply_one_zero, fderiv_starContraction_apply_zero_left]
  set w : RealFourSpace := x - q with hw
  let f : Fin 4 → ℝ → InfinitesimalGaugeAlgebra r s := fun i t => InfinitesimalGaugeAlgebra.adjointAction (g (t, x))
    (∑ m, ∑ n, ((deriv Real.smoothTransition t • w) m *
      (Real.smoothTransition t • (EuclideanSpace.single i (1 : ℝ) : RealFourSpace)) n) •
        fieldStrength Frame.flat (coordinatePotential e A) (starContraction q (t, x)) m n)
  have hcont : ∀ i, ContinuousOn (f i) (Icc 0 1) := by
    intro i
    have hgl : ContinuousOn (fun t : ℝ => g (t, x)) (Icc 0 1) := by
      refine hg.contDiffOn.continuousOn.comp (by fun_prop) fun t ht => ⟨⟨?_, ?_⟩, hx⟩
      · linarith [ht.1]
      · linarith [ht.2]
    have hHl : ContinuousOn (fun t : ℝ => starContraction q (t, x)) (Icc 0 1) :=
      ((contDiff_starContraction q).continuous.comp (by fun_prop)).continuousOn
    have hFl : ∀ m n, ContinuousOn
        (fun t : ℝ => fieldStrength Frame.flat (coordinatePotential e A) (starContraction q (t, x)) m n) (Icc 0 1) := fun m n =>
      (continuousOn_fieldStrength_flat hU hB m n).comp hHl fun t _ => hmaps ⟨mem_univ _, hx⟩
    have hdσ : Continuous (deriv Real.smoothTransition) :=
      (Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl
    have hσ : Continuous Real.smoothTransition := Real.smoothTransition.continuous
    refine continuousOn_adjointAction hgl (continuousOn_finsetSum _ fun m _ => continuousOn_finsetSum _ fun n _ => ?_)
    have e1 : ∀ t, (deriv Real.smoothTransition t • w) m = deriv Real.smoothTransition t * w m :=
      fun t => by simp
    have e2 : ∀ t, (Real.smoothTransition t • (EuclideanSpace.single i (1 : ℝ) : RealFourSpace)) n =
        Real.smoothTransition t * (EuclideanSpace.single i (1 : ℝ) : RealFourSpace) n := fun t => by simp
    have hc : Continuous fun t : ℝ => (deriv Real.smoothTransition t • w) m *
        (Real.smoothTransition t • (EuclideanSpace.single i (1 : ℝ) : RealFourSpace)) n := by
      simp only [e1, e2]
      fun_prop
    exact hc.continuousOn.smul (hFl m n)
  have hint : ∀ i, IntervalIntegrable (f i) volume 0 1 := fun i => by
    apply ContinuousOn.intervalIntegrable
    simpa using hcont i
  have hzero : ∀ t, ∑ i, w i • f i t = 0 := by
    intro t
    have := sum_smul_sum_single_eq_zero_of_antisymm (fun m n => fieldStrength Frame.flat (coordinatePotential e A) (starContraction q (t, x)) m n)
      (fun m n => fieldStrength_flat_eq_neg_swap _ _ m n) w (deriv Real.smoothTransition t)
      (Real.smoothTransition t)
    have h2 := congrArg (InfinitesimalGaugeAlgebra.adjointAction (g (t, x))) this
    simpa [map_sum, map_smul, f] using h2
  calc ∑ i, w i • ∫ t in (0 : ℝ)..1, f i t = ∑ i, ∫ t in (0 : ℝ)..1, w i • f i t := by
        simp only [intervalIntegral.integral_smul]
    _ = ∫ t in (0 : ℝ)..1, ∑ i, w i • f i t :=
        (intervalIntegral.integral_finsetSum fun i _ => (hint i).smul (w i)).symm
    _ = 0 := by simp [hzero]

instance instFactRadialGaugeExists [Fact ContractionGaugeExists] [Fact FieldStrengthPullbackNaturality] :
    Fact RadialGaugeExists := ⟨radialGaugeExists⟩

end MonopoleEquations
