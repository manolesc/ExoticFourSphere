import MonopoleEquations.RoundFourSphere.SelfDualTensorNormBounds
open scoped ContDiff Topology RealInnerProductSpace Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace ClutchingConjugateDecay
variable {r s : ℕ}

def invertedPotentialAtInfinity (v : TwoChartConnection r s) : GaugePotential r s := pullbackPotential v.potentialAtInfinity quaternionNegInv (fderiv ℝ quaternionNegInv)

def clutchingConjugate (v : TwoChartConnection r s) (k : RealFourSpace → GaugeAmbientAlgebra r s) (c : RealFourSpace) (h : ℍ) (x : RealFourSpace) : GaugeAmbientAlgebra r s :=
  star (v.clutchingMap x) * (k x * v.clutchingMap (quaternionAffineMap c h x))

def puncturedAffineDomain (c : RealFourSpace) (h : ℍ) : Set RealFourSpace := {0}ᶜ ∩ quaternionAffineMap c h ⁻¹' {0}ᶜ

theorem contDiff_quaternionAffineMap (c : RealFourSpace) (h : ℍ) : ContDiff ℝ ∞ (quaternionAffineMap c h) :=
  contDiff_const.add (leftRightMulCLM h 1).contDiff

theorem isOpen_puncturedAffineDomain (c : RealFourSpace) (h : ℍ) : IsOpen (puncturedAffineDomain c h) :=
  isOpen_compl_singleton.inter (isOpen_compl_singleton.preimage (contDiff_quaternionAffineMap c h).continuous)

theorem isSmoothUnitaryOn_mono {g : RealFourSpace → GaugeAmbientAlgebra r s} {U V : Set RealFourSpace} (hg : IsSmoothUnitaryOn g U) (h : V ⊆ U) : IsSmoothUnitaryOn g V :=
  ⟨hg.contDiffOn.mono h, fun x hx => hg.mem_unitary x (h hx)⟩

theorem isSmoothUnitaryOn_star {g : RealFourSpace → GaugeAmbientAlgebra r s} {U : Set RealFourSpace} (hg : IsSmoothUnitaryOn g U) :
    IsSmoothUnitaryOn (fun x => star (g x)) U :=
  ⟨GaugeAlgebraBracketFormulas.starCLM.contDiff.comp_contDiffOn hg.contDiffOn, fun x hx => Unitary.star_mem (hg.mem_unitary x hx)⟩

theorem isSmoothUnitaryOn_mul {f g : RealFourSpace → GaugeAmbientAlgebra r s} {U : Set RealFourSpace} (hf : IsSmoothUnitaryOn f U) (hg : IsSmoothUnitaryOn g U) :
    IsSmoothUnitaryOn (fun x => f x * g x) U :=
  ⟨hf.contDiffOn.mul hg.contDiffOn, fun x hx => mul_mem (hf.mem_unitary x hx) (hg.mem_unitary x hx)⟩

theorem contDiffOn_invertedPotentialAtInfinity [Fact NegInvPullbackIsConformal] (v : TwoChartConnection r s) (hv : v.IsSmoothAntiSelfDual) : ContDiffOn ℝ ∞ (invertedPotentialAtInfinity v) {0}ᶜ := by
  have := ((Fact.out : NegInvPullbackIsConformal) r s v.potentialAtInfinity univ isOpen_univ hv.contDiff_potentialAtInfinity.contDiffOn).2.1
  have e : quaternionNegInv ⁻¹' (univ : Set RealFourSpace) \ {0} = {0}ᶜ := by ext; simp
  rw [e] at this; exact this

theorem isSmoothUnitaryOn_clutchingMap (v : TwoChartConnection r s) (hv : v.IsSmoothAntiSelfDual) : IsSmoothUnitaryOn v.clutchingMap {0}ᶜ :=
  ⟨hv.isClutchingMap.1, fun y hy => hv.isClutchingMap.2 y hy⟩

theorem isSmoothUnitaryOn_clutchingMap_comp_quaternionAffineMap (v : TwoChartConnection r s) (hv : v.IsSmoothAntiSelfDual) (c : RealFourSpace) (h : ℍ) :
    IsSmoothUnitaryOn (fun x => v.clutchingMap (quaternionAffineMap c h x)) (puncturedAffineDomain c h) :=
  ⟨hv.isClutchingMap.1.comp (contDiff_quaternionAffineMap c h).contDiffOn (fun x hx => hx.2), fun x hx => hv.isClutchingMap.2 _ hx.2⟩

theorem isSmoothUnitaryOn_clutchingConjugate (v : TwoChartConnection r s) (hv : v.IsSmoothAntiSelfDual) (c : RealFourSpace) (h : ℍ) {k : RealFourSpace → GaugeAmbientAlgebra r s}
    (hk : IsSmoothUnitaryOn k univ) : IsSmoothUnitaryOn (clutchingConjugate v k c h) (puncturedAffineDomain c h) :=
  isSmoothUnitaryOn_mul (isSmoothUnitaryOn_star (isSmoothUnitaryOn_mono (isSmoothUnitaryOn_clutchingMap v hv) inter_subset_left))
    (isSmoothUnitaryOn_mul (isSmoothUnitaryOn_mono hk (subset_univ _)) (isSmoothUnitaryOn_clutchingMap_comp_quaternionAffineMap v hv c h))

theorem contDiffOn_pullbackSimilarity_invertedPotentialAtInfinity [Fact SimilarityPullbackLaws] [Fact NegInvPullbackIsConformal] (v : TwoChartConnection r s) (hv : v.IsSmoothAntiSelfDual) (c : RealFourSpace) (h : ℍ) :
    ContDiffOn ℝ ∞ (pullbackSimilarity (invertedPotentialAtInfinity v) c h) (puncturedAffineDomain c h) :=
  (((Fact.out : SimilarityPullbackLaws) r s (invertedPotentialAtInfinity v) c h).2.2.2.1 {0}ᶜ isOpen_compl_singleton (contDiffOn_invertedPotentialAtInfinity v hv)).1.mono
    inter_subset_right

theorem gaugeTransform_clutchingConjugate_eqOn_of_symmetry [Fact SimilarityPullbackLaws] [Fact CurvatureGaugeCovariant] [Fact NegInvPullbackIsConformal] (v : TwoChartConnection r s) (hv : v.IsSmoothAntiSelfDual) {c : RealFourSpace} {h : ℍ}
    {k : RealFourSpace → GaugeAmbientAlgebra r s} (hk : IsSmoothUnitaryOn k univ) (hA : v.potential = gaugeTransform Frame.flat k (pullbackSimilarity v.potential c h)) :
    EqOn (gaugeTransform Frame.flat (clutchingConjugate v k c h) (pullbackSimilarity (invertedPotentialAtInfinity v) c h)) (invertedPotentialAtInfinity v) (puncturedAffineDomain c h) := by
  intro x hx
  have hP1 := contDiffOn_invertedPotentialAtInfinity v hv
  have hsU : Frame.flat.IsSmoothOn (puncturedAffineDomain c h) := flat_isSmoothOn (isOpen_puncturedAffineDomain c h)
  have hB := contDiffOn_pullbackSimilarity_invertedPotentialAtInfinity v hv c h
  have hP1U : ContDiffOn ℝ ∞ (invertedPotentialAtInfinity v) (puncturedAffineDomain c h) := hP1.mono inter_subset_left
  have hgU : IsSmoothUnitaryOn v.clutchingMap (puncturedAffineDomain c h) := isSmoothUnitaryOn_mono (isSmoothUnitaryOn_clutchingMap v hv) inter_subset_left
  have hgm := isSmoothUnitaryOn_clutchingMap_comp_quaternionAffineMap v hv c h
  have hkU : IsSmoothUnitaryOn k (puncturedAffineDomain c h) := isSmoothUnitaryOn_mono hk (subset_univ _)
  have e1 : pullbackSimilarity v.potential c h x = gaugeTransform Frame.flat (fun x => v.clutchingMap (quaternionAffineMap c h x)) (pullbackSimilarity (invertedPotentialAtInfinity v) c h) x := by
    have : pullbackSimilarity v.potential c h x = pullbackSimilarity (gaugeTransform Frame.flat v.clutchingMap (invertedPotentialAtInfinity v)) c h x := by
      simp only [pullbackSimilarity, pullbackPotential]; rw [hv.potential_eq_gaugeTransform_pullback_of_ne_zero _ hx.2]; rfl
    rw [this]
    exact (((Fact.out : SimilarityPullbackLaws) r s (invertedPotentialAtInfinity v) c h).2.2.2.1 {0}ᶜ isOpen_compl_singleton hP1).2.2 v.clutchingMap
      hv.isClutchingMap.1 x hx.2
  have e2 : v.potential x = gaugeTransform Frame.flat k
      (gaugeTransform Frame.flat (fun x => v.clutchingMap (quaternionAffineMap c h x)) (pullbackSimilarity (invertedPotentialAtInfinity v) c h)) x := by
    conv_lhs => rw [hA]
    exact gaugeTransform_congr_apply _ _ e1
  have gc := (Fact.out : CurvatureGaugeCovariant) r s Frame.flat (puncturedAffineDomain c h) (pullbackSimilarity (invertedPotentialAtInfinity v) c h) _ hsU hB hgm
  have e3 : v.potential x = gaugeTransform Frame.flat (fun x => k x * v.clutchingMap (quaternionAffineMap c h x)) (pullbackSimilarity (invertedPotentialAtInfinity v) c h) x :=
    e2.trans (gc.2.2.2.1 k hkU hx)
  have e4 : v.potential x = gaugeTransform Frame.flat v.clutchingMap (invertedPotentialAtInfinity v) x := hv.potential_eq_gaugeTransform_pullback_of_ne_zero x hx.1
  have gc2 := (Fact.out : CurvatureGaugeCovariant) r s Frame.flat (puncturedAffineDomain c h) (invertedPotentialAtInfinity v) v.clutchingMap hsU hP1U hgU
  have gc3 := (Fact.out : CurvatureGaugeCovariant) r s Frame.flat (puncturedAffineDomain c h) (pullbackSimilarity (invertedPotentialAtInfinity v) c h) _ hsU hB
    (isSmoothUnitaryOn_mul hkU hgm)
  calc gaugeTransform Frame.flat (clutchingConjugate v k c h) (pullbackSimilarity (invertedPotentialAtInfinity v) c h) x
      = gaugeTransform Frame.flat (fun x => star (v.clutchingMap x))
          (gaugeTransform Frame.flat (fun x => k x * v.clutchingMap (quaternionAffineMap c h x)) (pullbackSimilarity (invertedPotentialAtInfinity v) c h)) x :=
        (gc3.2.2.2.1 _ (isSmoothUnitaryOn_star hgU) hx).symm
    _ = gaugeTransform Frame.flat (fun x => star (v.clutchingMap x)) (gaugeTransform Frame.flat v.clutchingMap (invertedPotentialAtInfinity v)) x :=
        gaugeTransform_congr_apply _ _ (e4.symm.trans e3).symm
    _ = invertedPotentialAtInfinity v x := gc2.2.2.2.2.1 hx

theorem fderiv_clutchingConjugate_single [Fact SimilarityPullbackLaws] [Fact CurvatureGaugeCovariant] [Fact NegInvPullbackIsConformal] (v : TwoChartConnection r s) (hv : v.IsSmoothAntiSelfDual) {c : RealFourSpace} {h : ℍ}
    {k : RealFourSpace → GaugeAmbientAlgebra r s} (hk : IsSmoothUnitaryOn k univ) (hA : v.potential = gaugeTransform Frame.flat k (pullbackSimilarity v.potential c h))
    {x : RealFourSpace} (hx : x ∈ puncturedAffineDomain c h) (i : Fin 4) :
    fderiv ℝ (clutchingConjugate v k c h) x (EuclideanSpace.single i 1) =
      clutchingConjugate v k c h x * InfinitesimalGaugeAlgebra.toGaugeAlgebra (pullbackSimilarity (invertedPotentialAtInfinity v) c h x i) - InfinitesimalGaugeAlgebra.toGaugeAlgebra (invertedPotentialAtInfinity v x i) * clutchingConjugate v k c h x := by
  have gc := (Fact.out : CurvatureGaugeCovariant) r s Frame.flat (puncturedAffineDomain c h) (pullbackSimilarity (invertedPotentialAtInfinity v) c h) (clutchingConjugate v k c h)
    (flat_isSmoothOn (isOpen_puncturedAffineDomain c h)) (contDiffOn_pullbackSimilarity_invertedPotentialAtInfinity v hv c h) (isSmoothUnitaryOn_clutchingConjugate v hv c h hk)
  have := gc.2.2.1 x hx i
  rw [gaugeTransform_clutchingConjugate_eqOn_of_symmetry v hv hk hA hx] at this
  exact this

end ClutchingConjugateDecay
end MonopoleEquations
