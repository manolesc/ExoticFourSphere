import MonopoleEquations.RoundFourSphere.ModuliChartStatements
import MonopoleEquations.BubblingCompactness.GaugeFixingStatements
import MonopoleEquations.GaugeRepresentations.GaugeAlgebraAdjointAction
open scoped ContDiff Topology RealInnerProductSpace Quaternion Manifold
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace SelfDualCoordinates
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem selfDualTensorMap_one_apply {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] (κ : W →L[ℝ] W') (x : SelfDualTensor W) (a : Fin 3) :
    selfDualTensorMap 1 κ x a = κ (x a) := by
  fin_cases a <;> simp [selfDualTensorMap, conjImMatrix, imCoords, imaginaryUnits, Fin.sum_univ_three]

theorem adjointAction_star_mul_adjointAction {u : GaugeAmbientAlgebra r s} (hu : u ∈ unitary (GaugeAmbientAlgebra r s)) (X : GaugeAmbientAlgebra r s) (ξ : InfinitesimalGaugeAlgebra r s) :
    InfinitesimalGaugeAlgebra.adjointAction (star (u * X)) (InfinitesimalGaugeAlgebra.adjointAction u ξ) = InfinitesimalGaugeAlgebra.adjointAction (star X) ξ := by
  have h1 : InfinitesimalGaugeAlgebra.adjointAction (star u) (InfinitesimalGaugeAlgebra.adjointAction u ξ) = ξ := by
    rw [← GaugeAlgebraBracketFormulas.continuousLinearMap_mul_apply, ← InfinitesimalGaugeAlgebra.adjointAction_mul, Unitary.star_mul_self_of_mem hu, InfinitesimalGaugeAlgebra.adjointAction_one]; rfl
  rw [star_mul, InfinitesimalGaugeAlgebra.adjointAction_mul, GaugeAlgebraBracketFormulas.continuousLinearMap_mul_apply, h1]

theorem flat_isSmoothOn_univ : Frame.flat.IsSmoothOn (univ : Set RealFourSpace) :=
  ⟨isOpen_univ, contDiffOn_const, fun _ _ => ⟨ContinuousLinearEquiv.refl ℝ RealFourSpace, rfl⟩⟩

theorem antiSelfDualFieldStrength_gaugeTransform [Fact CurvatureGaugeCovariant] {A : GaugePotential r s} {g : RealFourSpace → GaugeAmbientAlgebra r s} (hA : ContDiff ℝ ∞ A)
    (hg : IsSmoothUnitaryOn g univ) (x : RealFourSpace) (a : Fin 3) :
    antiSelfDualFieldStrength Frame.flat (gaugeTransform Frame.flat g A) x a = InfinitesimalGaugeAlgebra.adjointAction (g x) (antiSelfDualFieldStrength Frame.flat A x a) := by
  have h2 := ((Fact.out : CurvatureGaugeCovariant) r s Frame.flat univ A g flat_isSmoothOn_univ hA.contDiffOn hg).2.1 x (mem_univ x)
  fin_cases a <;> simp [antiSelfDualFieldStrength, antiSelfDualComponents, cotangentTensorEntry, h2, map_sub]

theorem hasBoundedDistortionLocalChart_mono {v₀ : TwoChartConnection r s} {P : QuaternionicRepresentation r s V} {Q Q' : TwoChartConnection r s → Prop} {d : ℕ}
    (h : ∀ v, Q v → Q' v) (hc : v₀.HasBoundedDistortionLocalChart P Q' d) : v₀.HasBoundedDistortionLocalChart P Q d := by
  obtain ⟨m, D, c, o, h1, h2, h3, h4, h5, h6, h7⟩ := hc
  exact ⟨m, D, c, o, h1, h2, h3, h4, h5, h6, fun ι l v hv =>
    h7 ι l v (hv.mono fun n hn => ⟨hn.1, h _ hn.2⟩)⟩

theorem centreAndScale_eq_zero_of_isCentred {v : TwoChartConnection r s} (h : v.IsCentred) : v.centreAndScale = 0 :=
  Prod.ext h.1 (sub_eq_zero.2 h.2)

theorem centreAndScale_eq_of_energyDensity_eq {v v' : TwoChartConnection r s} (h : v'.energyDensity = v.energyDensity) : v'.centreAndScale = v.centreAndScale := by
  simp only [TwoChartConnection.centreAndScale, TwoChartConnection.energy, h]

theorem framedAntiSelfDualFieldStrength_eq_of_basedIsomorphism [Fact FramingAtInfinityProperties] [Fact CurvatureGaugeCovariant] {v v' : TwoChartConnection r s} {h0 h1 : RealFourSpace → GaugeAmbientAlgebra r s} (hv : v.IsSmoothAntiSelfDual)
    (hv' : v'.IsSmoothAntiSelfDual) (h : v.BasedIsomorphism v' h0 h1) {p : RealFourSpace} (hp : p ≠ 0) (a : Fin 3) :
    v'.framedAntiSelfDualFieldStrength p a = v.framedAntiSelfDualFieldStrength p a := by
  have hθ : ‖p‖⁻¹ • p ≠ 0 := smul_ne_zero (inv_ne_zero (norm_ne_zero_iff.2 hp)) hp
  rw [TwoChartConnection.framedAntiSelfDualFieldStrength, selfDualTensorMap_one_apply, ((Fact.out : FramingAtInfinityProperties) r s v hv).2.2.2 v' h0 h1 h hv' _ _ hθ, h.potential_eq,
    antiSelfDualFieldStrength_gaugeTransform hv.contDiff_potential h.isSmoothUnitaryOn_chartZero, adjointAction_star_mul_adjointAction (h.isSmoothUnitaryOn_chartZero.mem_unitary p (mem_univ p)), TwoChartConnection.framedAntiSelfDualFieldStrength, selfDualTensorMap_one_apply]

def selfDualCoord (a : Fin 3) (α : GaugeAlgebraBasisIndex r s) : SelfDualTensor (InfinitesimalGaugeAlgebra r s) →L[ℝ] ℝ :=
  (EuclideanSpace.proj α : InfinitesimalGaugeAlgebra r s →L[ℝ] ℝ) ∘L (PiLp.proj 2 (fun _ : Fin 3 => InfinitesimalGaugeAlgebra r s) a)

theorem selfDualCoord_apply (a : Fin 3) (α : GaugeAlgebraBasisIndex r s) (w : SelfDualTensor (InfinitesimalGaugeAlgebra r s)) : selfDualCoord a α w = w a α := rfl

end SelfDualCoordinates
open SelfDualCoordinates

theorem centredConnectionChartsExist_holds [Fact InvariantLevelSetHasLocalChart] [Fact ExistsCompactInversionChartManifold] [Fact AntiSelfDualGaugeSystemExists] [Fact CenterAndScaleSmooth] [Fact FramedCurvatureSmooth]
    [Fact CentreFieldStrengthCurvesSpan] [Fact EnergyDensityProperties] [Fact FramingAtInfinityProperties] [Fact CurvatureGaugeCovariant] : CentredConnectionChartsExist := by
  intro r s V _ _ _ P τ hP v₀ hv hm hc
  obtain ⟨X, i1, i2, i3, i4, i5, i6, i7, ⟨T⟩⟩ := (Fact.out : ExistsCompactInversionChartManifold)
  obtain ⟨Γ⟩ := (Fact.out : AntiSelfDualGaugeSystemExists) X T r s v₀ hv
  obtain ⟨nm, hnm, hnmeq⟩ := (Fact.out : CenterAndScaleSmooth) X T r s v₀ hv Γ
  obtain ⟨hO1, hO2⟩ := (Fact.out : CentreFieldStrengthCurvesSpan) r s v₀ hv hm hc
  have hen : ∀ (v' v'' : TwoChartConnection r s) h0 h1, v'.IsSmoothAntiSelfDual → v'.BasedIsomorphism v'' h0 h1 → v''.energyDensity = v'.energyDensity := fun v' v'' h0 h1 h1' hi =>
    (((Fact.out : EnergyDensityProperties) r s V P τ hP v' h1').2.2.2.2.2.2.2.2.2.2.2.2 v'' h0 h1 hi).1
  have hfst : ContDiff ℝ 1 fun x => (nm x).1 := contDiff_fst.comp hnm
  have hcen : ∀ u, (Γ.connectionOfSection u).IsSmoothAntiSelfDual → (nm (Γ.toConfigCompletion u)).1 = (Γ.connectionOfSection u).centreAndScale := fun u hu => by rw [hnmeq u hu]
  refine ⟨?_, fun ρ q a α hρ hR hreg => ?_⟩
  · obtain ⟨d, hd, hch⟩ := (Fact.out : InvariantLevelSetHasLocalChart) X T r s v₀ hv Γ V P (RealFourSpace × ℝ) TwoChartConnection.centreAndScale _ hP hfst hcen
      (fun v' v'' h0 h1 h1' _ hi => centreAndScale_eq_of_energyDensity_eq (hen v' v'' h0 h1 h1' hi)) hO1
    refine ⟨d, ?_, hasBoundedDistortionLocalChart_mono (fun v h => ?_) hch⟩
    · simpa [Module.finrank_prod] using hd
    · rw [centreAndScale_eq_zero_of_isCentred h, centreAndScale_eq_zero_of_isCentred hc]
  · have hp : (EuclideanSpace.single 0 (ρ : ℝ) : RealFourSpace) ≠ 0 := by
      simpa using hρ.ne'
    obtain ⟨nr, hnr, hnreq⟩ := (Fact.out : FramedCurvatureSmooth) X T r s v₀ hv Γ _ hp
    have hn : ContDiff ℝ 1 fun x => ((nm x).1, selfDualCoord a α (nr x)) :=
      hfst.prodMk ((selfDualCoord a α).contDiff.comp hnr)
    obtain ⟨d, hd, hch⟩ := (Fact.out : InvariantLevelSetHasLocalChart) X T r s v₀ hv Γ V P ((RealFourSpace × ℝ) × ℝ)
      (fun v' => (v'.centreAndScale, v'.framedAntiSelfDualFieldStrength (EuclideanSpace.single 0 (ρ : ℝ)) a α)) _ hP hn
      (fun u hu => Prod.ext (hcen u hu) (by show selfDualCoord a α _ = _; rw [hnreq u hu]; rfl))
      (fun v' v'' h0 h1 h1' h2' hi => Prod.ext (centreAndScale_eq_of_energyDensity_eq (hen v' v'' h0 h1 h1' hi))
        (by show v''.framedAntiSelfDualFieldStrength _ a α = v'.framedAntiSelfDualFieldStrength _ a α; rw [framedAntiSelfDualFieldStrength_eq_of_basedIsomorphism h1' h2' hi hp a])) (hO2 ρ a α hρ hreg)
    refine ⟨d, ?_, hasBoundedDistortionLocalChart_mono (fun v h => ?_) hch⟩
    · simpa [Module.finrank_prod] using hd
    · exact Prod.ext (by show v.centreAndScale = v₀.centreAndScale; rw [centreAndScale_eq_zero_of_isCentred h.1, centreAndScale_eq_zero_of_isCentred hc])
        (h.2.trans hR.symm)

instance instFactCentredConnectionChartsExist
    [Fact InvariantLevelSetHasLocalChart] [Fact ExistsCompactInversionChartManifold] [Fact AntiSelfDualGaugeSystemExists] [Fact CenterAndScaleSmooth] [Fact FramedCurvatureSmooth] [Fact CentreFieldStrengthCurvesSpan]
    [Fact EnergyDensityProperties] [Fact FramingAtInfinityProperties] [Fact CurvatureGaugeCovariant] : Fact CentredConnectionChartsExist := ⟨centredConnectionChartsExist_holds⟩

end MonopoleEquations
