import MonopoleEquations.BubblingCompactness.SmoothLocalConvergenceFrameQuantities
import MonopoleEquations.BubblingCompactness.LocalConfigurationEnergy
open scoped ContDiff Topology Quaternion
open Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace SmoothLocalConvergenceGaugeFields

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ι : Type} {l : Ultrafilter ι} {U : Set RealFourSpace} {e : ι → Frame} {e' : Frame}
  {A : ι → GaugePotential r s} {A' : GaugePotential r s} {Φ : ι → RealFourSpace → V} {Φ' : RealFourSpace → V}
  [Fact TendstoSmoothLocallyProperties] [Fact UniformContDiffBoundClosure] [Fact UniformContDiffBoundComp]

theorem tendstoSmoothLocally_potential_apply (hA : TendstoSmoothLocally (l : Filter ι) U A A') (i : Fin 4) :
    TendstoSmoothLocally (l : Filter ι) U (fun n x => A n x i) (fun x => A' x i) :=
  hA.continuousLinearMap (piLpProj (InfinitesimalGaugeAlgebra r s) i)

theorem tendstoSmoothLocally_adjointConnection (hA : TendstoSmoothLocally (l : Filter ι) U A A') :
    ∀ i, TendstoSmoothLocally (l : Filter ι) U (fun n x => adjointConnection (A n) x i) (fun x => adjointConnection A' x i) :=
  fun i => (tendstoSmoothLocally_potential_apply hA i).continuousLinearMap InfinitesimalGaugeAlgebra.bracket

theorem tendstoSmoothLocally_gaugeConnection (P : QuaternionicRepresentation r s V) (hA : TendstoSmoothLocally (l : Filter ι) U A A') :
    ∀ i, TendstoSmoothLocally (l : Filter ι) U (fun n x => P.gaugeConnection (A n) x i) (fun x => P.gaugeConnection A' x i) :=
  fun i => (tendstoSmoothLocally_potential_apply hA i).continuousLinearMap P.infinitesimalAction

theorem tendstoSmoothLocally_fieldStrength_apply (he : TendstoSmoothLocally (l : Filter ι) U e e') (he' : e'.IsSmoothOn U)
    (hA : TendstoSmoothLocally (l : Filter ι) U A A') (i j : Fin 4) :
    TendstoSmoothLocally (l : Filter ι) U (fun n x => fieldStrength (e n) (A n) x i j) (fun x => fieldStrength e' A' x i j) :=
  ((((tendstoSmoothLocally_directionalDeriv he i (tendstoSmoothLocally_potential_apply hA j)).sub (tendstoSmoothLocally_directionalDeriv he j (tendstoSmoothLocally_potential_apply hA i))).add
    ((tendstoSmoothLocally_potential_apply hA i).bilinear InfinitesimalGaugeAlgebra.bracket (tendstoSmoothLocally_potential_apply hA j))).sub
    (TendstoSmoothLocally.sum (f := fun k n x => (e n).structureCoeff i j k x • A n x k) (g := fun k x => e'.structureCoeff i j k x • A' x k)
      Finset.univ he.isOpen fun k _ => (tendstoSmoothLocally_structureCoeff he he' i j k).smul (tendstoSmoothLocally_potential_apply hA k))).congr_of_forall_eq
    (fun _ _ => rfl) (fun _ => rfl)

theorem tendstoSmoothLocally_fieldStrength (he : TendstoSmoothLocally (l : Filter ι) U e e') (he' : e'.IsSmoothOn U)
    (hA : TendstoSmoothLocally (l : Filter ι) U A A') :
    TendstoSmoothLocally (l : Filter ι) U (fun n => fieldStrength (e n) (A n)) (fieldStrength e' A') :=
  TendstoSmoothLocally.piLp he.isOpen fun i => TendstoSmoothLocally.piLp he.isOpen fun j => tendstoSmoothLocally_fieldStrength_apply he he' hA i j

theorem tendstoSmoothLocally_selfDualConnectionForm (he : TendstoSmoothLocally (l : Filter ι) U e e') (he' : e'.IsSmoothOn U) (i : Fin 4) :
    TendstoSmoothLocally (l : Filter ι) U (fun n x => (e n).selfDualConnectionForm x i) (fun x => e'.selfDualConnectionForm x i) :=
  TendstoSmoothLocally.sum (f := fun j n x => ∑ k, ((e n).connectionCoeff i j k x / 4) • (quaternionBasis k * star (quaternionBasis j)))
    (g := fun j x => ∑ k, (e'.connectionCoeff i j k x / 4) • (quaternionBasis k * star (quaternionBasis j))) Finset.univ he.isOpen
    fun j _ => TendstoSmoothLocally.sum (f := fun k n x => ((e n).connectionCoeff i j k x / 4) • (quaternionBasis k * star (quaternionBasis j)))
      (g := fun k x => (e'.connectionCoeff i j k x / 4) • (quaternionBasis k * star (quaternionBasis j))) Finset.univ he.isOpen
      fun k _ => (tendstoSmoothLocally_connectionCoeff he he' i j k).comp_contDiffOn (φ := fun t : ℝ => (t / 4) • (quaternionBasis k * star (quaternionBasis j)))
        isOpen_univ ((contDiff_id.div_const 4).smul contDiff_const).contDiffOn (mapsTo_univ _ _)

theorem tendstoSmoothLocally_antiSelfDualConnectionForm (he : TendstoSmoothLocally (l : Filter ι) U e e') (he' : e'.IsSmoothOn U) (i : Fin 4) :
    TendstoSmoothLocally (l : Filter ι) U (fun n x => (e n).antiSelfDualConnectionForm x i) (fun x => e'.antiSelfDualConnectionForm x i) :=
  (TendstoSmoothLocally.sum (f := fun j n x => ∑ k, ((e n).connectionCoeff i j k x / 4) • (star (quaternionBasis j) * quaternionBasis k))
    (g := fun j x => ∑ k, (e'.connectionCoeff i j k x / 4) • (star (quaternionBasis j) * quaternionBasis k)) Finset.univ he.isOpen
    fun j _ => TendstoSmoothLocally.sum (f := fun k n x => ((e n).connectionCoeff i j k x / 4) • (star (quaternionBasis j) * quaternionBasis k))
      (g := fun k x => (e'.connectionCoeff i j k x / 4) • (star (quaternionBasis j) * quaternionBasis k)) Finset.univ he.isOpen
      fun k _ => (tendstoSmoothLocally_connectionCoeff he he' i j k).comp_contDiffOn (φ := fun t : ℝ => (t / 4) • (star (quaternionBasis j) * quaternionBasis k))
        isOpen_univ ((contDiff_id.div_const 4).smul contDiff_const).contDiffOn (mapsTo_univ _ _)).neg

theorem tendstoSmoothLocally_positiveSpinorConnection (P : QuaternionicRepresentation r s V) (he : TendstoSmoothLocally (l : Filter ι) U e e') (he' : e'.IsSmoothOn U)
    (hA : TendstoSmoothLocally (l : Filter ι) U A A') :
    ∀ i, TendstoSmoothLocally (l : Filter ι) U (fun n x => P.positiveSpinorConnection (e n) (A n) x i) (fun x => P.positiveSpinorConnection e' A' x i) :=
  fun i => ((tendstoSmoothLocally_selfDualConnectionForm he he' i).continuousLinearMap P.quaternionMul).add ((tendstoSmoothLocally_potential_apply hA i).continuousLinearMap P.infinitesimalAction)

theorem tendstoSmoothLocally_negativeSpinorConnection (P : QuaternionicRepresentation r s V) (he : TendstoSmoothLocally (l : Filter ι) U e e') (he' : e'.IsSmoothOn U)
    (hA : TendstoSmoothLocally (l : Filter ι) U A A') :
    ∀ i, TendstoSmoothLocally (l : Filter ι) U (fun n x => P.negativeSpinorConnection (e n) (A n) x i) (fun x => P.negativeSpinorConnection e' A' x i) :=
  fun i => ((tendstoSmoothLocally_antiSelfDualConnectionForm he he' i).continuousLinearMap P.quaternionMul).add ((tendstoSmoothLocally_potential_apply hA i).continuousLinearMap P.infinitesimalAction)

theorem tendstoSmoothLocally_chiralOperator (P : QuaternionicRepresentation r s V) (he : TendstoSmoothLocally (l : Filter ι) U e e') (he' : e'.IsSmoothOn U)
    (hA : TendstoSmoothLocally (l : Filter ι) U A A') (hΦ : TendstoSmoothLocally (l : Filter ι) U Φ Φ') :
    TendstoSmoothLocally (l : Filter ι) U (fun n => P.chiralOperator (e n) (A n) (Φ n)) (P.chiralOperator e' A' Φ') :=
  tendstoSmoothLocally_firstOrderOperator he (tendstoSmoothLocally_positiveSpinorConnection P he he' hA) P.symbol hΦ

theorem tendstoSmoothLocally_chiralOperatorAdjoint (P : QuaternionicRepresentation r s V) (he : TendstoSmoothLocally (l : Filter ι) U e e') (he' : e'.IsSmoothOn U)
    (hA : TendstoSmoothLocally (l : Filter ι) U A A') (hΦ : TendstoSmoothLocally (l : Filter ι) U Φ Φ') :
    TendstoSmoothLocally (l : Filter ι) U (fun n => P.chiralOperatorAdjoint (e n) (A n) (Φ n)) (P.chiralOperatorAdjoint e' A' Φ') :=
  (tendstoSmoothLocally_firstOrderOperator he (tendstoSmoothLocally_negativeSpinorConnection P he he' hA) P.adjointSymbol hΦ).neg.congr_of_forall_eq (fun _ _ => rfl) (fun _ => rfl)

theorem tendstoSmoothLocally_curvatureResidual (P : QuaternionicRepresentation r s V) (τ : GaugeFactor r s → ℝ) (he : TendstoSmoothLocally (l : Filter ι) U e e')
    (he' : e'.IsSmoothOn U) (hA : TendstoSmoothLocally (l : Filter ι) U A A') (hΦ : TendstoSmoothLocally (l : Filter ι) U Φ Φ')
    (a : Fin 3) :
    TendstoSmoothLocally (l : Filter ι) U (fun n x => P.curvatureResidual τ (e n) (A n) (Φ n) x a) (fun x => P.curvatureResidual τ e' A' Φ' x a) :=
  (((tendstoSmoothLocally_fieldStrength he he' hA).continuousLinearMap (piLpProj (InfinitesimalGaugeAlgebra r s) a ∘L selfDualComponents (InfinitesimalGaugeAlgebra r s))).sub
    ((hΦ.bilinear (P.polarizedMomentMap a) hΦ).continuousLinearMap (InfinitesimalGaugeAlgebra.couplingScale τ))).congr_of_forall_eq (fun _ _ => rfl) (fun _ => rfl)

end SmoothLocalConvergenceGaugeFields

open SmoothLocalConvergenceGaugeFields in
theorem equationsPassToSmoothLimit [Fact TendstoSmoothLocallyProperties] [Fact UniformContDiffBoundClosure] [Fact UniformContDiffBoundComp] : EquationsPassToSmoothLimit := by
  intro r s V _ _ _ P τ _ ι l D D' he' hE hA hΦ
  have hU := he'.isOpen
  have hF : ∀ i j, TendstoSmoothLocally (l : Filter ι) D'.domain (fun n => (D n).fieldStrengthComponent i j) (D'.fieldStrengthComponent i j) :=
    fun i j => tendstoSmoothLocally_fieldStrength_apply hE he' hA i j
  have hD : TendstoSmoothLocally (l : Filter ι) D'.domain (fun n => P.chiralOperator (D n).frame (D n).potential (D n).spinor) (P.chiralOperator D'.frame D'.potential D'.spinor) :=
    tendstoSmoothLocally_chiralOperator P hE he' hA hΦ
  have hη : ∀ a, TendstoSmoothLocally (l : Filter ι) D'.domain (fun n => (D n).curvatureResidual P τ a) (D'.curvatureResidual P τ a) :=
    fun a => tendstoSmoothLocally_curvatureResidual P τ hE he' hA hΦ a
  have hζ : TendstoSmoothLocally (l : Filter ι) D'.domain (fun n => (D n).chiralSecondOrderResidual P) (D'.chiralSecondOrderResidual P) := tendstoSmoothLocally_chiralOperatorAdjoint P hE he' hA hD
  refine ⟨hF, hη, hD, hζ, fun k => ?_, tendstoSmoothLocally_volumeDensity hE he', tendstoSmoothLocally_coframe hE he', ?_⟩
  · exact (TendstoSmoothLocally.sum (f := fun i n x => ∑ j, iteratedCovariantDerivNormSq (D n).frame (adjointConnection (D n).potential) k ((D n).fieldStrengthComponent i j) x)
      (g := fun i x => ∑ j, iteratedCovariantDerivNormSq D'.frame (adjointConnection D'.potential) k (D'.fieldStrengthComponent i j) x) Finset.univ hU fun i _ =>
      TendstoSmoothLocally.sum (f := fun j n x => iteratedCovariantDerivNormSq (D n).frame (adjointConnection (D n).potential) k ((D n).fieldStrengthComponent i j) x)
        (g := fun j x => iteratedCovariantDerivNormSq D'.frame (adjointConnection D'.potential) k (D'.fieldStrengthComponent i j) x) Finset.univ hU fun j _ =>
        tendstoSmoothLocally_iteratedCovariantDerivNormSq hE (tendstoSmoothLocally_adjointConnection hA) k (hF i j)).add (tendstoSmoothLocally_iteratedCovariantDerivNormSq hE (tendstoSmoothLocally_gaugeConnection P hA) (k + 1) hΦ)
  · intro x hx d t h
    obtain ⟨n0, hn0⟩ := h.exists
    have h0 : ∀ i, TendstoSmoothLocally (l : Filter ι) D'.domain (fun n x => (fun _ => (0 : Connection ℝ)) n x i)
        (fun x => (0 : Connection ℝ) x i) :=
      fun i => (TendstoSmoothLocally.const hU (0 : ℝ →L[ℝ] ℝ)).congr_of_forall_eq (fun _ _ => rfl) (fun _ => rfl)
    refine ⟨hn0.nonneg, fun i j k I hI => ?_, fun a I hI => ?_, fun I hI => ?_⟩
    · exact le_of_tendsto ((tendsto_of_tendstoSmoothLocally (tendstoSmoothLocally_iteratedCovariantDerivAlong hE h0 I (tendstoSmoothLocally_structureCoeff hE he' i j k)) x hx).norm)
        (h.mono fun n hn => hn.structureCoeff_jetLe i j k I hI)
    · exact le_of_tendsto ((tendsto_of_tendstoSmoothLocally (tendstoSmoothLocally_iteratedCovariantDerivAlong hE (tendstoSmoothLocally_adjointConnection hA) I (hη a)) x hx).norm)
        (h.mono fun n hn => hn.curvatureResidual_jetLe a I hI)
    · exact le_of_tendsto ((tendsto_of_tendstoSmoothLocally (tendstoSmoothLocally_iteratedCovariantDerivAlong hE (tendstoSmoothLocally_gaugeConnection P hA) I hζ) x hx).norm)
        (h.mono fun n hn => hn.chiralSecondOrderResidual_jetLe I hI)

instance instFactEquationsPassToSmoothLimit [Fact TendstoSmoothLocallyProperties] [Fact UniformContDiffBoundClosure] [Fact UniformContDiffBoundComp] :
    Fact EquationsPassToSmoothLimit := ⟨equationsPassToSmoothLimit⟩

end MonopoleEquations
