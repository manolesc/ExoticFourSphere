import MonopoleEquations.BubblingCompactness.BlowUpScalingStatements
import MonopoleEquations.BubblingCompactness.FieldStrengthSecondDerivIdentity
import MonopoleEquations.BubblingCompactness.SpinorFieldWeightCalculus
import MonopoleEquations.BubblingCompactness.FieldStrengthCyclicIdentity
open scoped ContDiff Topology RealInnerProductSpace
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace ZeroSpinorConfiguration
open FieldStrengthDivergence

def localConfigurationZeroSection {r s : ℕ} {ι : Type} (F : FramedScaleFamily ι) (A : ι → GaugePotential r s) (n : ι) : LocalConfiguration r s ℝ :=
  ⟨F.domain n, F.frame n, A n, fun _ => 0⟩

end ZeroSpinorConfiguration
open FieldStrengthDivergence ZeroSpinorConfiguration

theorem sumCovariantDerivSqCurvature_hasWeight [Fact CovariantDerivCommutatorIdentities] [Fact HasWeightLinearityRules] [Fact HasWeightBilinearRule] [Fact FieldStrengthCyclicIdentity] [Fact RepresentationBracketIdentities] :
    SumCovariantDerivSqCurvatureHasWeight := by
  intro r s ι F A hA hWc hWF₀ hWP₀ j k
  have hL := (Fact.out : RepresentationBracketIdentities) r s _ (FieldStrengthJetIdentity.zeroRepresentation r s) (FieldStrengthJetIdentity.zeroRepresentation_isQuaternionicUnitary r s)
  have hbr : ∀ ξ η : InfinitesimalGaugeAlgebra r s, InfinitesimalGaugeAlgebra.bracket ξ η = -InfinitesimalGaugeAlgebra.bracket η ξ := hL.bracket_anticomm
  have hBi : FieldStrengthCyclicIdentity := Fact.out
  have hD : ∀ n, (localConfigurationZeroSection F A n).IsSmooth := fun n => ⟨F.frame_isSmoothOn n, hA n, contDiffOn_const⟩
  have hWF : ∀ a b, F.HasWeight (fun n => adjointConnection (localConfigurationZeroSection F A n).potential) (fun n => (localConfigurationZeroSection F A n).fieldStrengthComponent a b) 2 2 :=
    fun a b => hWF₀ a b
  have hWP : ∀ a, F.HasWeight (fun n => adjointConnection (localConfigurationZeroSection F A n).potential) (fun n => selfDualComponent (localConfigurationZeroSection F A n) a) 2 1 :=
    fun a => hWP₀ a
  have hΓ : ∀ n, ContDiffOn ℝ ∞ ((fun n => adjointConnection (localConfigurationZeroSection F A n).potential) n) (F.domain n) := (hWF 0 0).contDiffOn_connection
  have hjac : ∀ n x i (u v : InfinitesimalGaugeAlgebra r s),
      adjointConnection (localConfigurationZeroSection F A n).potential x i (InfinitesimalGaugeAlgebra.bracket u v) =
        InfinitesimalGaugeAlgebra.bracket (adjointConnection (localConfigurationZeroSection F A n).potential x i u) v + InfinitesimalGaugeAlgebra.bracket u (adjointConnection (localConfigurationZeroSection F A n).potential x i v) := by
    intro n x i u v
    simp only [adjointConnection]
    have := congrArg (fun L => L v) (hL.bracket_bracket ((localConfigurationZeroSection F A n).potential x i) u)
    simp only [ContinuousLinearMap.mul_apply, ContinuousLinearMap.sub_apply] at this
    rw [this]
    abel
  have hc2 : ∀ a b c, F.HasWeight (fun _ => (0 : Connection ℝ)) (fun n => (localConfigurationZeroSection F A n).frame.structureCoeff a b c) 1 2 :=
    fun a b c => hasWeight_mono (hWc a b c) (by norm_num)
  have hc3 : ∀ a b c, F.HasWeight (fun _ => (0 : Connection ℝ)) (fun n => (localConfigurationZeroSection F A n).frame.structureCoeff a b c) 1 3 :=
    fun a b c => hasWeight_mono (hWc a b c) (by norm_num)
  have hBW : ∀ a b c, F.HasWeight (fun n => adjointConnection (localConfigurationZeroSection F A n).potential) (fun n => cyclicStructureTerm (localConfigurationZeroSection F A n) a b c) 3 2 := by
    intro a b c
    have t : ∀ p q m l, F.HasWeight (fun n => adjointConnection (localConfigurationZeroSection F A n).potential)
        (fun n x => (localConfigurationZeroSection F A n).frame.structureCoeff p q m x • (localConfigurationZeroSection F A n).fieldStrengthComponent m l x) 3 2 :=
      fun p q m l => hasWeight_cast (hasWeight_smul (hc2 p q m) (hWF m l)) (by norm_num) rfl
    exact hasWeight_sum Finset.univ _ hΓ (fun m _ => hasWeight_add (hasWeight_add (t a b m c) (t b c m a)) (t c a m b))
  have hPW : ∀ a b, F.HasWeight (fun n => adjointConnection (localConfigurationZeroSection F A n).potential)
      (fun n => covariantDerivAlong (localConfigurationZeroSection F A n).frame (adjointConnection (localConfigurationZeroSection F A n).potential) a (selfDualComponent (localConfigurationZeroSection F A n) b)) 3 2 :=
    fun a b => hasWeight_covariantDerivAlong (hWP b) a
  have hFd : ∀ n x, x ∈ (localConfigurationZeroSection F A n).domain → ∀ a b, DifferentiableAt ℝ ((localConfigurationZeroSection F A n).fieldStrengthComponent a b) x :=
    fun n x hx a b => differentiableAt_of_contDiffOn_of_isOpen (hD n).frame_isSmoothOn.isOpen ((hWF a b).contDiffOn_section n) hx
  have d0 : F.HasWeight (fun n => adjointConnection (localConfigurationZeroSection F A n).potential) (fun n => divergenceFieldStrength (localConfigurationZeroSection F A n) 0) 3 2 :=
    hasWeight_congr (hasWeight_add (hasWeight_sub (hasWeight_sub (hasWeight_neg (hPW 1 0)) (hPW 2 1)) (hPW 3 2)) (hBW 1 2 3))
      (fun n x hx => divergenceFieldStrength_zero_eq hbr hBi (hD n) hx (hFd n x hx))
  have d1 : F.HasWeight (fun n => adjointConnection (localConfigurationZeroSection F A n).potential) (fun n => divergenceFieldStrength (localConfigurationZeroSection F A n) 1) 3 2 :=
    hasWeight_congr (hasWeight_sub (hasWeight_add (hasWeight_sub (hPW 0 0) (hPW 2 2)) (hPW 3 1)) (hBW 0 2 3))
      (fun n x hx => divergenceFieldStrength_one_eq hbr hBi (hD n) hx (hFd n x hx))
  have d2 : F.HasWeight (fun n => adjointConnection (localConfigurationZeroSection F A n).potential) (fun n => divergenceFieldStrength (localConfigurationZeroSection F A n) 2) 3 2 :=
    hasWeight_congr (hasWeight_sub (hasWeight_sub (hasWeight_add (hPW 0 1) (hPW 1 2)) (hPW 3 0)) (hBW 0 3 1))
      (fun n x hx => divergenceFieldStrength_two_eq hbr hBi (hD n) hx (hFd n x hx))
  have d3 : F.HasWeight (fun n => adjointConnection (localConfigurationZeroSection F A n).potential) (fun n => divergenceFieldStrength (localConfigurationZeroSection F A n) 3) 3 2 :=
    hasWeight_congr (hasWeight_sub (hasWeight_add (hasWeight_sub (hPW 0 2) (hPW 1 1)) (hPW 2 0)) (hBW 0 1 2))
      (fun n x hx => divergenceFieldStrength_three_eq hbr hBi (hD n) hx (hFd n x hx))
  have hdiv : ∀ a : Fin 4, F.HasWeight (fun n => adjointConnection (localConfigurationZeroSection F A n).potential) (fun n => divergenceFieldStrength (localConfigurationZeroSection F A n) a) 3 2 := by
    intro a; fin_cases a
    exacts [d0, d1, d2, d3]
  have hdc : ∀ m a b, F.HasWeight (fun n => adjointConnection (localConfigurationZeroSection F A n).potential)
      (fun n => covariantDerivAlong (localConfigurationZeroSection F A n).frame (adjointConnection (localConfigurationZeroSection F A n).potential) m ((localConfigurationZeroSection F A n).fieldStrengthComponent a b)) 3 3 :=
    fun m a b => hasWeight_covariantDerivAlong (hWF a b) m
  have tbr : ∀ i, F.HasWeight (fun n => adjointConnection (localConfigurationZeroSection F A n).potential)
      (fun n x => InfinitesimalGaugeAlgebra.bracket ((localConfigurationZeroSection F A n).fieldStrengthComponent i j x) ((localConfigurationZeroSection F A n).fieldStrengthComponent i k x) -
          InfinitesimalGaugeAlgebra.bracket ((localConfigurationZeroSection F A n).fieldStrengthComponent i k x) ((localConfigurationZeroSection F A n).fieldStrengthComponent i j x) +
        ∑ m, ((localConfigurationZeroSection F A n).frame.structureCoeff i j m x •
            covariantDerivAlong (localConfigurationZeroSection F A n).frame (adjointConnection (localConfigurationZeroSection F A n).potential) m ((localConfigurationZeroSection F A n).fieldStrengthComponent i k) x -
          (localConfigurationZeroSection F A n).frame.structureCoeff i k m x •
            covariantDerivAlong (localConfigurationZeroSection F A n).frame (adjointConnection (localConfigurationZeroSection F A n).potential) m ((localConfigurationZeroSection F A n).fieldStrengthComponent i j) x) +
        covariantDerivAlong (localConfigurationZeroSection F A n).frame (adjointConnection (localConfigurationZeroSection F A n).potential) i (cyclicStructureTerm (localConfigurationZeroSection F A n) i j k) x) 4 3 := by
    intro i
    have b1 := hasWeight_cast (hasWeight_mono (hasWeight_bilinear InfinitesimalGaugeAlgebra.bracket hjac (hWF i j) (hWF i k)) (by norm_num : 2 ≤ 3))
      (by norm_num : 2 + 2 = 4) rfl
    have b2 := hasWeight_cast (hasWeight_mono (hasWeight_bilinear InfinitesimalGaugeAlgebra.bracket hjac (hWF i k) (hWF i j)) (by norm_num : 2 ≤ 3))
      (by norm_num : 2 + 2 = 4) rfl
    have sm := hasWeight_sum Finset.univ _ hΓ (fun m _ => hasWeight_sub
      (hasWeight_cast (hasWeight_smul (hc3 i j m) (hdc m i k)) (by norm_num : 1 + 3 = 4) rfl)
      (hasWeight_cast (hasWeight_smul (hc3 i k m) (hdc m i j)) (by norm_num : 1 + 3 = 4) rfl))
    exact hasWeight_add (hasWeight_add (hasWeight_sub b1 b2) sm) (hasWeight_covariantDerivAlong (hBW i j k) i)
  have hR : F.HasWeight (fun n => adjointConnection (localConfigurationZeroSection F A n).potential) (fun n => curvatureIdentityRhs (localConfigurationZeroSection F A n) j k) 4 3 :=
    hasWeight_add (hasWeight_sub (hasWeight_covariantDerivAlong (hdiv k) j) (hasWeight_covariantDerivAlong (hdiv j) k)) (hasWeight_sum Finset.univ _ hΓ
      (fun i _ => tbr i))
  refine hasWeight_congr (s := fun n => curvatureIdentityRhs (localConfigurationZeroSection F A n) j k) hR (fun n x hx => ?_)
  have hF' : ∀ a b, ContDiffOn ℝ ∞ ((localConfigurationZeroSection F A n).fieldStrengthComponent a b) (localConfigurationZeroSection F A n).domain := fun a b => (hWF a b).contDiffOn_section n
  refine sumCovariantDerivSq_fieldStrength_eq hbr hBi (hD n) hx (fun a i j => (hdc a i j).contDiffOn_section n) (fun a b c => (hBW a b c).contDiffOn_section n)
    ?_ j k
  intro i j' a b
  have h := ((Fact.out : CovariantDerivCommutatorIdentities) (InfinitesimalGaugeAlgebra r s) (localConfigurationZeroSection F A n).frame (localConfigurationZeroSection F A n).domain (adjointConnection (localConfigurationZeroSection F A n).potential)
    ((localConfigurationZeroSection F A n).fieldStrengthComponent a b) (hD n).frame_isSmoothOn (hΓ n) (hF' a b)).2.1 x hx i j'
  have hcv : curvature (localConfigurationZeroSection F A n).frame (adjointConnection (localConfigurationZeroSection F A n).potential) x i j' = InfinitesimalGaugeAlgebra.bracket ((localConfigurationZeroSection F A n).fieldStrengthComponent i j' x) :=
    SpinorFieldWeight.curvature_adjointConnection hL.bracket_bracket (hD n).frame_isSmoothOn (hD n).potential_contDiffOn hx i j'
  rw [hcv, sub_eq_iff_eq_add'] at h
  rw [h]
  abel

instance instFactSumCovariantDerivSqCurvatureHasWeight
    [Fact CovariantDerivCommutatorIdentities] [Fact HasWeightLinearityRules] [Fact HasWeightBilinearRule] [Fact FieldStrengthCyclicIdentity] [Fact RepresentationBracketIdentities] :
    Fact SumCovariantDerivSqCurvatureHasWeight := ⟨sumCovariantDerivSqCurvature_hasWeight⟩

end MonopoleEquations
