import MonopoleEquations.BubblingCompactness.FieldStrengthSecondDerivIdentity
open scoped ContDiff Topology RealInnerProductSpace
open Filter Set
noncomputable section
namespace MonopoleEquations
open FieldStrengthDivergence

theorem secondCovariantDerivFieldStrengthWeight [Fact CovariantDerivCommutatorIdentities] [Fact HasWeightLinearityRules] [Fact HasWeightBilinearRule] [Fact RepresentationBracketIdentities] [Fact BasicFieldWeights]
    [Fact FieldStrengthCyclicIdentity] : SecondCovariantDerivFieldStrengthWeight := by
  intro r s V _ _ P τ hP j k
  have hL := (Fact.out : RepresentationBracketIdentities) r s V P hP
  have hbr : ∀ ξ η : InfinitesimalGaugeAlgebra r s, InfinitesimalGaugeAlgebra.bracket ξ η = -InfinitesimalGaugeAlgebra.bracket η ξ := hL.bracket_anticomm
  have hBi : FieldStrengthCyclicIdentity := Fact.out
  obtain ⟨hWc, hWF, -, hWP, hcurv, -⟩ := (Fact.out : BasicFieldWeights) r s V P τ hP
  have hΓ : ∀ n, ContDiffOn ℝ ∞ ((fun D : {D : LocalConfiguration r s V // D.IsSmooth} => adjointConnection D.1.potential) n)
      ((LocalConfiguration.smoothFamily P τ).domain n) := (hWF 0 0).contDiffOn_connection
  have hjac : ∀ (n : {D : LocalConfiguration r s V // D.IsSmooth}) x i (u v : InfinitesimalGaugeAlgebra r s),
      adjointConnection n.1.potential x i (InfinitesimalGaugeAlgebra.bracket u v) =
        InfinitesimalGaugeAlgebra.bracket (adjointConnection n.1.potential x i u) v + InfinitesimalGaugeAlgebra.bracket u (adjointConnection n.1.potential x i v) := by
    intro n x i u v
    simp only [adjointConnection]
    have := congrArg (fun L => L v) (hL.bracket_bracket (n.1.potential x i) u)
    simp only [ContinuousLinearMap.mul_apply, ContinuousLinearMap.sub_apply] at this
    rw [this]
    abel
  have hc2 : ∀ a b c, (LocalConfiguration.smoothFamily P τ).HasWeight (fun _ => (0 : Connection ℝ)) (fun D => D.1.frame.structureCoeff a b c) 1 2 :=
    fun a b c => hasWeight_mono (hWc a b c) (by norm_num)
  have hc3 : ∀ a b c, (LocalConfiguration.smoothFamily P τ).HasWeight (fun _ => (0 : Connection ℝ)) (fun D => D.1.frame.structureCoeff a b c) 1 3 :=
    fun a b c => hasWeight_mono (hWc a b c) (by norm_num)
  have hBW : ∀ a b c, (LocalConfiguration.smoothFamily P τ).HasWeight (fun D => adjointConnection D.1.potential) (fun n => cyclicStructureTerm n.1 a b c) 3 2 := by
    intro a b c
    have t : ∀ p q m l, (LocalConfiguration.smoothFamily P τ).HasWeight (fun D => adjointConnection D.1.potential)
        (fun n x => n.1.frame.structureCoeff p q m x • n.1.fieldStrengthComponent m l x) 3 2 :=
      fun p q m l => hasWeight_cast (hasWeight_smul (hc2 p q m) (hWF m l)) (by norm_num) rfl
    exact hasWeight_sum Finset.univ _ hΓ (fun m _ => hasWeight_add (hasWeight_add (t a b m c) (t b c m a)) (t c a m b))
  have hPW : ∀ a b, (LocalConfiguration.smoothFamily P τ).HasWeight (fun D => adjointConnection D.1.potential)
      (fun n => covariantDerivAlong n.1.frame (adjointConnection n.1.potential) a (selfDualComponent n.1 b)) 3 2 :=
    fun a b => hasWeight_covariantDerivAlong (hWP b) a
  have hFd : ∀ (n : {D : LocalConfiguration r s V // D.IsSmooth}) x, x ∈ n.1.domain → ∀ a b,
      DifferentiableAt ℝ (n.1.fieldStrengthComponent a b) x :=
    fun n x hx a b => differentiableAt_of_contDiffOn_of_isOpen n.2.frame_isSmoothOn.isOpen ((hWF a b).contDiffOn_section n) hx
  have d0 : (LocalConfiguration.smoothFamily P τ).HasWeight (fun D => adjointConnection D.1.potential) (fun n => divergenceFieldStrength n.1 0) 3 2 :=
    hasWeight_congr (hasWeight_add (hasWeight_sub (hasWeight_sub (hasWeight_neg (hPW 1 0)) (hPW 2 1)) (hPW 3 2)) (hBW 1 2 3))
      (fun n x hx => divergenceFieldStrength_zero_eq hbr hBi n.2 hx (hFd n x hx))
  have d1 : (LocalConfiguration.smoothFamily P τ).HasWeight (fun D => adjointConnection D.1.potential) (fun n => divergenceFieldStrength n.1 1) 3 2 :=
    hasWeight_congr (hasWeight_sub (hasWeight_add (hasWeight_sub (hPW 0 0) (hPW 2 2)) (hPW 3 1)) (hBW 0 2 3))
      (fun n x hx => divergenceFieldStrength_one_eq hbr hBi n.2 hx (hFd n x hx))
  have d2 : (LocalConfiguration.smoothFamily P τ).HasWeight (fun D => adjointConnection D.1.potential) (fun n => divergenceFieldStrength n.1 2) 3 2 :=
    hasWeight_congr (hasWeight_sub (hasWeight_sub (hasWeight_add (hPW 0 1) (hPW 1 2)) (hPW 3 0)) (hBW 0 3 1))
      (fun n x hx => divergenceFieldStrength_two_eq hbr hBi n.2 hx (hFd n x hx))
  have d3 : (LocalConfiguration.smoothFamily P τ).HasWeight (fun D => adjointConnection D.1.potential) (fun n => divergenceFieldStrength n.1 3) 3 2 :=
    hasWeight_congr (hasWeight_sub (hasWeight_add (hasWeight_sub (hPW 0 2) (hPW 1 1)) (hPW 2 0)) (hBW 0 1 2))
      (fun n x hx => divergenceFieldStrength_three_eq hbr hBi n.2 hx (hFd n x hx))
  have hdiv : ∀ a : Fin 4, (LocalConfiguration.smoothFamily P τ).HasWeight (fun D => adjointConnection D.1.potential) (fun n => divergenceFieldStrength n.1 a) 3 2 := by
    intro a; fin_cases a
    exacts [d0, d1, d2, d3]
  have hdc : ∀ m a b, (LocalConfiguration.smoothFamily P τ).HasWeight (fun D => adjointConnection D.1.potential)
      (fun n => covariantDerivAlong n.1.frame (adjointConnection n.1.potential) m (n.1.fieldStrengthComponent a b)) 3 3 :=
    fun m a b => hasWeight_covariantDerivAlong (hWF a b) m
  have tbr : ∀ i, (LocalConfiguration.smoothFamily P τ).HasWeight (fun D => adjointConnection D.1.potential)
      (fun n x => InfinitesimalGaugeAlgebra.bracket (n.1.fieldStrengthComponent i j x) (n.1.fieldStrengthComponent i k x) - InfinitesimalGaugeAlgebra.bracket (n.1.fieldStrengthComponent i k x) (n.1.fieldStrengthComponent i j x) +
        ∑ m, (n.1.frame.structureCoeff i j m x • covariantDerivAlong n.1.frame (adjointConnection n.1.potential) m (n.1.fieldStrengthComponent i k) x -
          n.1.frame.structureCoeff i k m x • covariantDerivAlong n.1.frame (adjointConnection n.1.potential) m (n.1.fieldStrengthComponent i j) x) +
        covariantDerivAlong n.1.frame (adjointConnection n.1.potential) i (cyclicStructureTerm n.1 i j k) x) 4 3 := by
    intro i
    have b1 := hasWeight_cast (hasWeight_mono (hasWeight_bilinear InfinitesimalGaugeAlgebra.bracket hjac (hWF i j) (hWF i k)) (by norm_num : 2 ≤ 3))
      (by norm_num : 2 + 2 = 4) rfl
    have b2 := hasWeight_cast (hasWeight_mono (hasWeight_bilinear InfinitesimalGaugeAlgebra.bracket hjac (hWF i k) (hWF i j)) (by norm_num : 2 ≤ 3))
      (by norm_num : 2 + 2 = 4) rfl
    have sm := hasWeight_sum Finset.univ _ hΓ (fun m _ => hasWeight_sub
      (hasWeight_cast (hasWeight_smul (hc3 i j m) (hdc m i k)) (by norm_num : 1 + 3 = 4) rfl)
      (hasWeight_cast (hasWeight_smul (hc3 i k m) (hdc m i j)) (by norm_num : 1 + 3 = 4) rfl))
    exact hasWeight_add (hasWeight_add (hasWeight_sub b1 b2) sm) (hasWeight_covariantDerivAlong (hBW i j k) i)
  have hR : (LocalConfiguration.smoothFamily P τ).HasWeight (fun D => adjointConnection D.1.potential) (fun n => curvatureIdentityRhs n.1 j k) 4 3 :=
    hasWeight_add (hasWeight_sub (hasWeight_covariantDerivAlong (hdiv k) j) (hasWeight_covariantDerivAlong (hdiv j) k)) (hasWeight_sum Finset.univ _ hΓ
      (fun i _ => tbr i))
  refine hasWeight_congr hR (fun n x hx => ?_)
  have hF' : ∀ a b, ContDiffOn ℝ ∞ (n.1.fieldStrengthComponent a b) n.1.domain := fun a b => (hWF a b).contDiffOn_section n
  refine sumCovariantDerivSq_fieldStrength_eq hbr hBi n.2 hx (fun a i j => (hdc a i j).contDiffOn_section n) (fun a b c => (hBW a b c).contDiffOn_section n)
    ?_ j k
  intro i j' a b
  have h := ((Fact.out : CovariantDerivCommutatorIdentities) (InfinitesimalGaugeAlgebra r s) n.1.frame n.1.domain (adjointConnection n.1.potential) (n.1.fieldStrengthComponent a b) n.2.frame_isSmoothOn
    (hΓ n) (hF' a b)).2.1 x hx i j'
  rw [(hcurv n.1 n.2 x hx i j').2, sub_eq_iff_eq_add'] at h
  rw [h]
  abel

instance instFactWeightedCurvatureEstimate [Fact CovariantDerivCommutatorIdentities]
    [Fact HasWeightLinearityRules] [Fact HasWeightBilinearRule] [Fact RepresentationBracketIdentities] [Fact BasicFieldWeights] [Fact FieldStrengthCyclicIdentity] :
    Fact SecondCovariantDerivFieldStrengthWeight := ⟨secondCovariantDerivFieldStrengthWeight⟩

end MonopoleEquations
