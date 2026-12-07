import MonopoleEquations.BubblingCompactness.FieldSpinorJetNormDifferentialInequality
open scoped ContDiff Topology RealInnerProductSpace
open Set
noncomputable section
namespace MonopoleEquations
namespace FieldSpinorJetDensity
open PointwiseCovariantJetEstimates

theorem fieldSpinorJetDensityInequalities_of_identities (hWO : HasWeightMonotoneAndBoundedSections) (hWCG : SumCovariantDerivSqCurvatureHasWeight) (hWL : HasWeightTraceSecondDerivRule) (hWLin : HasWeightLinearityRules) (hcomm : CovariantDerivCommutatorIdentities)
    (hLB : FrameSumSecondDerivRules) (hRL : RepresentationBracketIdentities) : FieldSpinorJetDensityInequalities := by
  intro r s ι W _ _ ρ U e A ψ h hρ hFUB hsm
  set F := fieldSpinorScaleFamily ρ U e A ψ h with hFdef
  have hL := trivialRep_bracketIdentities hRL r s
  have hJ1 : ∀ n d x t, F.jetBound n d x t → 1 ≤ t := fun _ _ _ _ hJ => hJ.1
  have hFw : ∀ i j, F.HasWeight (fun n => adjointConnection (A n)) (fun n x => fieldStrength (e n) (A n) x i j) 2 2 :=
    fun i j =>
    { contDiffOn_connection := fun n => contDiffOn_adjointConnection (hsm n).1
      contDiffOn_section := fun n => contDiffOn_fieldStrength (h n) (hsm n).1 i j
      norm_iteratedCovariantDeriv_le := fun m => ⟨1, fun n x _ t hJ I hI => by
        rw [one_mul, show 2 + m = I.length + 2 by omega]
        exact hJ.2.1 i j I (by omega)⟩ }
  have hψw : F.HasWeight (fun n => associatedConnection ρ (A n)) ψ 1 1 :=
    { contDiffOn_connection := fun n => contDiffOn_associatedConnection ρ (hsm n).1
      contDiffOn_section := fun n => (hsm n).2
      norm_iteratedCovariantDeriv_le := fun m => ⟨1, fun n x _ t hJ I hI => by
        rw [one_mul, show 1 + m = I.length + 1 by omega]
        exact hJ.2.2 I (by omega)⟩ }
  have hcurvψ : ∀ n, ∀ x ∈ U n, ∀ i j,
      curvature (e n) (associatedConnection ρ (A n)) x i j = ρ (fieldStrength (e n) (A n) x i j) :=
    fun n x hx i j => curvature_associatedConnection ρ hρ.map_bracket (h n) (hsm n).1 hx i j
  have hcurvA : ∀ n, ∀ x ∈ U n, ∀ i j,
      curvature (e n) (adjointConnection (A n)) x i j = InfinitesimalGaugeAlgebra.bracket (fieldStrength (e n) (A n) x i j) :=
    fun n x hx i j => curvature_associatedConnection InfinitesimalGaugeAlgebra.bracket hL.bracket_bracket (h n) (hsm n).1 hx i j
  have hc : ∀ i j k, F.HasWeight (fun _ => (0 : Connection ℝ)) (fun n => (F.frame n).structureCoeff i j k) 1 1 := by
    intro i j k
    have h0 := ((hWO ι ℝ F (fun _ => (0 : Connection ℝ)) hJ1).2 hFUB).1 i j k
    have h1 := (hWO ι ℝ F (fun _ => (0 : Connection ℝ)) hJ1).1 _ 0 1 0 h0 (by norm_num)
    exact (hWLin ι ℝ ℝ F (fun _ => 0) (fun _ => 0)).2.1 _ 1 0 1 h1 (by norm_num)
  refine ⟨⟨hFw, hψw, hcurvψ⟩, fun hFP hlapψ => ?_⟩
  have hlapF := hWCG r s ι F A (fun n => (hsm n).1) hc hFw hFP
  have hbF : ∀ k, ∃ C : ℝ, 0 ≤ C ∧ ∀ a : Fin 4 × Fin 4 × (Fin k → Fin 4), ∀ n, ∀ x ∈ U n, ∀ T,
      F.jetBound n (k + 3) x T →
      ‖sumCovariantDerivSq (e n) (adjointConnection (A n)) (iteratedCovariantDerivAlong (e n) (adjointConnection (A n)) (List.ofFn a.2.2)
        (fun y => fieldStrength (e n) (A n) y a.1 a.2.1)) x‖ ≤ C * T ^ (k + 4) := by
    intro k
    refine exists_nonneg_forall_of_mono _ (fun a c c' hcc h n x hx T hJ =>
      (h n x hx T hJ).trans (mul_le_mul_of_nonneg_right hcc (pow_nonneg (F.nonneg_of_jetBound n _ x T hJ) _)))
      ?_
    rintro ⟨i, j, I⟩
    have hW := hWL ι (InfinitesimalGaugeAlgebra r s) (InfinitesimalGaugeAlgebra r s) F (fun n => adjointConnection (A n)) (fun n => adjointConnection (A n)) InfinitesimalGaugeAlgebra.bracket
      (fun i j n x => fieldStrength (e n) (A n) x i j)
      (fun n x i u v => by
        simp only [adjointConnection]
        generalize A n x i = a
        have := congrArg (fun L => L v) (hL.bracket_bracket a u)
        simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.mul_apply] at this
        rw [this]; abel)
      hcurvA hFw hc (fun n x => fieldStrength (e n) (A n) x i j) 2 (by norm_num) (hFw i j) (hlapF i j)
      (List.ofFn I)
    obtain ⟨c, hc'⟩ := hW.norm_iteratedCovariantDeriv_le 0
    refine ⟨c, fun n x hx T hJ => ?_⟩
    have e1 : 2 + (List.ofFn I).length + 1 + 0 = k + 3 := by simp; omega
    have e2 : 2 + (List.ofFn I).length + 2 + 0 = k + 4 := by simp; omega
    have := hc' n x hx T (by rw [e1]; exact hJ) [] rfl
    rw [e2] at this
    exact this
  have hbψ : ∀ k, ∃ C : ℝ, 0 ≤ C ∧ ∀ I : Fin (k + 1) → Fin 4, ∀ n, ∀ x ∈ U n, ∀ T,
      F.jetBound n (k + 3) x T →
      ‖sumCovariantDerivSq (e n) (associatedConnection ρ (A n)) (iteratedCovariantDerivAlong (e n) (associatedConnection ρ (A n)) (List.ofFn I) (ψ n)) x‖ ≤
        C * T ^ (k + 4) := by
    intro k
    refine exists_nonneg_forall_of_mono _ (fun a c c' hcc h n x hx T hJ =>
      (h n x hx T hJ).trans (mul_le_mul_of_nonneg_right hcc (pow_nonneg (F.nonneg_of_jetBound n _ x T hJ) _)))
      ?_
    intro I
    have hW := hWL ι (InfinitesimalGaugeAlgebra r s) W F (fun n => adjointConnection (A n)) (fun n => associatedConnection ρ (A n)) ρ
      (fun i j n x => fieldStrength (e n) (A n) x i j)
      (fun n x i u v => by
        simp only [adjointConnection, associatedConnection]
        generalize A n x i = a
        have := congrArg (fun L => L v) (hρ.map_bracket a u)
        simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.mul_apply] at this
        rw [this]; abel)
      hcurvψ hFw hc ψ 1 le_rfl hψw hlapψ (List.ofFn I)
    obtain ⟨c, hc'⟩ := hW.norm_iteratedCovariantDeriv_le 0
    refine ⟨c, fun n x hx T hJ => ?_⟩
    have e1 : 1 + (List.ofFn I).length + 1 + 0 = k + 3 := by simp; omega
    have e2 : 1 + (List.ofFn I).length + 2 + 0 = k + 4 := by simp; omega
    have := hc' n x hx T (by rw [e1]; exact hJ) [] rfl
    rw [e2] at this
    exact this
  choose C0F hC0F hbF' using hbF
  choose C0ψ hC0ψ hbψ' using hbψ
  choose C1 hC1 hY using fun k (ε : ℝ) (hε : 0 < ε) => exists_le_frameSumSecondDeriv_fieldSpinorJetNormSq hLB hcomm ρ k hε (hC0F k) (hC0ψ k)
  have hmA : ∀ n, (adjointConnection (A n)).IsMetricOn (U n) := fun n => adjointConnection_isMetricOn hL (hsm n).1
  have hm0 : ∀ n, (associatedConnection ρ (A n)).IsMetricOn (U n) :=
    fun n => ⟨contDiffOn_associatedConnection ρ (hsm n).1, fun _ _ _ _ _ => hρ.inner_apply_left_eq_neg _ _ _⟩
  refine ⟨fun k ε => if hε : 0 < ε then C1 k ε hε else 0, fun κ hκ => ?_⟩
  obtain ⟨C2, hC2⟩ := hlapψ.norm_iteratedCovariantDeriv_le 0
  refine ⟨|C2| * κ ^ 3, fun n S hS hSU hψκ => ⟨fun N => ?_, fun x hx => ?_⟩⟩
  · have hn := h n
    have hA := (hsm n).1
    have hψs := (hsm n).2
    refine
      { frame_isSmoothOn := ⟨hS, hn.contDiffOn.mono hSU, fun y hy => hn.isInvertible y (hSU hy)⟩
        scale_nonneg := by linarith
        contDiffOn := fun k => (contDiffOn_fieldSpinorJetNormSq hcomm ρ hn hA hψs k).mono hSU
        nonneg := fun k x _ => fieldSpinorJetNormSq_nonneg ρ _ _ _ k x
        frameGradientSq_le := fun k _ x hx => frameGradientSq_fieldSpinorJetNormSq_le hcomm ρ hn hA hψs (hmA n) (hm0 n) k (hSU hx)
        le_frameSumSecondDeriv := ?_ }
    intro k hk ε hε x hxS t hκt hjt
    have hx := hSU hxS
    have ht : 0 ≤ t := by linarith
    obtain ⟨T, htT, hhT, hTt⟩ := exists_ge_pow_le_pow_add t (fieldSpinorJetNormSq ρ (e n) (A n) (ψ n) (k + 1) x) ht
      (fieldSpinorJetNormSq_nonneg ρ _ _ _ _ x) (2 * k + 6) (by omega)
    have hT0 : 0 ≤ T := ht.trans htT
    have hsqt : ∀ m ≤ k, fieldSpinorJetNormSq ρ (e n) (A n) (ψ n) m x ≤ (T ^ (m + 2)) ^ 2 := fun m hm =>
      calc _ ≤ t ^ (2 * m + 4) := hjt m hm
        _ = (t ^ (m + 2)) ^ 2 := by ring
        _ ≤ (T ^ (m + 2)) ^ 2 :=
          pow_le_pow_left₀ (pow_nonneg ht _) (pow_le_pow_left₀ ht htT _) 2
    have hsqT : fieldSpinorJetNormSq ρ (e n) (A n) (ψ n) (k + 1) x ≤ (T ^ (k + 1 + 2)) ^ 2 := by
      calc _ ≤ T ^ (2 * k + 6) := hhT
        _ = _ := by ring
    have hJT : F.jetBound n (k + 3) x T := by
      refine ⟨by linarith, fun a b I hI => ?_, fun I hI => ?_⟩
      · apply WeightedSectionJetBounds.norm_iteratedCovariantDerivAlong_le_of_normSq_le (pow_nonneg hT0 _)
        refine (iteratedCovariantDerivNormSq_fieldStrength_le ρ (e n) (A n) (ψ n) I.length x a b).trans ?_
        rcases Nat.lt_or_ge I.length (k + 1) with hl | hl
        · exact hsqt _ (by omega)
        · have : I.length = k + 1 := by omega
          rw [this]; exact hsqT
      · cases I with
        | nil =>
          show ‖ψ n x‖ ≤ T ^ (0 + 1)
          rw [zero_add, pow_one]; linarith [hψκ x hxS]
        | cons i I' =>
          apply WeightedSectionJetBounds.norm_iteratedCovariantDerivAlong_le_of_normSq_le (pow_nonneg hT0 _)
          have hl : (i :: I').length = I'.length + 1 := rfl
          rw [hl]
          refine (iteratedCovariantDerivNormSq_spinor_le ρ (e n) (A n) (ψ n) I'.length x).trans ?_
          rw [show I'.length + 1 + 1 = I'.length + 2 by omega]
          simp only [hl] at hI
          rcases Nat.lt_or_ge I'.length (k + 1) with hl' | hl'
          · exact hsqt _ (by omega)
          · have : I'.length = k + 1 := by omega
            rw [this]; exact hsqT
    have hJF : ∀ a b (I : Fin k → Fin 4), ‖iteratedCovariantDerivAlong (e n) (adjointConnection (A n)) (List.ofFn I)
        (fun y => fieldStrength (e n) (A n) y a b) x‖ ≤ t ^ (k + 2) := fun a b I => by
      apply WeightedSectionJetBounds.norm_iteratedCovariantDerivAlong_le_of_normSq_le (pow_nonneg ht _)
      rw [List.length_ofFn]
      calc _ ≤ fieldSpinorJetNormSq ρ (e n) (A n) (ψ n) k x := iteratedCovariantDerivNormSq_fieldStrength_le ρ _ _ _ k x a b
        _ ≤ t ^ (2 * k + 4) := hjt k le_rfl
        _ = _ := by ring
    have hJψ : ∀ I : Fin (k + 1) → Fin 4,
        ‖iteratedCovariantDerivAlong (e n) (associatedConnection ρ (A n)) (List.ofFn I) (ψ n) x‖ ≤ t ^ (k + 2) := fun I => by
      apply WeightedSectionJetBounds.norm_iteratedCovariantDerivAlong_le_of_normSq_le (pow_nonneg ht _)
      rw [List.length_ofFn]
      calc _ ≤ fieldSpinorJetNormSq ρ (e n) (A n) (ψ n) k x := iteratedCovariantDerivNormSq_spinor_le ρ _ _ _ k x
        _ ≤ t ^ (2 * k + 4) := hjt k le_rfl
        _ = _ := by ring
    have hbF2 : ∀ a b (I : Fin k → Fin 4), ‖sumCovariantDerivSq (e n) (adjointConnection (A n))
        (iteratedCovariantDerivAlong (e n) (adjointConnection (A n)) (List.ofFn I) (fun y => fieldStrength (e n) (A n) y a b)) x‖ ≤
          C0F k * T ^ (k + 4) := by
      intro a b I
      have h0 := hbF' k (a, b, I) n x hx T
      exact h0 hJT
    have hbψ2 : ∀ I : Fin (k + 1) → Fin 4,
        ‖sumCovariantDerivSq (e n) (associatedConnection ρ (A n)) (iteratedCovariantDerivAlong (e n) (associatedConnection ρ (A n)) (List.ofFn I) (ψ n)) x‖ ≤
          C0ψ k * T ^ (k + 4) := fun I => hbψ' k I n x hx T hJT
    have := hY k ε hε (e n) (U n) (A n) (ψ n) hn hA hψs (hmA n) (hm0 n) x hx t T ht htT hTt
      hJF hJψ hbF2 hbψ2
    rw [dif_pos hε]
    exact this
  · have hxU := hSU hx
    set j0 := fieldSpinorJetNormSq ρ (e n) (A n) (ψ n) 0 x with hj0def
    have hj0 : 0 ≤ j0 := fieldSpinorJetNormSq_nonneg ρ _ _ _ 0 x
    set q := √(√j0) with hqdef
    have hq0 : 0 ≤ q := Real.sqrt_nonneg _
    have hq2 : q ^ 2 = √j0 := Real.sq_sqrt (Real.sqrt_nonneg _)
    have hq4 : q ^ 4 = j0 := by
      rw [show q ^ 4 = (q ^ 2) ^ 2 by ring, hq2, Real.sq_sqrt hj0]
    have hq3 : √j0 * √(√j0) = q ^ 3 := by rw [← hqdef, ← hq2]; ring
    set t := max κ q with htdef
    have hκt : κ ≤ t := le_max_left _ _
    have hqt : q ≤ t := le_max_right _ _
    have ht : 0 ≤ t := by linarith
    have hj0t : j0 ≤ (t ^ 2) ^ 2 := by
      rw [← hq4, show (t ^ 2) ^ 2 = t ^ 4 by ring]; exact pow_le_pow_left₀ hq0 hqt 4
    have hJ : F.jetBound n (2 + 0) x t := by
      refine ⟨by linarith, fun a b I hI => ?_, fun I hI => ?_⟩
      · have hl : I.length = 0 := by omega
        rw [hl]
        apply WeightedSectionJetBounds.norm_iteratedCovariantDerivAlong_le_of_normSq_le (pow_nonneg ht _)
        rw [hl]
        exact (iteratedCovariantDerivNormSq_fieldStrength_le ρ (e n) (A n) (ψ n) 0 x a b).trans hj0t
      · cases I with
        | nil =>
          show ‖ψ n x‖ ≤ t ^ (0 + 1)
          rw [zero_add, pow_one]; linarith [hψκ x hx]
        | cons i I' =>
          have hl : I'.length = 0 := by
            have h' := hI; simp only [List.length_cons] at h'; omega
          have hl2 : (i :: I').length = 0 + 1 := by simp [hl]
          rw [hl2]
          apply WeightedSectionJetBounds.norm_iteratedCovariantDerivAlong_le_of_normSq_le (pow_nonneg ht _)
          rw [hl2]
          exact (iteratedCovariantDerivNormSq_spinor_le ρ (e n) (A n) (ψ n) 0 x).trans hj0t
    have h1a := hC2 n x hxU t
    have h1 := h1a hJ [] rfl
    have h1' : ‖sumCovariantDerivSq (e n) (associatedConnection ρ (A n)) (ψ n) x‖ ≤ C2 * t ^ 3 := h1
    have hκ3 : 1 ≤ κ ^ 3 := one_le_pow₀ hκ
    have ht3 : t ^ 3 ≤ κ ^ 3 + q ^ 3 := by
      rcases le_total κ q with hh | hh
      · rw [htdef, max_eq_right hh]; linarith [pow_nonneg (show (0:ℝ) ≤ κ by linarith) 3]
      · rw [htdef, max_eq_left hh]; linarith [pow_nonneg hq0 3]
    have hq3' : q ^ 3 ≤ κ ^ 3 * q ^ 3 := le_mul_of_one_le_left (pow_nonneg hq0 3) hκ3
    have h3 : t ^ 3 ≤ κ ^ 3 * (1 + q ^ 3) := by
      have hr : κ ^ 3 * (1 + q ^ 3) = κ ^ 3 + κ ^ 3 * q ^ 3 := by ring
      rw [hr]; linarith
    rw [hq3]
    calc _ ≤ C2 * t ^ 3 := h1'
      _ ≤ |C2| * t ^ 3 := mul_le_mul_of_nonneg_right (le_abs_self _) (pow_nonneg ht 3)
      _ ≤ |C2| * (κ ^ 3 * (1 + q ^ 3)) :=
          mul_le_mul_of_nonneg_left h3 (abs_nonneg _)
      _ = _ := by ring

end FieldSpinorJetDensity

theorem fieldSpinorJetDensityInequalities_holds [Fact HasWeightMonotoneAndBoundedSections] [Fact SumCovariantDerivSqCurvatureHasWeight] [Fact HasWeightTraceSecondDerivRule] [Fact HasWeightLinearityRules] [Fact CovariantDerivCommutatorIdentities]
    [Fact FrameSumSecondDerivRules] [Fact RepresentationBracketIdentities] : FieldSpinorJetDensityInequalities :=
  FieldSpinorJetDensity.fieldSpinorJetDensityInequalities_of_identities Fact.out Fact.out Fact.out Fact.out Fact.out Fact.out Fact.out

instance instFactPolynomialCurvatureIdentity
    [Fact HasWeightMonotoneAndBoundedSections] [Fact SumCovariantDerivSqCurvatureHasWeight] [Fact HasWeightTraceSecondDerivRule] [Fact HasWeightLinearityRules] [Fact CovariantDerivCommutatorIdentities] [Fact FrameSumSecondDerivRules]
    [Fact RepresentationBracketIdentities] : Fact FieldSpinorJetDensityInequalities := ⟨fieldSpinorJetDensityInequalities_holds⟩

end MonopoleEquations
