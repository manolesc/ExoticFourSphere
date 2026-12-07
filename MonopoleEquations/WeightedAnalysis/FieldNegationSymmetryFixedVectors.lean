import MonopoleEquations.WeightedAnalysis.ExponentialAtPiIdentities
open scoped Quaternion RealInnerProductSpace
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath
namespace ExponentialProductFixedVectors

theorem eq_zero_of_fieldNegationSymmetry_exp_cylinderModel_eq (hmk : ∀ (a : Fin 4 → GaugeAlgebra) (φ : MatterSpace) (i : Fin 4), (mkField a φ).fst i = a i ∧ (mkField a φ).snd = φ)
    (hmk2 : ∀ u : FieldSpace, mkField (fun i => u.fst i) u.snd = u)
    (hσ : ∀ u : FieldSpace, fieldNegationSymmetry u = mkField ![-gaugeNegationSymmetry (u.fst 0), gaugeNegationSymmetry (u.fst 1), -gaugeNegationSymmetry (u.fst 2), gaugeNegationSymmetry (u.fst 3)] (bifundamentalDoubletFirstRep.positiveAction negationLift u.snd))
    (hactP : bifundamentalDoubletFirstRep.positiveAction negationLift = imaginaryUnitAction 1 ∘L bifundamentalDoubletFirstRep.groupAction imaginaryUnitGauge)
    (D : CouplingPath) (s e : ℝ) (he : e = 1 / 10 ∨ e = -(1 / 10)) (hG : AdmissibleExponentsAt (D.path.tauAt s) (D.path.exponentsAt s)) (v : FieldSpace)
    (hv : fieldNegationSymmetry (NormedSpace.exp ((-Real.pi) • (fieldSymbolComplexStructure ∘L D.cylinderModel e s)) v) = v) : v = 0 := by
  set A := (-Real.pi) • (fieldSymbolComplexStructure ∘L D.cylinderModel e s) with hA
  set y := D.path.exponentsAt s with hy
  have sl_eq : ∀ (i : Fin 4) (u : FieldSpace), connectionComponent i u = u.fst i := fun _ _ => rfl
  have sv_eq : ∀ u : FieldSpace, spinorComponent u = u.snd := fun _ => rfl
  have c0 : ∀ u, connectionComponent 0 (fieldNegationSymmetry u) = -(InfinitesimalGaugeAlgebra.adjointAction imaginaryUnitGauge (connectionComponent 0 u)) := fun u => by rw [hσ u, sl_eq, (hmk _ _ 0).1]; rfl
  have c1 : ∀ u, connectionComponent 1 (fieldNegationSymmetry u) = InfinitesimalGaugeAlgebra.adjointAction imaginaryUnitGauge (connectionComponent 1 u) := fun u => by rw [hσ u, sl_eq, (hmk _ _ 1).1]; rfl
  have c2 : ∀ u, connectionComponent 2 (fieldNegationSymmetry u) = -(InfinitesimalGaugeAlgebra.adjointAction imaginaryUnitGauge (connectionComponent 2 u)) := fun u => by rw [hσ u, sl_eq, (hmk _ _ 2).1]; rfl
  have c3 : ∀ u, connectionComponent 3 (fieldNegationSymmetry u) = InfinitesimalGaugeAlgebra.adjointAction imaginaryUnitGauge (connectionComponent 3 u) := fun u => by rw [hσ u, sl_eq, (hmk _ _ 3).1]; rfl
  have cs : ∀ u, spinorComponent (fieldNegationSymmetry u) = imaginaryUnitAction 1 (bifundamentalDoubletFirstRep.groupAction imaginaryUnitGauge (spinorComponent u)) := fun u => by
    rw [hσ u, sv_eq, (hmk _ _ 0).2, hactP]; rfl
  have w02 : connectionComponentsZeroTwo v = 0 := by
    have h1 := congrArg connectionComponentsZeroTwo hv
    have hT : ∀ x, connectionComponentsZeroTwo (fieldNegationSymmetry x) = -((InfinitesimalGaugeAlgebra.adjointAction imaginaryUnitGauge).prodMap (InfinitesimalGaugeAlgebra.adjointAction imaginaryUnitGauge) (connectionComponentsZeroTwo x)) := fun x =>
      Prod.ext (by simp [connectionComponentsZeroTwo, c0, prodMap_apply]) (by simp [connectionComponentsZeroTwo, c2, prodMap_apply])
    have hI : connectionComponentsZeroTwo (NormedSpace.exp A v) = _ :=
      congrArg (fun T : FieldSpace →L[ℝ] GaugeAlgebraPair => T v) (comp_exp_eq_exp_comp_of_comp_eq connectionComponentsZeroTwo A _ (connectionComponentsZeroTwo_comp_cylinderModel D e s))
    rw [hT] at h1
    simp only [ContinuousLinearMap.comp_apply] at hI
    rw [hI, prodMap_adjointAction_imaginaryUnitGauge, prodMap_bracket_torusVector, smul_add, smul_smul, smul_smul, ← add_assoc] at h1
    refine eq_zero_of_exp_apply_fixed_of_cos_ne_one (-Real.pi * (e - 1) + Real.pi) (Real.pi * (2 * y 0)) (Real.pi * (2 * y 1)) _ ?_ ?_ ?_ ?_
    · rw [exp_add_pi_smul_prodComplexStructure_apply, map_neg]; exact neg_eq_iff_eq_neg.mp h1 |>.symm ▸ by rw [neg_neg]
    · rw [show -Real.pi * (e - 1) + Real.pi = Real.pi * (2 - e) by ring]
      apply cos_pi_mul_ne_one; intro n hn
      rcases he with rfl | rfl
      · have h2 : (19 : ℝ) = 20 * n := by linarith
        have h3 : (19 : ℤ) = 20 * n := by exact_mod_cast h2
        omega
      · have h2 : (21 : ℝ) = 20 * n := by linarith
        have h3 : (21 : ℤ) = 20 * n := by exact_mod_cast h2
        omega
    · intro ε hε
      rw [show -Real.pi * (e - 1) + Real.pi + Real.pi + ε * (Real.pi * (2 * y 0)) =
        Real.pi * ((3 - e) + ε * (2 * y 0)) by ring]
      exact cos_pi_mul_ne_one _ (add_sign_mul_two_mul_ne_two_mul (y 0) e (3 - e) 1 he (by push_cast; ring) (hG.root_exponents_separated 0 (Or.inl rfl)) ε hε)
    · intro ε hε
      rw [show -Real.pi * (e - 1) + Real.pi + Real.pi + ε * (Real.pi * (2 * y 1)) =
        Real.pi * ((3 - e) + ε * (2 * y 1)) by ring]
      exact cos_pi_mul_ne_one _ (add_sign_mul_two_mul_ne_two_mul (y 1) e (3 - e) 1 he (by push_cast; ring) (hG.root_exponents_separated 1 (Or.inr rfl)) ε hε)
  have w13 : connectionComponentsOneThree v = 0 := by
    have h1 := congrArg connectionComponentsOneThree hv
    have hT : ∀ x, connectionComponentsOneThree (fieldNegationSymmetry x) = (InfinitesimalGaugeAlgebra.adjointAction imaginaryUnitGauge).prodMap (InfinitesimalGaugeAlgebra.adjointAction imaginaryUnitGauge) (connectionComponentsOneThree x) := fun x =>
      Prod.ext (by simp [connectionComponentsOneThree, c1, prodMap_apply]) (by simp [connectionComponentsOneThree, c3, prodMap_apply])
    have hI : connectionComponentsOneThree (NormedSpace.exp A v) = _ :=
      congrArg (fun T : FieldSpace →L[ℝ] GaugeAlgebraPair => T v) (comp_exp_eq_exp_comp_of_comp_eq connectionComponentsOneThree A _ (connectionComponentsOneThree_comp_cylinderModel D e s))
    rw [hT] at h1
    simp only [ContinuousLinearMap.comp_apply] at hI
    rw [hI, prodMap_adjointAction_imaginaryUnitGauge, prodMap_bracket_torusVector, smul_add, smul_smul, smul_smul, ← add_assoc] at h1
    refine eq_zero_of_exp_apply_fixed_of_cos_ne_one (-Real.pi * -(1 / 10)) (Real.pi * (2 * y 0)) (Real.pi * (2 * y 1)) _ h1 ?_ ?_ ?_
    · rw [show -Real.pi * -(1 / 10) = Real.pi * (1 / 10) by ring]
      apply cos_pi_mul_ne_one; intro n hn
      have h2 : (1 : ℝ) = 20 * n := by linarith
      have h3 : (1 : ℤ) = 20 * n := by exact_mod_cast h2
      omega
    · intro ε hε
      rw [show -Real.pi * -(1 / 10) + Real.pi + ε * (Real.pi * (2 * y 0)) =
        Real.pi * (11 / 10 + ε * (2 * y 0)) by ring]
      exact cos_pi_mul_ne_one _ (add_sign_mul_two_mul_ne_two_mul (y 0) (-(1 / 10)) (11 / 10) 0 (Or.inr rfl) (by norm_num)
        (hG.root_exponents_separated 0 (Or.inl rfl)) ε hε)
    · intro ε hε
      rw [show -Real.pi * -(1 / 10) + Real.pi + ε * (Real.pi * (2 * y 1)) =
        Real.pi * (11 / 10 + ε * (2 * y 1)) by ring]
      exact cos_pi_mul_ne_one _ (add_sign_mul_two_mul_ne_two_mul (y 1) (-(1 / 10)) (11 / 10) 0 (Or.inr rfl) (by norm_num)
        (hG.root_exponents_separated 1 (Or.inr rfl)) ε hε)
  have ws : spinorComponent v = 0 := by
    have h1 := congrArg spinorComponent hv
    rw [cs] at h1
    have hI : spinorComponent (NormedSpace.exp A v) = _ :=
      congrArg (fun T : FieldSpace →L[ℝ] MatterSpace => T v) (comp_exp_eq_exp_comp_of_comp_eq spinorComponent A _ (spinorComponent_comp_cylinderModel D e s))
    simp only [ContinuousLinearMap.comp_apply] at hI
    rw [hI, gaugeAction_torusVector] at h1
    have hX : Real.pi • ((-y 0) • rightMulJ + (2 * y 1) • tripletHalfRotation + y 2 • bifundamentalComplexStructure + y 3 • secondBlockComplexStructure) =
        (Real.pi * -y 0) • rightMulJ + (Real.pi * (2 * y 1)) • tripletHalfRotation + (Real.pi * y 2) • bifundamentalComplexStructure + (Real.pi * y 3) • secondBlockComplexStructure := by
      simp only [smul_add, smul_smul]
    rw [hX] at h1
    have hcomm : Commute ((Real.pi / 2) • imaginaryUnitAction 1) ((Real.pi * -y 0) • rightMulJ + (Real.pi * (2 * y 1)) • tripletHalfRotation +
        (Real.pi * y 2) • bifundamentalComplexStructure + (Real.pi * y 3) • secondBlockComplexStructure) :=
      ((((commute_imaginaryUnitAction_one_rightMulJ.smul_left _).smul_right _).add_right ((commute_imaginaryUnitAction_one_tripletHalfRotation.smul_left _).smul_right _)).add_right
        ((commute_imaginaryUnitAction_one_bifundamentalComplexStructure.smul_left _).smul_right _)).add_right ((commute_imaginaryUnitAction_one_secondBlockComplexStructure.smul_left _).smul_right _)
    rw [exp_add_of_commute hcomm, ContinuousLinearMap.mul_apply, exp_pi_div_two_smul_imaginaryUnitAction_apply, groupAction_imaginaryUnitGauge] at h1
    have hM : Commute (imaginaryUnitAction 1) (1 + (2 : ℝ) • (tripletHalfRotation * tripletHalfRotation)) :=
      (Commute.one_right _).add_right ((commute_imaginaryUnitAction_one_tripletHalfRotation.mul_right commute_imaginaryUnitAction_one_tripletHalfRotation).smul_right _)
    have key : ∀ z : MatterSpace, imaginaryUnitAction 1 ((-(rightMulJ * (1 + (2 : ℝ) • (tripletHalfRotation * tripletHalfRotation)))) (imaginaryUnitAction 1 z)) =
        rightMulJ ((1 + (2 : ℝ) • (tripletHalfRotation * tripletHalfRotation)) z) := by
      intro z
      rw [ContinuousLinearMap.neg_apply, ContinuousLinearMap.mul_apply, ← apply_apply_comm_of_commute hM, ← apply_apply_comm_of_commute commute_imaginaryUnitAction_one_rightMulJ,
        map_neg, imaginaryUnitAction_one_apply_apply, neg_neg]
    rw [key] at h1
    have hκ : 0 < coneExponent (D.path.tauAt s) / 2 := by simp only [coneExponent]; linarith [hG.mem_unitInterval.1]
    refine eq_zero_of_fixed_rightMulJ_exp (Real.pi * -y 0) (Real.pi * (2 * y 1)) (Real.pi * y 2) (Real.pi * y 3) _ h1 ?_ ?_ ?_
    · intro ε hε
      have hs : IsSign (-ε) := by rcases hε with rfl | rfl <;> simp [IsSign]
      rw [show Real.pi * -y 0 + Real.pi / 2 + ε * (Real.pi * y 3) = Real.pi * (1 / 2 - (y 0 + -ε * y 3)) by ring]
      exact cos_pi_mul_ne_one _ (ne_two_mul_of_le_abs_add_two_mul _ _ hκ (fun n => (hG.spinor_exponents_separated n (-ε) hs).2.1))
    · intro ε hε
      have hs : IsSign (-ε) := by rcases hε with rfl | rfl <;> simp [IsSign]
      rw [show Real.pi * -y 0 + Real.pi / 2 + ε * (Real.pi * y 2) = Real.pi * (1 / 2 - (y 0 + -ε * y 2)) by ring]
      exact cos_pi_mul_ne_one _ (ne_two_mul_of_le_abs_add_two_mul _ _ hκ (fun n => (hG.spinor_exponents_separated n (-ε) hs).1))
    · intro ε ε' hε hε'
      have hs : IsSign ε' := hε'
      rcases hε with rfl | rfl
      · have hq := ne_two_mul_of_le_abs_add_two_mul _ _ hκ (fun n => (hG.spinor_exponents_separated n ε' hs).2.2.1)
        rw [show Real.pi * -y 0 + Real.pi / 2 + Real.pi + 1 * (Real.pi * (2 * y 1)) + ε' * (Real.pi * y 2) =
          Real.pi * (2 - (1 / 2 - (-y 0 + 2 * y 1 + ε' * y 2))) by ring]
        exact cos_pi_mul_ne_one _ (fun k hk => hq (1 - k) (by push_cast; linarith))
      · have hq := ne_two_mul_of_le_abs_add_two_mul _ _ hκ (fun n => (hG.spinor_exponents_separated n ε' hs).2.2.2)
        rw [show Real.pi * -y 0 + Real.pi / 2 + Real.pi + -1 * (Real.pi * (2 * y 1)) + ε' * (Real.pi * y 2) =
          Real.pi * (2 - (1 / 2 - (-y 0 - 2 * y 1 + ε' * y 2))) by ring]
        exact cos_pi_mul_ne_one _ (fun k hk => hq (1 - k) (by push_cast; linarith))
  have f : ∀ i, v.fst i = 0 := by
    intro i
    fin_cases i
    · exact congrArg Prod.fst w02
    · exact congrArg Prod.fst w13
    · exact congrArg Prod.snd w02
    · exact congrArg Prod.snd w13
  have hs : v.snd = 0 := ws
  rw [← hmk2 v]
  simp only [f, hs]
  rfl

end ExponentialProductFixedVectors
end MonopoleEquations
