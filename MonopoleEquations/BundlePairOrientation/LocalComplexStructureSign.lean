import MonopoleEquations.BundlePairOrientation.SignedRotationFamily
open scoped ContDiff Manifold Topology
noncomputable section
namespace MonopoleEquations
open BlockRotationComplexStructure

theorem localComplexStructureSignOne_of_facts [Fact OrientationSignHomomorphism] [Fact IndexSignIsoInvariant] [Fact IndexSignAdditive] [Fact ComplexStructureIndexEvenSignOne] [Fact AtlasPropertiesHold] :
    LocalComplexStructureSignOne := by
  intro X _ _ _ _ _ _ _ 𝒜 G W _ _ _ W' _ _ _ C hC Ω K π π' J J' L L' k hJ hL hK hKΩ hLπ hLJ
  have hA : 𝒜.IsAdmissible := (inferInstance : Fact AtlasPropertiesHold).out (X := X) 𝒜
  obtain ⟨χ, hχs, hχK, hχ⟩ := exists_smooth_cutoff hJ.isOpen hK hKΩ
  obtain ⟨hD, -, hSum⟩ := (Fact.out : IndexSignAdditive) X 𝒜 G W W' C hC W W' C hC
  obtain ⟨⟨h11, hs11⟩, -, -⟩ := (Fact.out : OrientationSignHomomorphism) X 𝒜 G W W' C hC k
  obtain ⟨hAiso, hAsgn⟩ := hSum L L' (fun _ _ => 1) (fun _ _ => 1) k hL h11
  rw [hs11, mul_one] at hAsgn
  have hJs : ∀ a, ∀ x ∈ 𝒜.chartTargetOver Ω a, J a x * J a x = -π ∧ J a x * π = J a x ∧ π * J a x = J a x :=
    fun a x hx => ⟨(hJ.sq_eq_neg_projection a x hx).1, (hJ.sq_eq_neg_projection a x hx).2.1, (hJ.sq_eq_neg_projection a x hx).2.2.1⟩
  have hJs' : ∀ a, ∀ x ∈ 𝒜.chartTargetOver Ω a,
      J' a x * J' a x = -π' ∧ J' a x * π' = J' a x ∧ π' * J' a x = J' a x :=
    fun a x hx => ⟨(hJ.sq_eq_neg_projection a x hx).2.2.2.1, (hJ.sq_eq_neg_projection a x hx).2.2.2.2.1, (hJ.sq_eq_neg_projection a x hx).2.2.2.2.2⟩
  have hRiso : (C.orthogonalSum C).IsIso (C.orthogonalSum C) (signedRotationFamily 𝒜 χ 1 π J) (signedRotationFamily 𝒜 χ 1 π' J') := by
    refine ⟨⟨contDiffOn_signedRotationFamily hA hJ.isOpen hχs hχ (fun a => (hJ.contDiffOn a).1) 1, ?_⟩,
      ⟨contDiffOn_signedRotationFamily hA hJ.isOpen hχs hχ (fun a => (hJ.contDiffOn a).2) 1, ?_⟩, ?_, ?_⟩
    · intro a b x hx
      show signedRotationFamily 𝒜 χ 1 π J a x ∘L orthogonalSumProd (C.sourceCocycle a b x ∘L orthogonalSumFst W W) (C.sourceCocycle a b x ∘L orthogonalSumSnd W W) =
        orthogonalSumProd (C.sourceCocycle a b x ∘L orthogonalSumFst W W) (C.sourceCocycle a b x ∘L orthogonalSumSnd W W) ∘L signedRotationFamily 𝒜 χ 1 π J b (𝒜.transition a b x)
      rw [orthogonalSumProd_eq_blockOperator]
      exact signedRotationFamily_comp_transition_comm hA hχ 1 C.sourceCocycle hJ.isConstantBundleMap_projection.1 (fun a b x hx => (hJ.mul_cocycle_eq_cocycle_mul a b x hx).1) a b x hx
    · intro a b x hx
      show signedRotationFamily 𝒜 χ 1 π' J' a x ∘L orthogonalSumProd (C.targetCocycle a b x ∘L orthogonalSumFst W' W') (C.targetCocycle a b x ∘L orthogonalSumSnd W' W') =
        orthogonalSumProd (C.targetCocycle a b x ∘L orthogonalSumFst W' W') (C.targetCocycle a b x ∘L orthogonalSumSnd W' W') ∘L signedRotationFamily 𝒜 χ 1 π' J' b (𝒜.transition a b x)
      rw [orthogonalSumProd_eq_blockOperator]
      exact signedRotationFamily_comp_transition_comm hA hχ 1 C.targetCocycle hJ.isConstantBundleMap_projection.2 (fun a b x hx => (hJ.mul_cocycle_eq_cocycle_mul a b x hx).2) a b x hx
    · intro a x hx
      exact ⟨isInvertible_of_mul_eq_one _ _ (signedRotationFamily_mul_neg hχ hJ.idempotent.1 hJs a x hx).2 (signedRotationFamily_mul_neg hχ hJ.idempotent.1 hJs a x hx).1,
        isInvertible_of_mul_eq_one _ _ (signedRotationFamily_mul_neg hχ hJ.idempotent.2 hJs' a x hx).2 (signedRotationFamily_mul_neg hχ hJ.idempotent.2 hJs' a x hx).1⟩
    · intro a x hx i
      show signedRotationFamily 𝒜 χ 1 π' J' a x ∘L orthogonalSumMap (C.symbol i) (C.symbol i) = orthogonalSumMap (C.symbol i) (C.symbol i) ∘L signedRotationFamily 𝒜 χ 1 π J a x
      rw [orthogonalSumMap_eq_blockOperator]
      exact signedRotationFamily_comp_diagonal_comm hχ 1 (C.symbol i) (hJ.projection_comp_symbol_eq_symbol_comp i) (fun a x hx => hJ.comp_symbol_eq_symbol_comp a x hx i) a x hx
  obtain ⟨-, -, hIS⟩ := (Fact.out : IndexSignIsoInvariant) X 𝒜 G _ _ (C.orthogonalSum C) hD _ _ (C.orthogonalSum C) hD _ _ hRiso
  have hcond : ∀ a, ∀ x ∈ 𝒜.chartTarget a,
      (signedRotationFamily 𝒜 χ 1 π J a x * orthogonalSumMap (L a x) 1 * signedRotationFamily 𝒜 χ (-1) π J a x) ∘L signedRotationFamily 𝒜 χ 1 π J a x =
        signedRotationFamily 𝒜 χ 1 π J a x ∘L orthogonalSumMap (L a x) 1 ∧
      (signedRotationFamily 𝒜 χ 1 π' J' a x * orthogonalSumMap (L' a x) 1 * signedRotationFamily 𝒜 χ (-1) π' J' a x) ∘L signedRotationFamily 𝒜 χ 1 π' J' a x =
        signedRotationFamily 𝒜 χ 1 π' J' a x ∘L orthogonalSumMap (L' a x) 1 := by
    intro a x hx
    constructor
    · show signedRotationFamily 𝒜 χ 1 π J a x * orthogonalSumMap (L a x) 1 * signedRotationFamily 𝒜 χ (-1) π J a x * signedRotationFamily 𝒜 χ 1 π J a x =
        signedRotationFamily 𝒜 χ 1 π J a x * orthogonalSumMap (L a x) 1
      rw [mul_assoc _ (signedRotationFamily 𝒜 χ (-1) π J a x), (signedRotationFamily_mul_neg hχ hJ.idempotent.1 hJs a x hx).2, mul_one]
    · show signedRotationFamily 𝒜 χ 1 π' J' a x * orthogonalSumMap (L' a x) 1 * signedRotationFamily 𝒜 χ (-1) π' J' a x * signedRotationFamily 𝒜 χ 1 π' J' a x =
        signedRotationFamily 𝒜 χ 1 π' J' a x * orthogonalSumMap (L' a x) 1
      rw [mul_assoc _ (signedRotationFamily 𝒜 χ (-1) π' J' a x), (signedRotationFamily_mul_neg hχ hJ.idempotent.2 hJs' a x hx).2, mul_one]
  obtain ⟨hhiso, hhsgn⟩ := hIS (fun a x => orthogonalSumMap (L a x) 1) (fun a x => orthogonalSumMap (L' a x) 1)
    (fun a x => signedRotationFamily 𝒜 χ 1 π J a x * orthogonalSumMap (L a x) 1 * signedRotationFamily 𝒜 χ (-1) π J a x)
    (fun a x => signedRotationFamily 𝒜 χ 1 π' J' a x * orthogonalSumMap (L' a x) 1 * signedRotationFamily 𝒜 χ (-1) π' J' a x) k hAiso hcond
  have hJ0iso : (C.orthogonalSum C).IsIso (C.orthogonalSum C) (fun _ _ => standardComplexStructure W) (fun _ _ => standardComplexStructure W') := by
    refine ⟨⟨fun a => contDiffOn_const, ?_⟩, ⟨fun a => contDiffOn_const, ?_⟩, ?_, ?_⟩
    · intro a b x hx
      show standardComplexStructure W ∘L orthogonalSumProd (C.sourceCocycle a b x ∘L orthogonalSumFst W W) (C.sourceCocycle a b x ∘L orthogonalSumSnd W W) =
        orthogonalSumProd (C.sourceCocycle a b x ∘L orthogonalSumFst W W) (C.sourceCocycle a b x ∘L orthogonalSumSnd W W) ∘L standardComplexStructure W
      rw [orthogonalSumProd_eq_blockOperator]; exact standardComplexStructure_comp_diagonal_comm _
    · intro a b x hx
      show standardComplexStructure W' ∘L orthogonalSumProd (C.targetCocycle a b x ∘L orthogonalSumFst W' W') (C.targetCocycle a b x ∘L orthogonalSumSnd W' W') =
        orthogonalSumProd (C.targetCocycle a b x ∘L orthogonalSumFst W' W') (C.targetCocycle a b x ∘L orthogonalSumSnd W' W') ∘L standardComplexStructure W'
      rw [orthogonalSumProd_eq_blockOperator]; exact standardComplexStructure_comp_diagonal_comm _
    · intro a x hx
      exact ⟨isInvertible_of_mul_eq_one _ (-standardComplexStructure W) (by rw [neg_mul, standardComplexStructure_mul_self, neg_neg]) (by rw [mul_neg, standardComplexStructure_mul_self, neg_neg]),
        isInvertible_of_mul_eq_one _ (-standardComplexStructure W') (by rw [neg_mul, standardComplexStructure_mul_self, neg_neg]) (by rw [mul_neg, standardComplexStructure_mul_self, neg_neg])⟩
    · intro a x hx i
      show standardComplexStructure W' ∘L orthogonalSumMap (C.symbol i) (C.symbol i) = orthogonalSumMap (C.symbol i) (C.symbol i) ∘L standardComplexStructure W
      rw [orthogonalSumMap_eq_blockOperator]; exact standardComplexStructure_comp_diagonal_comm _
  obtain ⟨-, hsign⟩ := (Fact.out : ComplexStructureIndexEvenSignOne) X 𝒜 G _ _ (C.orthogonalSum C) hD _ _ hJ0iso
    (fun a x _ => ⟨standardComplexStructure_mul_self, standardComplexStructure_mul_self⟩)
  have hcomm : ∀ a, ∀ x ∈ 𝒜.chartTarget a,
      signedRotationFamily 𝒜 χ 1 π J a x * orthogonalSumMap (L a x) 1 * signedRotationFamily 𝒜 χ (-1) π J a x * standardComplexStructure W =
        standardComplexStructure W * (signedRotationFamily 𝒜 χ 1 π J a x * orthogonalSumMap (L a x) 1 * signedRotationFamily 𝒜 χ (-1) π J a x) ∧
      signedRotationFamily 𝒜 χ 1 π' J' a x * orthogonalSumMap (L' a x) 1 * signedRotationFamily 𝒜 χ (-1) π' J' a x * standardComplexStructure W' =
        standardComplexStructure W' * (signedRotationFamily 𝒜 χ 1 π' J' a x * orthogonalSumMap (L' a x) 1 * signedRotationFamily 𝒜 χ (-1) π' J' a x) := by
    intro a x hx
    by_cases hKx : (𝒜.chart a).symm x ∈ K
    · have hO : x ∈ 𝒜.chartTargetOver Ω a := ⟨hx, hKΩ hKx⟩
      have hth : rotationAngle 𝒜 χ a x = Real.pi / 4 := by simp [rotationAngle, FiniteAtlas.localize, hχK _ hKx]
      have hc : Real.cos (rotationAngle 𝒜 χ a x) = √2 / 2 := by rw [hth, Real.cos_pi_div_four]
      have hs : Real.sin (rotationAngle 𝒜 χ a x) = √2 / 2 := by rw [hth, Real.sin_pi_div_four]
      have hcc : √2 / 2 * (√2 / 2) = 1 / 2 := by
        rw [div_mul_div_comm, Real.mul_self_sqrt (by norm_num)]; norm_num
      obtain ⟨hL1, hLπ1, hL1', hLπ1', -⟩ := hLπ a x hx
      obtain ⟨hLJ1, hLJ1'⟩ := hLJ a x hO
      obtain ⟨j1, j2, j3⟩ := hJs a x hO
      obtain ⟨j1', j2', j3'⟩ := hJs' a x hO
      simp only [signedRotationFamily, hc, hs, one_mul, neg_one_mul, orthogonalSumMap_eq_blockOperator]
      exact ⟨commute_standardComplexStructure_blockRotation_conj hJ.idempotent.1 j1 j2 j3 hL1 hLπ1 hLJ1 _ hcc,
        commute_standardComplexStructure_blockRotation_conj hJ.idempotent.2 j1' j2' j3' hL1' hLπ1' hLJ1' _ hcc⟩
    · obtain ⟨hL1, hL1'⟩ := (hLπ a x hx).2.2.2.2 hKx
      rw [hL1, hL1', orthogonalSumMap_eq_blockOperator, orthogonalSumMap_eq_blockOperator, ← one_eq_blockOperator, ← one_eq_blockOperator, mul_one, mul_one,
        (signedRotationFamily_mul_neg hχ hJ.idempotent.1 hJs a x hx).1, (signedRotationFamily_mul_neg hχ hJ.idempotent.2 hJs' a x hx).1]
      simp
  exact hAsgn.symm.trans (hhsgn.symm.trans (hsign _ _ k hhiso hcomm))

instance instFactLocalComplexStructureSignOne
    [Fact OrientationSignHomomorphism] [Fact IndexSignIsoInvariant] [Fact IndexSignAdditive] [Fact ComplexStructureIndexEvenSignOne] [Fact AtlasPropertiesHold] : Fact LocalComplexStructureSignOne :=
  ⟨localComplexStructureSignOne_of_facts⟩

end MonopoleEquations
