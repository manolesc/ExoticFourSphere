import FourManifoldQuotient.CellHolonomy.ChamberPointComputations

open Set unitInterval Real

namespace FourManifoldQuotient
open GenericLocusHolonomy GenericLocusWinding

theorem holonomyEqWindingPow_of_holonomyHasStandardGauge [Fact HolonomyHasStandardGauge] : HolonomyEqWindingPow := by
  intro G _ K v hP ha hb h2 h3
  have hK : ∀ ⦃p q : ↥genericLocus⦄ (γ : Path p q), K.toFun γ ∈ Subgroup.zpowers v.third :=
    fun p q γ => vertexSubgroup_le_zpowers_third v ha hb h2 h3 (hP.mem_vertexSubgroup γ)
  obtain ⟨-, -, hall⟩ := holonomyAdmitsStandardGauge_holds
  obtain ⟨g, w, hw⟩ := hall G (holonomyDivPowTurns K v.third hK)
  have kv : ∀ (C : Fin 12) (D D' : Fin 6) {p q : ↥arrangementComplement} (γ : Path p q), p ∈ imaginaryDirectionTube D → q ∈ imaginaryDirectionTube D' →
      (∀ t, γ t ∈ chamberSlitSet C) → (holonomyDivPowTurns K v.third hK).toFun (γ.map coordChangeMap.continuous) =
        (v.evalWord (chamberDirectionWord C D))⁻¹ * v.evalWord (chamberDirectionWord C D') *
          (v.third ^ pathTurns ((γ.map coordChangeMap.continuous).map angleMap.continuous))⁻¹ := by
    intro C D D' p q γ hp hq hγ
    show K.toFun _ * ((genericLocusPowTurnsHolonomy v.third).toFun _)⁻¹ = _
    rw [genericLocusPowTurnsHolonomy_toFun, ← (hP.isStandardGauge_comap coordChangeMap (fun _ => rfl)).toFun_eq_of_mem_chamberSlitSet C D D' γ hp hq hγ]
    rfl
  have cmp : ∀ (C : Fin 12) (D : Fin 6) {p q : ↥arrangementComplement} (γ γ0 : Path p q), p ∈ imaginaryDirectionTube 1 → q ∈ imaginaryDirectionTube D →
      (∀ t, γ t ∈ chamberSlitSet C) → (∀ t, γ0 t ∈ chamberSlitSet 0) →
      (holonomyDivPowTurns K v.third hK).toFun (γ.map coordChangeMap.continuous) = (holonomyDivPowTurns K v.third hK).toFun (γ0.map coordChangeMap.continuous) →
      w.evalWord (chamberDirectionWord C D) = 1 := by
    intro C D p q γ γ0 hp hq hγ hγ0 e
    have e1 := (hw.isStandardGauge_comap coordChangeMap (fun _ => rfl)).toFun_eq_of_mem_chamberSlitSet C 1 D γ hp hq hγ
    have e2 := (hw.isStandardGauge_comap coordChangeMap (fun _ => rfl)).toFun_eq_of_mem_chamberSlitSet 0 1 D γ0 hp hq hγ0
    have e3 : (((holonomyDivPowTurns K v.third hK).gaugeTransform g).comap coordChangeMap).toFun γ =
        (((holonomyDivPowTurns K v.third hK).gaugeTransform g).comap coordChangeMap).toFun γ0 := by
      show g _ * (holonomyDivPowTurns K v.third hK).toFun _ * _ = g _ * (holonomyDivPowTurns K v.third hK).toFun _ * _
      rw [e]
    rw [e1, e2, chamberDirectionWord_apply_one_eq_nil, chamberDirectionWord_apply_one_eq_nil, chamberDirectionWord_zero_apply_eq_nil] at e3
    simpa [FiveTuple.evalWord] using e3
  have n1 := arrangementFormsImNeZero_of_sign_mul_im_pos imaginaryDirectionSign_mul_im_pos_pointITwoI
  have r30 : w.evalWord (chamberDirectionWord 3 0) = 1 := by
    refine cmp 3 0 (pathThroughChamberPoint isRealChamberPoint_pointThreeHalvesZero n1 (arrangementFormsImNeZero_of_sign_mul_im_pos imaginaryDirectionSign_mul_im_pos_pointIZero)) (pathThroughChamberPoint isRealChamberPoint_pointHalfTwo n1 (arrangementFormsImNeZero_of_sign_mul_im_pos imaginaryDirectionSign_mul_im_pos_pointIZero)) imaginaryDirectionSign_mul_im_pos_pointITwoI imaginaryDirectionSign_mul_im_pos_pointIZero
      (pathThroughChamberPoint_mem_chamberSlitSet _ _ _) (pathThroughChamberPoint_mem_chamberSlitSet _ _ _) ?_
    rw [kv 3 1 0 (pathThroughChamberPoint isRealChamberPoint_pointThreeHalvesZero n1 (arrangementFormsImNeZero_of_sign_mul_im_pos imaginaryDirectionSign_mul_im_pos_pointIZero)) imaginaryDirectionSign_mul_im_pos_pointITwoI imaginaryDirectionSign_mul_im_pos_pointIZero (pathThroughChamberPoint_mem_chamberSlitSet _ _ _),
      kv 0 1 0 (pathThroughChamberPoint isRealChamberPoint_pointHalfTwo n1 (arrangementFormsImNeZero_of_sign_mul_im_pos imaginaryDirectionSign_mul_im_pos_pointIZero)) imaginaryDirectionSign_mul_im_pos_pointITwoI imaginaryDirectionSign_mul_im_pos_pointIZero (pathThroughChamberPoint_mem_chamberSlitSet _ _ _),
      pathTurns_eq_floor_arg_sub_of_chamberSignVector_eq_one (by decide) _ (pathThroughChamberPoint_mem_chamberSlitSet _ _ _), pathTurns_eq_floor_arg_sub_of_chamberSignVector_eq_one (by decide) _ (pathThroughChamberPoint_mem_chamberSlitSet _ _ _)]
    simp [chamberDirectionWord, FiveTuple.evalWord, FiveTuple.letterValue, ha, h3, pointITwoI, pointIZero]
  have r62 : w.evalWord (chamberDirectionWord 6 2) = 1 := by
    refine cmp 6 2 (pathThroughChamberPoint isRealChamberPoint_pointNegHalfTwo n1 (arrangementFormsImNeZero_of_sign_mul_im_pos imaginaryDirectionSign_mul_im_pos_pointNegITwoI)) (pathThroughChamberPoint isRealChamberPoint_pointHalfTwo n1 (arrangementFormsImNeZero_of_sign_mul_im_pos imaginaryDirectionSign_mul_im_pos_pointNegITwoI)) imaginaryDirectionSign_mul_im_pos_pointITwoI imaginaryDirectionSign_mul_im_pos_pointNegITwoI
      (pathThroughChamberPoint_mem_chamberSlitSet _ _ _) (pathThroughChamberPoint_mem_chamberSlitSet _ _ _) ?_
    rw [kv 6 1 2 (pathThroughChamberPoint isRealChamberPoint_pointNegHalfTwo n1 (arrangementFormsImNeZero_of_sign_mul_im_pos imaginaryDirectionSign_mul_im_pos_pointNegITwoI)) imaginaryDirectionSign_mul_im_pos_pointITwoI imaginaryDirectionSign_mul_im_pos_pointNegITwoI (pathThroughChamberPoint_mem_chamberSlitSet _ _ _),
      kv 0 1 2 (pathThroughChamberPoint isRealChamberPoint_pointHalfTwo n1 (arrangementFormsImNeZero_of_sign_mul_im_pos imaginaryDirectionSign_mul_im_pos_pointNegITwoI)) imaginaryDirectionSign_mul_im_pos_pointITwoI imaginaryDirectionSign_mul_im_pos_pointNegITwoI (pathThroughChamberPoint_mem_chamberSlitSet _ _ _),
      pathTurns_eq_zero_of_chamberSignVector_eq_neg_one (by decide) _ (pathThroughChamberPoint_mem_chamberSlitSet _ _ _), pathTurns_eq_floor_arg_sub_of_chamberSignVector_eq_one (by decide) _ (pathThroughChamberPoint_mem_chamberSlitSet _ _ _)]
    simp [chamberDirectionWord, FiveTuple.evalWord, FiveTuple.letterValue, ha, h2, pointITwoI, pointNegITwoI, floor_pi_div_two_div_two_pi, floor_neg_pi_div_two_div_two_pi]
  have r75 : w.evalWord (chamberDirectionWord 7 5) = 1 := by
    refine cmp 7 5 (pathThroughChamberPoint isRealChamberPoint_pointNegOneHalf n1 (arrangementFormsImNeZero_of_sign_mul_im_pos imaginaryDirectionSign_mul_im_pos_pointIMulNegTwoI)) (pathThroughChamberPoint isRealChamberPoint_pointHalfTwo n1 (arrangementFormsImNeZero_of_sign_mul_im_pos imaginaryDirectionSign_mul_im_pos_pointIMulNegTwoI)) imaginaryDirectionSign_mul_im_pos_pointITwoI imaginaryDirectionSign_mul_im_pos_pointIMulNegTwoI
      (pathThroughChamberPoint_mem_chamberSlitSet _ _ _) (pathThroughChamberPoint_mem_chamberSlitSet _ _ _) ?_
    rw [kv 7 1 5 (pathThroughChamberPoint isRealChamberPoint_pointNegOneHalf n1 (arrangementFormsImNeZero_of_sign_mul_im_pos imaginaryDirectionSign_mul_im_pos_pointIMulNegTwoI)) imaginaryDirectionSign_mul_im_pos_pointITwoI imaginaryDirectionSign_mul_im_pos_pointIMulNegTwoI (pathThroughChamberPoint_mem_chamberSlitSet _ _ _),
      kv 0 1 5 (pathThroughChamberPoint isRealChamberPoint_pointHalfTwo n1 (arrangementFormsImNeZero_of_sign_mul_im_pos imaginaryDirectionSign_mul_im_pos_pointIMulNegTwoI)) imaginaryDirectionSign_mul_im_pos_pointITwoI imaginaryDirectionSign_mul_im_pos_pointIMulNegTwoI (pathThroughChamberPoint_mem_chamberSlitSet _ _ _),
      pathTurns_eq_zero_of_chamberSignVector_eq_neg_one (by decide) _ (pathThroughChamberPoint_mem_chamberSlitSet _ _ _), pathTurns_eq_floor_arg_sub_of_chamberSignVector_eq_one (by decide) _ (pathThroughChamberPoint_mem_chamberSlitSet _ _ _)]
    simp [chamberDirectionWord, FiveTuple.evalWord, FiveTuple.letterValue, hb, pointITwoI, pointIMulNegTwoI]
  have r84 : w.evalWord (chamberDirectionWord 8 4) = 1 := by
    refine cmp 8 4 (pathThroughChamberPoint isRealChamberPoint_pointNegHalfZero n1 (arrangementFormsImNeZero_of_sign_mul_im_pos imaginaryDirectionSign_mul_im_pos_pointNegINegTwoI)) (pathThroughChamberPoint isRealChamberPoint_pointHalfTwo n1 (arrangementFormsImNeZero_of_sign_mul_im_pos imaginaryDirectionSign_mul_im_pos_pointNegINegTwoI)) imaginaryDirectionSign_mul_im_pos_pointITwoI imaginaryDirectionSign_mul_im_pos_pointNegINegTwoI
      (pathThroughChamberPoint_mem_chamberSlitSet _ _ _) (pathThroughChamberPoint_mem_chamberSlitSet _ _ _) ?_
    rw [kv 8 1 4 (pathThroughChamberPoint isRealChamberPoint_pointNegHalfZero n1 (arrangementFormsImNeZero_of_sign_mul_im_pos imaginaryDirectionSign_mul_im_pos_pointNegINegTwoI)) imaginaryDirectionSign_mul_im_pos_pointITwoI imaginaryDirectionSign_mul_im_pos_pointNegINegTwoI (pathThroughChamberPoint_mem_chamberSlitSet _ _ _),
      kv 0 1 4 (pathThroughChamberPoint isRealChamberPoint_pointHalfTwo n1 (arrangementFormsImNeZero_of_sign_mul_im_pos imaginaryDirectionSign_mul_im_pos_pointNegINegTwoI)) imaginaryDirectionSign_mul_im_pos_pointITwoI imaginaryDirectionSign_mul_im_pos_pointNegINegTwoI (pathThroughChamberPoint_mem_chamberSlitSet _ _ _),
      pathTurns_eq_zero_of_chamberSignVector_eq_neg_one (by decide) _ (pathThroughChamberPoint_mem_chamberSlitSet _ _ _), pathTurns_eq_floor_arg_sub_of_chamberSignVector_eq_one (by decide) _ (pathThroughChamberPoint_mem_chamberSlitSet _ _ _)]
    simp [chamberDirectionWord, FiveTuple.evalWord, FiveTuple.letterValue, pointITwoI, pointNegINegTwoI, floor_pi_div_two_div_two_pi, floor_neg_pi_div_two_div_two_pi]
  have r93 : w.evalWord (chamberDirectionWord 9 3) = 1 := by
    refine cmp 9 3 (pathThroughChamberPoint isRealChamberPoint_pointNegThreeHalvesZero n1 (arrangementFormsImNeZero_of_sign_mul_im_pos imaginaryDirectionSign_mul_im_pos_pointNegIZero)) (pathThroughChamberPoint isRealChamberPoint_pointHalfTwo n1 (arrangementFormsImNeZero_of_sign_mul_im_pos imaginaryDirectionSign_mul_im_pos_pointNegIZero)) imaginaryDirectionSign_mul_im_pos_pointITwoI imaginaryDirectionSign_mul_im_pos_pointNegIZero
      (pathThroughChamberPoint_mem_chamberSlitSet _ _ _) (pathThroughChamberPoint_mem_chamberSlitSet _ _ _) ?_
    rw [kv 9 1 3 (pathThroughChamberPoint isRealChamberPoint_pointNegThreeHalvesZero n1 (arrangementFormsImNeZero_of_sign_mul_im_pos imaginaryDirectionSign_mul_im_pos_pointNegIZero)) imaginaryDirectionSign_mul_im_pos_pointITwoI imaginaryDirectionSign_mul_im_pos_pointNegIZero (pathThroughChamberPoint_mem_chamberSlitSet _ _ _),
      kv 0 1 3 (pathThroughChamberPoint isRealChamberPoint_pointHalfTwo n1 (arrangementFormsImNeZero_of_sign_mul_im_pos imaginaryDirectionSign_mul_im_pos_pointNegIZero)) imaginaryDirectionSign_mul_im_pos_pointITwoI imaginaryDirectionSign_mul_im_pos_pointNegIZero (pathThroughChamberPoint_mem_chamberSlitSet _ _ _),
      pathTurns_eq_zero_of_chamberSignVector_eq_neg_one (by decide) _ (pathThroughChamberPoint_mem_chamberSlitSet _ _ _), pathTurns_eq_floor_arg_sub_of_chamberSignVector_eq_one (by decide) _ (pathThroughChamberPoint_mem_chamberSlitSet _ _ _)]
    simp [chamberDirectionWord, FiveTuple.evalWord, FiveTuple.letterValue, h3, pointITwoI, pointNegIZero, floor_pi_div_two_div_two_pi, floor_neg_pi_div_two_div_two_pi]
  simp [chamberDirectionWord, FiveTuple.evalWord, FiveTuple.letterValue] at r30 r62 r75 r84 r93
  have wx3 : w.fifth = 1 := r93
  have wa : w.first = 1 := by rw [wx3, one_mul, inv_eq_one] at r30; exact r30
  have wx1 : w.third = 1 := r84
  have wx2 : w.fourth = 1 := by rw [wa, wx1, one_mul, mul_one] at r62; exact r62
  have hbot : ∀ x ∈ w.vertexSubgroup, x = 1 := by
    intro x hx
    have : w.vertexSubgroup ≤ ⊥ := by
      unfold FiveTuple.vertexSubgroup FaceGroupPresentation.vertexSubgroup
      rw [Subgroup.closure_le]
      rintro _ (rfl | rfl | rfl | rfl | rfl) <;> simp [wa, r75, wx1, wx2, wx3]
    exact Subgroup.mem_bot.1 (this hx)
  have hcob : ∀ ⦃p q : ↥genericLocus⦄ (γ : Path p q), (holonomyDivPowTurns K v.third hK).toFun γ = (g p)⁻¹ * g q := by
    intro p q γ
    have h1 : g p * (holonomyDivPowTurns K v.third hK).toFun γ * (g q)⁻¹ = 1 := hbot _ (hw.mem_vertexSubgroup γ)
    exact eq_inv_mul_of_mul_eq (mul_inv_eq_one.1 h1)
  have p0 : ↥genericLocus := ⟨(1, 0), by simp [genericLocus]⟩
  have hn : ∀ q : ↥genericLocus, ∃ m : ℤ, v.third ^ m = (g p0)⁻¹ * g q := fun q => by
    rw [← hcob (PathConnectedSpace.somePath p0 q)]
    exact Subgroup.mem_zpowers_iff.1 (holonomyDivPowTurns_toFun_mem_zpowers K v.third hK _)
  choose n hn using hn
  refine ⟨n, fun p q γ θ hθ => ?_⟩
  have hT : pathTurns (γ.map angleMap.continuous) = angleTurns θ :=
    pathTurns_eq_angleTurns _ θ (fun t => (hθ t).trans (angleMap_eq_phase (γ t)).symm)
  rw [toFun_eq_holonomyDivPowTurns_mul_pow K v.third hK γ, hcob γ, hT]
  have e : (g p)⁻¹ * g q = ((g p0)⁻¹ * g p)⁻¹ * ((g p0)⁻¹ * g q) := by group
  rw [e, ← hn p, ← hn q, ← zpow_neg, ← zpow_add, ← zpow_add]
  congr 1
  ring

instance instFactHolonomyEqWindingPow [Fact HolonomyHasStandardGauge] : Fact HolonomyEqWindingPow := ⟨holonomyEqWindingPow_of_holonomyHasStandardGauge⟩

end FourManifoldQuotient
