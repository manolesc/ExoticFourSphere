import MonopoleEquations.BubblingCompactness.SpinorFieldWeightCalculus
open scoped ContDiff Topology RealInnerProductSpace
open Set
noncomputable section
namespace MonopoleEquations
namespace SpinorFieldWeight

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (P : QuaternionicRepresentation r s V) (τ : GaugeFactor r s → ℝ)

theorem hasWeight_structureCoeff (i j k : Fin 4) :
    (LocalConfiguration.smoothFamily P τ).HasWeight (fun _ => (0 : Connection ℝ)) (fun D => D.1.frame.structureCoeff i j k) 1 1 where
  contDiffOn_connection := fun _ => contDiffOn_const
  contDiffOn_section := fun D => contDiffOn_structureCoeff D.2.frame_isSmoothOn i j k
  norm_iteratedCovariantDeriv_le := fun m => ⟨1, fun D x _ t hJ I hI => by
    rw [one_mul, show 1 + m = I.length + 1 by omega]
    exact hJ.1.structureCoeff_jetLe i j k I (by omega)⟩

theorem hasWeight_connectionCoeff [Fact HasWeightLinearityRules] (i j k : Fin 4) :
    (LocalConfiguration.smoothFamily P τ).HasWeight (fun _ => (0 : Connection ℝ)) (fun D => D.1.frame.connectionCoeff i j k) 1 1 :=
  hasWeight_congr (hasWeight_smul (1 / 2) (hasWeight_sub (hasWeight_sub (hasWeight_structureCoeff P τ i j k) (hasWeight_structureCoeff P τ i k j)) (hasWeight_structureCoeff P τ j k i)))
    (by intro n x _; simp only [Frame.connectionCoeff, smul_eq_mul]; ring)

theorem hasWeight_fieldStrength (i j : Fin 4) :
    (LocalConfiguration.smoothFamily P τ).HasWeight (fun D => adjointConnection D.1.potential) (fun D => D.1.fieldStrengthComponent i j) 2 2 where
  contDiffOn_connection := fun D => contDiffOn_adjointConnection D.2.potential_contDiffOn
  contDiffOn_section := fun D => contDiffOn_fieldStrength_apply D.2.frame_isSmoothOn D.2.potential_contDiffOn i j
  norm_iteratedCovariantDeriv_le := fun m => ⟨1, fun D x _ t hJ I hI => by
    rw [one_mul, show 2 + m = I.length + 2 by omega]
    exact hJ.2.fieldStrength_jetLe i j I (by omega)⟩

theorem hasWeight_spinor : (LocalConfiguration.smoothFamily P τ).HasWeight (fun D => P.gaugeConnection D.1.potential) (fun D => D.1.spinor) 1 1 where
  contDiffOn_connection := fun D => contDiffOn_gaugeConnection_of_contDiffOn P D.2.potential_contDiffOn
  contDiffOn_section := fun D => D.2.spinor_contDiffOn
  norm_iteratedCovariantDeriv_le := fun m => ⟨1, fun D x _ t hJ I hI => by
    rw [one_mul, show 1 + m = I.length + 1 by omega]
    exact hJ.2.spinor_jetLe I (by omega)⟩

theorem curvature_eq_fieldStrength (hL : P.BracketIdentities) : ∀ D : LocalConfiguration r s V, D.IsSmooth → ∀ x ∈ D.domain, ∀ i j,
    curvature D.frame (P.gaugeConnection D.potential) x i j = P.infinitesimalAction (D.fieldStrengthComponent i j x) ∧
    curvature D.frame (adjointConnection D.potential) x i j = InfinitesimalGaugeAlgebra.bracket (D.fieldStrengthComponent i j x) :=
  fun _ hD _ hx i j => ⟨curvature_gaugeConnection P hL hD.frame_isSmoothOn hD.potential_contDiffOn hx i j, curvature_adjointConnection hL.bracket_bracket hD.frame_isSmoothOn hD.potential_contDiffOn hx i j⟩

def scaledPolarizedMomentMap (a : Fin 3) : V →L[ℝ] V →L[ℝ] InfinitesimalGaugeAlgebra r s :=
  (ContinuousLinearMap.compL ℝ V (InfinitesimalGaugeAlgebra r s) (InfinitesimalGaugeAlgebra r s) (InfinitesimalGaugeAlgebra.couplingScale τ)) ∘L P.polarizedMomentMap a

theorem scaledPolarizedMomentMap_apply (a : Fin 3) (u v : V) : scaledPolarizedMomentMap P τ a u v = P.scaledMomentMap τ u v a := by
  simp [scaledPolarizedMomentMap, QuaternionicRepresentation.scaledMomentMap]

theorem curvatureResidual_eq (D : LocalConfiguration r s V) (a : Fin 3) (x : RealFourSpace) :
    D.curvatureResidual P τ a x = selfDualFieldStrength D.frame D.potential x a - scaledPolarizedMomentMap P τ a (D.spinor x) (D.spinor x) := by
  simp [LocalConfiguration.curvatureResidual, QuaternionicRepresentation.curvatureResidual, scaledPolarizedMomentMap_apply]

theorem hasWeight_curvatureResidual (a : Fin 3) :
    (LocalConfiguration.smoothFamily P τ).HasWeight (fun D => adjointConnection D.1.potential) (fun D => D.1.curvatureResidual P τ a) 2 1 where
  contDiffOn_connection := fun D => contDiffOn_adjointConnection D.2.potential_contDiffOn
  contDiffOn_section := fun D => by
    have h1 : ContDiffOn ℝ ∞ (fun x => selfDualFieldStrength D.1.frame D.1.potential x a) D.1.domain :=
      (piLpProj (InfinitesimalGaugeAlgebra r s) a ∘L selfDualComponents (InfinitesimalGaugeAlgebra r s)).contDiff.comp_contDiffOn (contDiffOn_fieldStrength D.2.frame_isSmoothOn D.2.potential_contDiffOn)
    have h2 := ((scaledPolarizedMomentMap P τ a).contDiff.comp_contDiffOn D.2.spinor_contDiffOn).clm_apply D.2.spinor_contDiffOn
    have h3 := h1.sub h2
    exact h3.congr fun x _ => curvatureResidual_eq P τ D.1 a x
  norm_iteratedCovariantDeriv_le := fun m => ⟨1, fun D x _ t hJ I hI => by
    rw [one_mul, show 2 + m = I.length + 2 by omega]
    exact hJ.1.curvatureResidual_jetLe a I (by omega)⟩

theorem hasWeight_selfDualFieldStrength [Fact HasWeightLinearityRules] [Fact HasWeightBilinearRule] (hL : P.BracketIdentities) (a : Fin 3) :
    (LocalConfiguration.smoothFamily P τ).HasWeight (fun D => adjointConnection D.1.potential) (fun D x => selfDualFieldStrength D.1.frame D.1.potential x a) 2 1 := by
  have hT : (LocalConfiguration.smoothFamily P τ).HasWeight (fun D => adjointConnection D.1.potential)
      (fun D x => scaledPolarizedMomentMap P τ a (D.1.spinor x) (D.1.spinor x)) (1 + 1) 1 :=
    hasWeight_bilinear (scaledPolarizedMomentMap P τ a) (fun D => contDiffOn_adjointConnection D.2.potential_contDiffOn)
      (by
        intro n x i u v
        have := hL.bracket_scaledMomentMap τ (n.1.potential x i) u v a
        simpa [scaledPolarizedMomentMap_apply, adjointConnection, QuaternionicRepresentation.gaugeConnection] using this)
      (hasWeight_spinor P τ) (hasWeight_spinor P τ)
  exact hasWeight_congr (hasWeight_add (hasWeight_curvatureResidual P τ a) hT) (by intro n x _; simp [curvatureResidual_eq])

end SpinorFieldWeight
end MonopoleEquations
