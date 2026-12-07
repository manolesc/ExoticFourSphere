import MonopoleEquations.WeightedAnalysis.DiffParallelSection
open scoped Quaternion Topology RealInnerProductSpace ContDiff
open Filter MeasureTheory Set
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath
namespace GaugeRayLimit

section
variable [Fact ScaleFunctionsProperties] [Fact ScaledJetCalculus] [Fact ScaledDerivBoundedCalculus] [Fact WeightProperties] [Fact WeightClassProperties] [Fact FibreAlgebraOperationsContinuousLinear] [Fact FibreAlgebraGaugeGroupProperties]
  [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary] [Fact FieldComponentProperties] [Fact TipParallelSectionProperties] [Fact HolonomyCentraliserProperties]
variable {g : ℂ → GaugeAmbientAlgebra 2 2} {D : CouplingPath} {s : ℝ}

theorem exists_norm_diffParallelSection_sq_le (hD : D.IsAdmissible) (hg : IsSmoothUnitaryGauge originComplement g)
    (hH : IsRapidlyDecaying (fun z => (diskCutoff z * (doubledLengthScale z ^ (1 / 10 : ℝ))⁻¹) • scaledCovariantDeriv (D.path.exponentsAt s) g z))
    (hZ : bifundamentalDoubletFirstRep.gaugeToFibreAlgebra (rayLimit g 0) ∈ D.fibreAlgebraLimitSubspace) {p : ℝ} (hp : p ≤ 0) :
    ∃ C, ∀ z : ℂ, z ≠ 0 → ‖z‖ < 1 / 1024 → ‖diffParallelSection D g (rayLimit g 0) z‖ ^ 2 ≤ C * lengthRhoPowerWeight p z := by
  obtain ⟨K, hK0, hK⟩ := exists_norm_rayLimit_arg_sub_le hg hH hp
  obtain ⟨L, hL0, hL⟩ := exists_norm_gaugeToFibreAlgebra_sub_le_mul_norm_sub
  refine ⟨(L * K) ^ 2, fun z hz hz2 => ?_⟩
  have e : diffParallelSection D g (rayLimit g 0) z = bifundamentalDoubletFirstRep.gaugeToFibreAlgebra (g z) - bifundamentalDoubletFirstRep.gaugeToFibreAlgebra (rayLimit g (Complex.arg z)) := by
    unfold diffParallelSection; rw [fibreAlgebraAngularTransport_gaugeToFibreAlgebra hD s _ _ hZ hz rfl, ← rayLimit_eq_torusExp_conj hg hH]
  have hr : 0 ≤ slowWeight z ^ p := Real.rpow_nonneg (by
    obtain ⟨-, -, hER, -⟩ := (Fact.out : ScaleFunctionsProperties); linarith [(hER z).2.2.1]) _
  have hl : ‖z‖ ^ (1 / 10 : ℝ) ≤ doubledLengthScale z ^ (1 / 10 : ℝ) := by
    rw [doubledLengthScale_eq_of_norm_le hz (by linarith)]
    exact Real.rpow_le_rpow (norm_nonneg _) (by linarith [norm_nonneg z]) (by norm_num)
  have h1 : ‖diffParallelSection D g (rayLimit g 0) z‖ ≤ L * K * slowWeight z ^ p * doubledLengthScale z ^ (1 / 10 : ℝ) := by
    rw [e]
    calc _ ≤ L * ‖g z - rayLimit g (Complex.arg z)‖ := hL _ _ (hg.mem_unitary z hz) (rayLimit_mem_unitary hg hH _)
      _ ≤ L * (K * slowWeight z ^ p * ‖z‖ ^ (1 / 10 : ℝ)) := by
          rw [norm_sub_rev]; exact mul_le_mul_of_nonneg_left (hK z hz hz2.le) hL0
      _ ≤ L * (K * slowWeight z ^ p * doubledLengthScale z ^ (1 / 10 : ℝ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hl (mul_nonneg hK0 hr)) hL0
      _ = L * K * slowWeight z ^ p * doubledLengthScale z ^ (1 / 10 : ℝ) := by ring
  have hb : lengthRhoPowerWeight p z = (doubledLengthScale z ^ (1 / 10 : ℝ)) ^ 2 * (slowWeight z ^ p) ^ 2 := by
    unfold lengthRhoPowerWeight
    rw [mul_comm 2 p, Real.rpow_mul (by
      obtain ⟨-, -, hER, -⟩ := (Fact.out : ScaleFunctionsProperties); linarith [(hER z).2.2.1]), Real.rpow_two]
  calc ‖diffParallelSection D g (rayLimit g 0) z‖ ^ 2 ≤ (L * K * slowWeight z ^ p * doubledLengthScale z ^ (1 / 10 : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ = (L * K) ^ 2 * lengthRhoPowerWeight p z := by rw [hb]; ring

theorem exists_scaledJetNormSq_diffParallelSection_le (hD : D.IsAdmissible) (hg : IsSmoothUnitaryGauge originComplement g)
    (hH : IsRapidlyDecaying (fun z => (diskCutoff z * (doubledLengthScale z ^ (1 / 10 : ℝ))⁻¹) • scaledCovariantDeriv (D.path.exponentsAt s) g z))
    (hZ : bifundamentalDoubletFirstRep.gaugeToFibreAlgebra (rayLimit g 0) ∈ D.fibreAlgebraLimitSubspace) {p : ℝ} (hp : p ≤ 0) (k : ℕ) :
    ∃ C, ∀ z : ℂ, z ≠ 0 → ‖z‖ < 1 / 1024 → scaledJetNormSq k (diffParallelSection D g (rayLimit g 0)) z ≤ C * lengthRhoPowerWeight p z := by
  refine scaledJetNormSq_bound_of_fderiv_eq (δ := 1 / 1024) (by norm_num) (fibreCommutator (bifundamentalDoubletFirstRep.infinitesimalToFibreAlgebra (torusVector (D.path.exponentsAt s))))
    (N1 := fun w => fderivGaugeToFibre (g w) ((scaledCovariantDeriv (D.path.exponentsAt s) g w).1)) (N2 := fun w => fderivGaugeToFibre (g w) ((scaledCovariantDeriv (D.path.exponentsAt s) g w).2))
    (lengthRhoPowerWeight p) (contDiffOn_diffParallelSection hD hZ hg) ((contDiff_fderivGaugeToFibre.comp_contDiffOn hg.contDiffOn).clm_apply (contDiffOn_scaledCovariantDeriv hg.contDiffOn).fst)
    ((contDiff_fderivGaugeToFibre.comp_contDiffOn hg.contDiffOn).clm_apply (contDiffOn_scaledCovariantDeriv hg.contDiffOn).snd) isScaledDerivBounded_neg_im_div_norm isScaledDerivBounded_re_div_norm
    (fun w hw hw2 => lengthScale_smul_fderiv_diffParallelSection_zero hD hZ hg hw hw2) (fun w hw hw2 => lengthScale_smul_fderiv_diffParallelSection_one hD hZ hg hw hw2) (exists_norm_diffParallelSection_sq_le hD hg hH hZ hp)
    (fun k => ?_) k
  obtain ⟨M, hM⟩ := exists_scaledJetNormSq_fderivGaugeToFibre_comp_le hg hH k
  obtain ⟨B, hB⟩ := exists_scaledJetNormSq_scaledCovariantDeriv_fst_snd_le hg hH p k
  set S := {w : ℂ | w ≠ 0 ∧ ‖w‖ < 1 / 1024} with hSdef
  have hS : S ⊆ originComplement := fun w hw => hw.1
  have hM' : ∀ z ∈ S, scaledJetNormSq k (fun w => fderivGaugeToFibre (g w)) z ≤ M := fun z hz => hM z hz.1 (by linarith [hz.2])
  obtain ⟨C1, hC1⟩ := scaledJetNormSq_bilinear_le_of_bounds k (ContinuousLinearMap.id ℝ (GaugeAmbientAlgebra 2 2 →L[ℝ] ModelFibreAlgebra)) (contDiff_fderivGaugeToFibre.comp_contDiffOn hg.contDiffOn)
    (contDiffOn_scaledCovariantDeriv hg.contDiffOn).fst hS hM' (lengthRhoPowerWeight p) (fun z hz => (hB z hz.1 (by linarith [hz.2])).1)
  obtain ⟨C2, hC2⟩ := scaledJetNormSq_bilinear_le_of_bounds k (ContinuousLinearMap.id ℝ (GaugeAmbientAlgebra 2 2 →L[ℝ] ModelFibreAlgebra)) (contDiff_fderivGaugeToFibre.comp_contDiffOn hg.contDiffOn)
    (contDiffOn_scaledCovariantDeriv hg.contDiffOn).snd hS hM' (lengthRhoPowerWeight p) (fun z hz => (hB z hz.1 (by linarith [hz.2])).2)
  refine ⟨|C1 * M * B| + |C2 * M * B|, fun z hz hz2 => ?_⟩
  have hzS : z ∈ S := ⟨hz, hz2⟩
  have h1 : scaledJetNormSq k (fun w => fderivGaugeToFibre (g w) ((scaledCovariantDeriv (D.path.exponentsAt s) g w).1)) z ≤ C1 * (M * (B * lengthRhoPowerWeight p z)) := hC1 z hzS
  have h2 : scaledJetNormSq k (fun w => fderivGaugeToFibre (g w) ((scaledCovariantDeriv (D.path.exponentsAt s) g w).2)) z ≤ C2 * (M * (B * lengthRhoPowerWeight p z)) := hC2 z hzS
  have hb := lengthRhoPowerWeight_nonneg p z
  have a1 : C1 * M * B * lengthRhoPowerWeight p z ≤ |C1 * M * B| * lengthRhoPowerWeight p z := mul_le_mul_of_nonneg_right (le_abs_self _) hb
  have a2 : C2 * M * B * lengthRhoPowerWeight p z ≤ |C2 * M * B| * lengthRhoPowerWeight p z := mul_le_mul_of_nonneg_right (le_abs_self _) hb
  have c1 : 0 ≤ |C1 * M * B| * lengthRhoPowerWeight p z := mul_nonneg (abs_nonneg _) hb
  have c2 : 0 ≤ |C2 * M * B| * lengthRhoPowerWeight p z := mul_nonneg (abs_nonneg _) hb
  have q1 : C1 * (M * (B * lengthRhoPowerWeight p z)) = C1 * M * B * lengthRhoPowerWeight p z := by ring
  have q2 : C2 * (M * (B * lengthRhoPowerWeight p z)) = C2 * M * B * lengthRhoPowerWeight p z := by ring
  constructor
  · rw [add_mul]; linarith
  · rw [add_mul]; linarith
end
end GaugeRayLimit
end MonopoleEquations
