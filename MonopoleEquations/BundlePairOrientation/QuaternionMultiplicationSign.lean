import MonopoleEquations.BundlePairOrientation.QuaternionLeftRightMultiplication
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
noncomputable section
namespace MonopoleEquations
namespace QuaternionMultiplicationSign

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X}

def quaternionLeftMulFamily (u : 𝒜.LocalFamily ℍ) : 𝒜.LocalFamily (ℍ →L[ℝ] ℍ) := fun a x => ContinuousLinearMap.mul ℝ ℍ (u a x)

theorem exists_unit_eq_conj_of_mem_overlap {κ : TransitionCocycle 𝒜 ℍ} (hκ : κ.IsUnitConjugation) {a b : Fin 𝒜.numCharts} {x : RealFourSpace} (hx : x ∈ 𝒜.overlap a b) :
    ∃ p : ℍ, p * star p = 1 ∧ star p * p = 1 ∧ ∀ y, κ a b x y = p * y * star p := by
  obtain ⟨p, hp, h⟩ := hκ.2 a b x hx
  exact ⟨p, mul_star_eq_one_of_norm_eq_one hp, star_mul_eq_one_of_norm_eq_one hp, h⟩

theorem isBundleIsomorphism_leftMulFamily_of_isUnitSection {κ : TransitionCocycle 𝒜 ℍ} (hκ : κ.IsUnitConjugation) {g : 𝒜.LocalFamily ℍ} (hg : κ.IsUnitSection g) :
    κ.IsBundleIsomorphism κ (quaternionLeftMulFamily g) := by
  refine ⟨⟨fun a => ?_, fun a b x hx => ?_⟩, fun a x hx => mulLeft_isInvertible_of_norm_eq_one (hg.2 a x hx)⟩
  · exact (ContinuousLinearMap.mul ℝ ℍ).contDiff.comp_contDiffOn (hg.1.1 a)
  · obtain ⟨p, h1, h2, hp⟩ := exists_unit_eq_conj_of_mem_overlap hκ hx
    have hs := hg.1.2 a b x hx
    rw [hp] at hs
    ext1 y
    simp only [quaternionLeftMulFamily, ContinuousLinearMap.comp_apply, mulLeft_apply, hp, hs]
    simp only [mul_assoc]; rw [← mul_assoc (star p) p, h2, one_mul]

theorem mulRight_one_add_isInvertible_of_re_eq_zero {w : ℍ} (hw : w.re = 0) : (mulRight (1 + w)).IsInvertible := by
  have hne : (1 + w) ≠ 0 := by
    intro h; have := congrArg (fun q : ℍ => q.re) h; simp [hw] at this
  exact ⟨ContinuousLinearEquiv.equivOfInverse (mulRight (1 + w)) (mulRight (1 + w)⁻¹)
    (fun y => by simp [mul_assoc, mul_inv_cancel₀ hne])
    (fun y => by simp [mul_assoc, inv_mul_cancel₀ hne]), rfl⟩

theorem isBundleIsomorphism_mulRight_of_isImaginarySection {κ : TransitionCocycle 𝒜 ℍ} (hκ : κ.IsUnitConjugation) {w : 𝒜.LocalFamily ℍ} (hw : κ.IsImaginarySection w) :
    κ.IsBundleIsomorphism κ (fun a x => mulRight (1 + w a x)) := by
  refine ⟨⟨fun a => ?_, fun a b x hx => ?_⟩, fun a x hx => mulRight_one_add_isInvertible_of_re_eq_zero (hw.2 a x hx)⟩
  · exact (ContinuousLinearMap.mul ℝ ℍ).flip.contDiff.comp_contDiffOn
      (contDiffOn_const.add (hw.1.1 a))
  · obtain ⟨p, h1, h2, hp⟩ := exists_unit_eq_conj_of_mem_overlap hκ hx
    have hs := hw.1.2 a b x hx
    rw [hp] at hs
    ext1 y
    simp only [ContinuousLinearMap.comp_apply, mulRight_apply, hp, hs]
    simp only [mul_add, add_mul, mul_one, mul_assoc]; rw [← mul_assoc (star p) p, h2, one_mul]

theorem norm_transition_eq_of_isImaginarySection {κ : TransitionCocycle 𝒜 ℍ} (hκ : κ.IsUnitConjugation) {w : 𝒜.LocalFamily ℍ} (hw : κ.IsImaginarySection w) {a b : Fin 𝒜.numCharts}
    {x : RealFourSpace} (hx : x ∈ 𝒜.overlap a b) : ‖w b (𝒜.transition a b x)‖ = ‖w a x‖ := by
  rw [hw.1.2 a b x hx, hκ.1.norm_apply_eq a b x hx]

theorem isUnitSection_neg_one {κ : TransitionCocycle 𝒜 ℍ} (hκ : κ.IsUnitConjugation) : κ.IsUnitSection (fun _ _ => -1) := by
  refine ⟨⟨fun a => contDiffOn_const, fun a b x hx => ?_⟩, fun a x hx => by simp⟩
  obtain ⟨p, h1, h2, hp⟩ := exists_unit_eq_conj_of_mem_overlap hκ hx
  show (-1 : ℍ) = κ a b x (-1)
  rw [hp, mul_neg_one, neg_mul, h1]
end

section
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X} {r s : ℕ}
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {P : QuaternionicRepresentation r s V} {B : LiftedPrincipalBundle P 𝒜}

theorem codiffSelfDualSign_leftMulFamily_eq_one [Fact CodiffSelfDualFunctorial] [Fact CodiffSelfDualSignProperties] [Fact UnitSectionSquaresTrivialOffZeros] [Fact BundlePairAxioms] [Fact LocalComplexStructureSignOne]
    (M : CompatibleMetric B) (hP : P.IsQuaternionicUnitary) (k : ℕ) {κ : TransitionCocycle 𝒜 ℍ} (hκ : κ.IsUnitConjugation) {g : 𝒜.LocalFamily ℍ}
    (hg : κ.IsUnitSection g) : M.codiffSelfDualSign κ k (quaternionLeftMulFamily g) = 1 := by
  have hDF := (Fact.out : CodiffSelfDualFunctorial) X 𝒜 r s V P B M hP ℍ ℍ κ κ hκ.1 hκ.1
  have gL : IsUnitalAlgebraHom (oneFormMap (W := ℍ) (W₁ := ℍ)) :=
    ⟨fun c L L' => (hDF.2.2.1.2.2 c L L').1, hDF.2.2.1.1, fun L L' => (hDF.2.1 ℍ L L').1⟩
  have gR : IsUnitalAlgebraHom (scalarSelfDualMap (W := ℍ) (W₁ := ℍ)) :=
    ⟨fun c L L' => (hDF.2.2.1.2.2 c L L').2, hDF.2.2.1.2.1, fun L L' => (hDF.2.1 ℍ L L').2⟩
  obtain ⟨w, h, m, K, hw, hh, hm, hK, hg', hΩo, hKΩ, hUO, hout⟩ :=
    (Fact.out : UnitSectionSquaresTrivialOffZeros) X 𝒜 κ κ g hκ hκ hg
  have hDC := ((Fact.out : CodiffSelfDualSignProperties) X 𝒜 r s V P B M hP k ℍ κ hκ.1).2.1 (M.codiffSelfDualSign κ k) (Or.inl rfl)
  have mulf : ∀ {L L₁ : 𝒜.LocalFamily (ℍ →L[ℝ] ℍ)}, κ.IsBundleIsomorphism κ L → κ.IsBundleIsomorphism κ L₁ →
      κ.IsBundleIsomorphism κ (fun a x => L a x * L₁ a x) ∧
        M.codiffSelfDualSign κ k (fun a x => L a x * L₁ a x) = M.codiffSelfDualSign κ k L * M.codiffSelfDualSign κ k L₁ :=
    fun hL hL₁ => (hDC.2.2 _ hL).2.2 _ hL₁
  have pm : ∀ {L}, κ.IsBundleIsomorphism κ L → M.codiffSelfDualSign κ k L * M.codiffSelfDualSign κ k L = 1 := by
    intro L hL; rcases (hDC.2.2 L hL).1 with e | e <;> rw [e] <;> norm_num
  have iG := isBundleIsomorphism_leftMulFamily_of_isUnitSection hκ hg
  have iH := isBundleIsomorphism_leftMulFamily_of_isUnitSection hκ hh
  have iM := isBundleIsomorphism_leftMulFamily_of_isUnitSection hκ hm
  have e1 := mulf iG iH
  have e2 := mulf e1.1 iH
  have e3 := mulf e2.1 iM
  have e4 := mulf e3.1 iM
  have heq : quaternionLeftMulFamily (fun a x => g a x * (h a x * h a x) * (m a x * m a x)) =
      fun a x => quaternionLeftMulFamily g a x * quaternionLeftMulFamily h a x * quaternionLeftMulFamily h a x * quaternionLeftMulFamily m a x * quaternionLeftMulFamily m a x := by
    funext a x; simp only [quaternionLeftMulFamily, mulLeft_mul, mul_assoc]
  have key : M.codiffSelfDualSign κ k (quaternionLeftMulFamily fun a x => g a x * (h a x * h a x) * (m a x * m a x)) = 1 := by
    have hC := (((Fact.out : BundlePairAxioms) X 𝒜 r s V P B M hP).2.2.1 ℍ κ hκ.1).1
    have iW := isBundleIsomorphism_mulRight_of_isImaginarySection hκ hw
    have hI := (hDF.1 _ iW).1
    have hL := (hDF.1 _ (isBundleIsomorphism_leftMulFamily_of_isUnitSection hκ hg')).1
    have hUO' : ∀ a, ∀ x ∈ 𝒜.chartTargetOver {p | w (𝒜.chartIndex p) (𝒜.chart (𝒜.chartIndex p) p) ≠ 0} a,
        x ∈ 𝒜.chartTarget a ∧ w a x ≠ 0 := fun a x hx => by rw [hUO a] at hx; exact hx
    have hJ : (B.codiffSelfDualPair κ).IsLocalComplexStructure {p | w (𝒜.chartIndex p) (𝒜.chart (𝒜.chartIndex p) p) ≠ 0} 1 1
        (fun a x => oneFormMap (mulRight (‖w a x‖⁻¹ • w a x))) (fun a x => scalarSelfDualMap (mulRight (‖w a x‖⁻¹ • w a x))) := by
      refine ⟨hΩo, ⟨mul_one _, mul_one _⟩, ⟨fun a b x hx => ?_, fun a b x hx => ?_⟩,
        fun i => ?_, fun a => ?_, fun a b x hx => ?_, fun a x hx => ?_, fun a x hx i => ?_⟩
      · ext1 v; simp
      · ext1 v; simp
      · ext1 v; simp
      · rw [hUO a]
        have hw' : ContDiffOn ℝ ∞ (w a) {x ∈ 𝒜.chartTarget a | w a x ≠ 0} := (hw.1.1 a).mono fun x hx => hx.1
        have hu : ContDiffOn ℝ ∞ (fun x => ‖w a x‖⁻¹ • w a x) {x ∈ 𝒜.chartTarget a | w a x ≠ 0} :=
          ((hw'.norm ℝ fun x hx => hx.2).inv fun x hx => norm_ne_zero_iff.2 hx.2).smul hw'
        have hr := (ContinuousLinearMap.mul ℝ ℍ).flip.contDiff.comp_contDiffOn hu
        exact ⟨gL.toContinuousLinearMap.contDiff.comp_contDiffOn hr, gR.toContinuousLinearMap.contDiff.comp_contDiffOn hr⟩
      · have hn := norm_transition_eq_of_isImaginarySection hκ hw hx.1
        have c1 := hI.isBundleMap_source.comp_transition_eq a b x hx.1
        have c2 := hI.isBundleMap_target.comp_transition_eq a b x hx.1
        rw [gL.map_mulRight_inv_norm_smul, gL.map_mulRight_inv_norm_smul, gR.map_mulRight_inv_norm_smul, gR.map_mulRight_inv_norm_smul, hn]
        refine ⟨?_, ?_⟩
        · rw [smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub, one_mul, mul_one]
          exact congrArg _ (congrArg (· - _) c1)
        · rw [smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub, one_mul, mul_one]
          exact congrArg _ (congrArg (· - _) c2)
      · obtain ⟨hxU, hne⟩ := hUO' a x hx
        have hre := hw.2 a x hxU
        exact ⟨gL.map_mulRight_inv_norm_smul_mul_self hre hne, mul_one _, one_mul _, gR.map_mulRight_inv_norm_smul_mul_self hre hne, mul_one _, one_mul _⟩
      · have c := hI.comp_symbol_eq_symbol_comp a x (hUO' a x hx).1 i
        rw [gL.map_mulRight_inv_norm_smul, gR.map_mulRight_inv_norm_smul, ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul,
          ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub, c]
        rfl
    exact (Fact.out : LocalComplexStructureSignOne) X 𝒜 M.frameGeometry (CotangentTensor ℍ) (OrthogonalSum ℍ (SelfDualTensor ℍ)) (B.codiffSelfDualPair κ) hC
      {p | w (𝒜.chartIndex p) (𝒜.chart (𝒜.chartIndex p) p) ≠ 0} K 1 1 _ _ _ _ k hJ hL hK hKΩ
      (fun a x hx => ⟨by simp, by simp, by simp, by simp, fun hn => by
        have e : quaternionLeftMulFamily (fun a x => g a x * (h a x * h a x) * (m a x * m a x)) a x = 1 := by
          simp only [quaternionLeftMulFamily]; rw [hout a x hx hn, mulLeft_one]
        simp only [e, gL.map_one, gR.map_one]; exact ⟨trivial, trivial⟩⟩)
      (fun a x hx => ⟨gL.map_mulLeft_mul_map_mulRight_comm _ _, gR.map_mulLeft_mul_map_mulRight_comm _ _⟩)
  rw [heq, e4.2, e3.2, e2.2, e1.2] at key
  have pH := pm iH
  have pM := pm iM
  calc M.codiffSelfDualSign κ k (quaternionLeftMulFamily g) = M.codiffSelfDualSign κ k (quaternionLeftMulFamily g) * (M.codiffSelfDualSign κ k (quaternionLeftMulFamily h) * M.codiffSelfDualSign κ k (quaternionLeftMulFamily h)) *
        (M.codiffSelfDualSign κ k (quaternionLeftMulFamily m) * M.codiffSelfDualSign κ k (quaternionLeftMulFamily m)) := by rw [pH, pM]; ring
    _ = 1 := by rw [← key]; ring
end

end QuaternionMultiplicationSign

open QuaternionMultiplicationSign in
theorem quaternionLeftMulSign_eq_one [Fact CodiffSelfDualFunctorial] [Fact CodiffSelfDualSignProperties] [Fact UnitSectionSquaresTrivialOffZeros] [Fact BundlePairAxioms] [Fact LocalComplexStructureSignOne] :
    QuaternionLeftMulSignEqOne := by
  intro X _ _ _ _ _ _ _ 𝒜 r s V _ _ _ P B M hP k κ hκ
  refine ⟨?_, fun g hg => ⟨isBundleIsomorphism_leftMulFamily_of_isUnitSection hκ hg, codiffSelfDualSign_leftMulFamily_eq_one M hP k hκ hg⟩⟩
  have hDC := ((Fact.out : CodiffSelfDualSignProperties) X 𝒜 r s V P B M hP k ℍ κ hκ.1).2.1 (M.codiffSelfDualSign κ k) (Or.inl rfl)
  have h1 := codiffSelfDualSign_leftMulFamily_eq_one M hP k hκ (isUnitSection_neg_one hκ)
  have he : quaternionLeftMulFamily (𝒜 := 𝒜) (fun _ _ => -1) = fun _ _ => -1 := by
    funext a x; exact mulLeft_neg_one
  rw [he, hDC.2.1] at h1
  by_contra hev
  rw [if_neg hev] at h1
  norm_num at h1

instance instFactQuaternionLeftMulSignEqOne
    [Fact CodiffSelfDualFunctorial] [Fact CodiffSelfDualSignProperties] [Fact UnitSectionSquaresTrivialOffZeros] [Fact BundlePairAxioms] [Fact LocalComplexStructureSignOne] : Fact QuaternionLeftMulSignEqOne :=
  ⟨quaternionLeftMulSign_eq_one⟩

end MonopoleEquations
