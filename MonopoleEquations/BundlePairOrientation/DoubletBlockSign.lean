import MonopoleEquations.BundlePairOrientation.IdempotentBlockUnitary
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
noncomputable section
namespace MonopoleEquations
namespace IdempotentBlockMap

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def quaternionSingleCLM (j : Fin r) : ℍ →L[ℝ] InfinitesimalGaugeAlgebra r s :=
  InfinitesimalGaugeAlgebra.ofGaugeAlgebra ∘L ContinuousLinearMap.inl ℝ (Fin r → ℍ) (Fin s → ℂ) ∘L
    ContinuousLinearMap.single ℝ (fun _ : Fin r => ℍ) j

theorem singleCLM_apply (j : Fin r) (v : ℍ) : quaternionSingleCLM (s := s) j v = InfinitesimalGaugeAlgebra.single j v := rfl

theorem mulSingle_mul (i : Fin r) (u v : ℍ) : (GaugeAmbientAlgebra.mulSingle i (u * v) : GaugeAmbientAlgebra r s) = GaugeAmbientAlgebra.mulSingle i u * GaugeAmbientAlgebra.mulSingle i v := by
  simp [GaugeAmbientAlgebra.mulSingle, Pi.mulSingle_mul]

theorem mulSingle_one (i : Fin r) : (GaugeAmbientAlgebra.mulSingle i 1 : GaugeAmbientAlgebra r s) = 1 := by
  simp [GaugeAmbientAlgebra.mulSingle, Prod.ext_iff]

theorem infinitesimalAction_adjointAction_mul_eq {P : QuaternionicRepresentation r s V} (hP : P.IsQuaternionicUnitary) (π : V →L[ℝ] V) (hq : ∀ a, π * P.quaternionMul a = P.quaternionMul a * π)
    (hact : ∀ g, π * P.groupAction g = P.groupAction g * π) {G : GaugeAmbientAlgebra r s} (hG : G ∈ unitary (GaugeAmbientAlgebra r s)) (t : ℍ)
    (η : InfinitesimalGaugeAlgebra r s) :
    P.infinitesimalAction (InfinitesimalGaugeAlgebra.adjointAction G η) * π * (P.quaternionMul t * P.groupAction G) = (P.quaternionMul t * P.groupAction G) * (P.infinitesimalAction η * π) := by
  calc P.infinitesimalAction (InfinitesimalGaugeAlgebra.adjointAction G η) * π * (P.quaternionMul t * P.groupAction G)
      = P.infinitesimalAction (InfinitesimalGaugeAlgebra.adjointAction G η) * (π * P.quaternionMul t) * P.groupAction G := by simp only [mul_assoc]
    _ = (P.infinitesimalAction (InfinitesimalGaugeAlgebra.adjointAction G η) * P.quaternionMul t) * (π * P.groupAction G) := by rw [hq]; simp only [mul_assoc]
    _ = P.quaternionMul t * (P.infinitesimalAction (InfinitesimalGaugeAlgebra.adjointAction G η) * P.groupAction G) * π := by rw [hP.infinitesimalAction_mul_quaternionMul_comm, hact]; simp only [mul_assoc]
    _ = (P.quaternionMul t * P.groupAction G) * (P.infinitesimalAction η * π) := by rw [← hP.groupAction_mul_infinitesimalAction hG]; simp only [mul_assoc]

end IdempotentBlockMap

open IdempotentBlockMap

theorem doubletBlockSignEqOne_holds [Fact BundlePairAxioms] [Fact LocalComplexStructureSignOne] [Fact OrientationSignHomomorphism] [Fact UnitSectionSquaresTrivialOffZeros] : DoubletBlockSignEqOne := by
  intro X _ _ _ _ _ _ _ 𝒜 r s V _ _ _ P B M hP k i j π p hij hd hp
  have h := (Fact.out : BundlePairAxioms) X 𝒜 r s V P B M hP
  have hC := h.1
  have rhoπ : ∀ ξ, π * P.infinitesimalAction ξ = P.infinitesimalAction ξ * π := UnitChargeBlockCriterion.commute_infinitesimalAction_of_commute_groupAction P hP π hd.commute_groupAction
  let Fu : ℍ → V →L[ℝ] V := fun u => P.groupAction (GaugeAmbientAlgebra.mulSingle i u) * π + (1 - π)
  have Fmul : ∀ u v, Fu (u * v) = Fu u * Fu v := by
    intro u v; simp only [Fu]; rw [mul_proj_add_compl_mul _ _ _ hd.idempotent (hd.commute_groupAction _), ← hP.groupAction_mul, mulSingle_mul]
  have isoF : ∀ q : 𝒜.LocalFamily ℍ, (B.quaternionConjugationCocycle i).IsUnitSection q →
      B.spinorPair.IsIso B.spinorPair (fun a x => Fu (q a x)) (fun a x => Fu (q a x)) := fun q hq =>
    isIso_groupAction_mul_add_one_sub hP B M π hd.idempotent hd.commute_quaternionMul hd.commute_groupAction _ (h.2.2.2.2.2.2 i q hq)
  refine ⟨isoF p hp, ?_⟩
  obtain ⟨w, hh, m, K, hw, hhu, hmu, hK, hqu, hΩo, hKΩ, hUO, hout⟩ :=
    (Fact.out : UnitSectionSquaresTrivialOffZeros) X 𝒜 (B.quaternionConjugationCocycle i) (B.quaternionConjugationCocycle j) p (h.2.2.2.1 i).1 (h.2.2.2.1 j).1 hp
  have alg := ((Fact.out : OrientationSignHomomorphism) X 𝒜 M.frameGeometry V V B.spinorPair hC k).2.2
  have hFh := isoF hh hhu
  have hFm := isoF m hmu
  have hFp := isoF p hp
  obtain ⟨hsh, -, hmh⟩ := alg _ _ hFh
  obtain ⟨hsm, -, hmm⟩ := alg _ _ hFm
  obtain ⟨-, -, hmp⟩ := alg _ _ hFp
  obtain ⟨hLh, eLh⟩ := hmh _ _ hFh
  obtain ⟨hLm, eLm⟩ := hmm _ _ hFm
  obtain ⟨hLph, eLph⟩ := hmp _ _ hLh
  obtain ⟨-, -, hmph⟩ := alg _ _ hLph
  obtain ⟨-, eL⟩ := hmph _ _ hLm
  have sq1 : ∀ z : ℤ, (z = 1 ∨ z = -1) → z * z = 1 := by
    rintro z (rfl | rfl) <;> norm_num
  set q : 𝒜.LocalFamily ℍ := fun a x => p a x * (hh a x * hh a x) * (m a x * m a x) with hqdef
  have eq : (fun a x => Fu (q a x)) = fun a x =>
      (Fu (p a x) * (Fu (hh a x) * Fu (hh a x))) * (Fu (m a x) * Fu (m a x)) := by
    funext a x; simp only [q, Fmul]
  have hsign : B.spinorPair.orientationSignOfFamilies M.frameGeometry k (fun a x => Fu (q a x)) (fun a x => Fu (q a x)) =
      B.spinorPair.orientationSignOfFamilies M.frameGeometry k (fun a x => Fu (p a x)) (fun a x => Fu (p a x)) := by
    rw [eq, eL, eLph, eLh, eLm, sq1 _ hsh, sq1 _ hsm, mul_one, mul_one]
  show B.spinorPair.orientationSignOfFamilies M.frameGeometry k (fun a x => Fu (p a x)) (fun a x => Fu (p a x)) = 1
  rw [← hsign]
  have hgq := h.2.2.2.2.2.2 i q hqu
  have hUOm : ∀ a x, x ∈ 𝒜.chartTargetOver {p | w (𝒜.chartIndex p) (𝒜.chart (𝒜.chartIndex p) p) ≠ 0} a → x ∈ 𝒜.chartTarget a ∧ w a x ≠ 0 :=
    fun a x hx => by rw [hUO a] at hx; exact hx
  have hwre : ∀ a, ∀ x ∈ 𝒜.chartTarget a, (‖w a x‖⁻¹ • w a x).re = 0 := by
    intro a x hx; simp [hw.2 a x hx]
  have hwn : ∀ a x, w a x ≠ 0 → ‖‖w a x‖⁻¹ • w a x‖ = 1 := by
    intro a x h0
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr h0)]
  have hπc := comm_positiveAction_and_negativeAction P π hd.commute_quaternionMul hd.commute_groupAction
  let J : 𝒜.LocalFamily (V →L[ℝ] V) := fun a x => P.infinitesimalAction (InfinitesimalGaugeAlgebra.single j (‖w a x‖⁻¹ • w a x)) * π
  refine (Fact.out : LocalComplexStructureSignOne) X 𝒜 M.frameGeometry V V B.spinorPair hC _ K π π J J _ _ k ?_ (isoF q hqu) hK hKΩ ?_ ?_
  · refine ⟨hΩo, ⟨hd.idempotent, hd.idempotent⟩,
      ⟨fun a b x _ => ((hπc _).1).symm, fun a b x _ => ((hπc _).2).symm⟩,
      fun i => hd.commute_quaternionMul _, ?_, ?_, ?_, ?_⟩
    · intro a
      rw [hUO a]
      have hwa : ContDiffOn ℝ ∞ (w a) {x ∈ 𝒜.chartTarget a | w a x ≠ 0} := (hw.1.1 a).mono fun x hx => hx.1
      have hu : ContDiffOn ℝ ∞ (fun x => ‖w a x‖⁻¹ • w a x) {x ∈ 𝒜.chartTarget a | w a x ≠ 0} :=
        ((hwa.norm ℝ fun x hx => hx.2).inv fun x hx => norm_ne_zero_iff.mpr hx.2).smul hwa
      have hJ : ContDiffOn ℝ ∞ (fun x => (P.infinitesimalAction.comp (quaternionSingleCLM j)) (‖w a x‖⁻¹ • w a x) * π)
          {x ∈ 𝒜.chartTarget a | w a x ≠ 0} :=
        ((P.infinitesimalAction.comp (quaternionSingleCLM j)).contDiff.comp_contDiffOn hu).mul contDiffOn_const
      exact ⟨hJ, hJ⟩
    · rintro a b x ⟨hxo, -⟩
      have hyU : 𝒜.transition a b x ∈ 𝒜.chartTarget b := (𝒜.chart b).map_source hxo.2
      have hGu : SpinGaugeMonoid.gaugePart (B.liftedTransition a b) x ∈ unitary (GaugeAmbientAlgebra r s) := snd_snd_mem_unitary (B.liftedTransition_mem_unitary a b x hxo)
      have hE : ‖(B.liftedTransition a b x).2.2.1 j‖ = 1 := norm_fst_apply_eq_one_of_mem_unitary hGu j
      have hsec : w a x = (B.liftedTransition a b x).2.2.1 j * w b (𝒜.transition a b x) * star ((B.liftedTransition a b x).2.2.1 j) := by
        rw [hw.1.2 a b x hxo]; rfl
      have hξ : ‖w a x‖⁻¹ • w a x = (B.liftedTransition a b x).2.2.1 j * (‖w b (𝒜.transition a b x)‖⁻¹ • w b (𝒜.transition a b x)) *
          star ((B.liftedTransition a b x).2.2.1 j) := by
        rw [hsec, norm_mul, norm_mul, norm_star, hE, one_mul, mul_one, mul_smul_comm, smul_mul_assoc]
      have hAd : InfinitesimalGaugeAlgebra.single j (‖w a x‖⁻¹ • w a x) = InfinitesimalGaugeAlgebra.adjointAction (SpinGaugeMonoid.gaugePart (B.liftedTransition a b) x)
          (InfinitesimalGaugeAlgebra.single j (‖w b (𝒜.transition a b x)‖⁻¹ • w b (𝒜.transition a b x))) := by
        rw [adjointAction_single _ _ _ (hwre b _ hyU), hξ]; rfl
      constructor
      · change P.infinitesimalAction (InfinitesimalGaugeAlgebra.single j (‖w a x‖⁻¹ • w a x)) * π *
          (P.quaternionMul (B.liftedTransition a b x).1 * P.groupAction (SpinGaugeMonoid.gaugePart (B.liftedTransition a b) x)) = (P.quaternionMul (B.liftedTransition a b x).1 * P.groupAction (SpinGaugeMonoid.gaugePart (B.liftedTransition a b) x)) *
          (P.infinitesimalAction (InfinitesimalGaugeAlgebra.single j (‖w b (𝒜.transition a b x)‖⁻¹ • w b (𝒜.transition a b x))) * π)
        rw [hAd]; exact infinitesimalAction_adjointAction_mul_eq hP π hd.commute_quaternionMul hd.commute_groupAction hGu _ _
      · change P.infinitesimalAction (InfinitesimalGaugeAlgebra.single j (‖w a x‖⁻¹ • w a x)) * π *
          (P.quaternionMul (B.liftedTransition a b x).2.1 * P.groupAction (SpinGaugeMonoid.gaugePart (B.liftedTransition a b) x)) = (P.quaternionMul (B.liftedTransition a b x).2.1 * P.groupAction (SpinGaugeMonoid.gaugePart (B.liftedTransition a b) x)) *
          (P.infinitesimalAction (InfinitesimalGaugeAlgebra.single j (‖w b (𝒜.transition a b x)‖⁻¹ • w b (𝒜.transition a b x))) * π)
        rw [hAd]; exact infinitesimalAction_adjointAction_mul_eq hP π hd.commute_quaternionMul hd.commute_groupAction hGu _ _
    · intro a x hx
      obtain ⟨hxU, hw0⟩ := hUOm a x hx
      have hs := hd.infinitesimalAction_sq_mul_eq_neg_norm_sq _ (hwre a x hxU)
      rw [hwn a x hw0] at hs
      set R := P.infinitesimalAction (InfinitesimalGaugeAlgebra.single j (‖w a x‖⁻¹ • w a x))
      have e1 : R * π * (R * π) = -π := by
        rw [mul_assoc R π, ← mul_assoc π R π, rhoπ, mul_assoc R π π, hd.idempotent, ← mul_assoc, hs]
        simp
      have e2 : R * π * π = R * π := by rw [mul_assoc, hd.idempotent]
      have e3 : π * (R * π) = R * π := by rw [← mul_assoc, rhoπ, mul_assoc, hd.idempotent]
      exact ⟨e1, e2, e3, e1, e2, e3⟩
    · intro a x _ i
      change P.infinitesimalAction _ * π * P.quaternionMul _ = P.quaternionMul _ * (P.infinitesimalAction _ * π)
      rw [mul_assoc, hd.commute_quaternionMul, ← mul_assoc, hP.infinitesimalAction_mul_quaternionMul_comm, mul_assoc]
  · intro a x hx
    refine ⟨mul_add_one_sub_mul_one_sub π _ hd.idempotent, mul_add_one_sub_comm_idempotent π _ hd.idempotent (hd.commute_groupAction _), mul_add_one_sub_mul_one_sub π _ hd.idempotent,
      mul_add_one_sub_comm_idempotent π _ hd.idempotent (hd.commute_groupAction _), fun hK' => ?_⟩
    have h1 := hout a x hx hK'
    have : Fu (q a x) = 1 := by
      show P.groupAction (GaugeAmbientAlgebra.mulSingle i (q a x)) * π + (1 - π) = 1
      rw [hqdef]; dsimp only; rw [h1, mulSingle_one, hP.groupAction_one, one_mul_proj_add_compl]
    exact ⟨this, this⟩
  · intro a x hx
    obtain ⟨hxU, -⟩ := hUOm a x hx
    have hG := hgq.mem_unitary a x hxU
    have e := mul_add_one_sub_comm_mul_idempotent π (P.groupAction (GaugeAmbientAlgebra.mulSingle i (q a x))) (P.infinitesimalAction (InfinitesimalGaugeAlgebra.single j (‖w a x‖⁻¹ • w a x))) hd.idempotent
      (hd.commute_groupAction _) (rhoπ _) (by rw [hP.groupAction_mul_infinitesimalAction hG, adjointAction_mulSingle_single_of_ne i j hij _ _ (hwre a x hxU)])
    exact ⟨e, e⟩

instance instFactDoubletBlockSignEqOne
    [Fact BundlePairAxioms] [Fact LocalComplexStructureSignOne] [Fact OrientationSignHomomorphism] [Fact UnitSectionSquaresTrivialOffZeros] : Fact DoubletBlockSignEqOne := ⟨doubletBlockSignEqOne_holds⟩

end MonopoleEquations
