import MonopoleEquations.BubblingCompactness.JetDensityControlBasic
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace JetDensityControlLocalization
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem fieldSpinorJetNormSq_nonneg {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (ρ : InfinitesimalGaugeAlgebra r s →L[ℝ] W →L[ℝ] W) (e : Frame) (A : GaugePotential r s) (ψ : RealFourSpace → W) (k : ℕ) (x : RealFourSpace) :
    0 ≤ fieldSpinorJetNormSq ρ e A ψ k x :=
  add_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => iteratedCovariantDerivNormSq_nonneg _ _ _ _ _)
    (iteratedCovariantDerivNormSq_nonneg _ _ _ _ _)

theorem jetDensityControl_half_ball {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (ρN : InfinitesimalGaugeAlgebra r s →L[ℝ] W →L[ℝ] W) (hρ : IsSkewAdjointRepresentation ρN) (hlim : JetInequalitiesRestrictLocalLimit)
    (e : Frame) (A : GaugePotential r s) (ψ : RealFourSpace → W) (x : RealFourSpace) (R κ κ' CPS : ℝ) (C : ℕ → ℝ → ℝ)
    (KT K : ℕ → ℝ) (hR : 0 < R) (hR1 : R ≤ 1)
    (hfr : ∀ k, FrameBoundedOn e (ball x R) k (KT k))
    (hψ : ContDiffOn ℝ ∞ ψ (ball x R)) (hA : ContDiffOn ℝ ∞ A (ball x R))
    (hB : ∀ N, JetDensityInequalities C N e (ball x R) κ' (fieldSpinorJetNormSq ρN e A ψ))
    (hI : IntegrableOn (fun y => ∑ i, ∑ j, ‖fieldStrength e A y i j‖ ^ 2) (ball x R))
    (hIb : (∫ y in ball x R, ∑ i, ∑ j, ‖fieldStrength e A y i j‖ ^ 2) ≤ κ')
    (hpt : ∀ y ∈ ball x R, ‖ψ y‖ ≤ κ' ∧ κ ≤ κ' ∧ ‖sumCovariantDerivSq e (associatedConnection ρN A) ψ y‖ ≤
      κ' * (1 + √(fieldSpinorJetNormSq ρN e A ψ 0 y) * √(√(fieldSpinorJetNormSq ρN e A ψ 0 y))))
    (hplus : ∀ y ∈ ball x R, ‖selfDualFieldStrength e A y‖ ≤ κ) (hCPS : 0 < CPS)
    (hPS : ∀ (e : Frame) (Γ : Connection W) (ψ : RealFourSpace → W) (f : RealFourSpace → ℝ) (z : RealFourSpace) (b : ℝ),
      0 < b → b ≤ 1 → e.IsSmoothOn (ball z (2 * b)) → FrameBoundedOn e (ball z (2 * b)) 2 (KT 2) →
      Γ.IsMetricOn (ball z (2 * b)) → ContDiffOn ℝ ∞ ψ (ball z (2 * b)) →
      IntegrableOn f (ball z (2 * b)) → (∫ y in ball z (2 * b), f y) ≤ κ' →
      (∀ y ∈ ball z (2 * b), 0 ≤ f y ∧ ‖ψ y‖ ≤ κ' ∧ ‖sumCovariantDerivSq e Γ ψ y‖ ≤
        κ' * (1 + √(f y + iteratedCovariantDerivNormSq e Γ 1 ψ y) * √(√(f y + iteratedCovariantDerivNormSq e Γ 1 ψ y)))) →
      (∫ y in ball z b, iteratedCovariantDerivNormSq e Γ 1 ψ y) ≤ CPS * b)
    (hK : ∀ k, KT k ≤ K k ∧ κ' + CPS ≤ K k) :
    JetDensityControl C K e A (ball x (R / 2)) (fieldSpinorJetNormSq ρN e A ψ) := by
  have hx : x ∈ ball x R := mem_ball_self hR
  have hκκ' : κ ≤ κ' := (hpt x hx).2.1
  have hκ'0 : 0 ≤ κ' := (norm_nonneg _).trans (hpt x hx).1
  have hsub : ball x (R / 2) ⊆ ball x R := ball_subset_ball (by linarith)
  have hjf : ∀ y, fieldSpinorJetNormSq ρN e A ψ 0 y = (∑ i, ∑ j, ‖fieldStrength e A y i j‖ ^ 2) + iteratedCovariantDerivNormSq e (associatedConnection ρN A) 1 ψ y :=
    fun y => fieldSpinorJetNormSq_zero ρN e A ψ y
  have hf0 : ∀ y, 0 ≤ ∑ i, ∑ j, ‖fieldStrength e A y i j‖ ^ 2 :=
    fun y => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hsm : ∀ z b, 0 < b → ball z (2 * b) ⊆ ball x R →
      (∫ y in ball z b, iteratedCovariantDerivNormSq e (associatedConnection ρN A) 1 ψ y) ≤ CPS * b := by
    intro z b hb hzb
    have hb1 : b ≤ 1 := (lt_of_ball_two_mul_subset_ball hb hzb).le.trans hR1
    refine hPS e _ ψ (fun y => ∑ i, ∑ j, ‖fieldStrength e A y i j‖ ^ 2) z b hb hb1
      (isSmoothOn_mono (hB 0).frame_isSmoothOn isOpen_ball hzb) (frameBoundedOn_mono (hfr 2) hzb le_rfl)
      (associatedConnection_isMetricOn hρ (hA.mono hzb)) (hψ.mono hzb) (hI.mono_set hzb)
      ((setIntegral_le_of_subset_of_nonneg measurableSet_ball hI (fun y _ => hf0 y) hzb).trans hIb) ?_
    intro y hy
    refine ⟨hf0 y, (hpt y (hzb hy)).1, ?_⟩
    have := (hpt y (hzb hy)).2.2
    rwa [hjf] at this
  refine ⟨fun N => ?_, fun k => frameBoundedOn_mono (hfr k) hsub (hK k).1, hA.mono hsub,
    fun y hy => (hplus y (hsub hy)).trans (hκκ'.trans (by linarith [hK 0])), ?_, ?_, ?_⟩
  · exact (hlim C N κ' e (fieldSpinorJetNormSq ρN e A ψ) (ball x R)).1 (hB N) _ hsub isOpen_ball N le_rfl (K N)
      (by linarith [hK N])
  · have hcont : ContinuousOn (fieldSpinorJetNormSq ρN e A ψ 0) (closedBall x (R / 2)) :=
      ((hB 0).contDiffOn 0).continuousOn.mono (closedBall_subset_ball (by linarith))
    have hi : IntegrableOn (fieldSpinorJetNormSq ρN e A ψ 0) (ball x (R / 2)) :=
      (hcont.integrableOn_compact (isCompact_closedBall x _)).mono_set ball_subset_closedBall
    refine ⟨hi, ?_⟩
    have hif : IntegrableOn (fun y => ∑ i, ∑ j, ‖fieldStrength e A y i j‖ ^ 2) (ball x (R / 2)) :=
      hI.mono_set hsub
    have hig : IntegrableOn (fun y => iteratedCovariantDerivNormSq e (associatedConnection ρN A) 1 ψ y) (ball x (R / 2)) := by
      have : (fun y => iteratedCovariantDerivNormSq e (associatedConnection ρN A) 1 ψ y) =
          fun y => fieldSpinorJetNormSq ρN e A ψ 0 y - ∑ i, ∑ j, ‖fieldStrength e A y i j‖ ^ 2 :=
        funext fun y => by rw [hjf]; ring
      rw [this]; exact hi.sub hif
    have hsplit : (∫ y in ball x (R / 2), fieldSpinorJetNormSq ρN e A ψ 0 y) =
        (∫ y in ball x (R / 2), ∑ i, ∑ j, ‖fieldStrength e A y i j‖ ^ 2) +
          ∫ y in ball x (R / 2), iteratedCovariantDerivNormSq e (associatedConnection ρN A) 1 ψ y := by
      simp_rw [hjf]; exact integral_add hif hig
    rw [hsplit]
    have h1 := (setIntegral_le_of_subset_of_nonneg measurableSet_ball hI (fun y _ => hf0 y) hsub).trans hIb
    have h2 := hsm x (R / 2) (by linarith) (by rw [show 2 * (R / 2) = R by ring])
    have h3 : CPS * (R / 2) ≤ CPS := mul_le_of_le_one_right hCPS.le (by linarith)
    linarith [hK 0]
  · intro k y _
    simp only [fieldSpinorJetNormSq]
    exact le_add_of_nonneg_right (iteratedCovariantDerivNormSq_nonneg _ _ _ _ _)
  · intro y ρ hρ hyρ
    have heq : (∫ z in ball y ρ, (fieldSpinorJetNormSq ρN e A ψ 0 z - ‖fieldStrength e A z‖ ^ 2)) =
        ∫ z in ball y ρ, iteratedCovariantDerivNormSq e (associatedConnection ρN A) 1 ψ z := by
      congr 1; funext z; rw [hjf, norm_fieldStrength_sq]; ring
    rw [heq]
    exact (hsm y ρ hρ (hyρ.trans hsub)).trans
      (mul_le_mul_of_nonneg_right (by linarith [hK 0]) hρ.le)

theorem domainSectionControl_component {n : ℕ} (P : QuaternionicRepresentation r s V) (Lp : InfinitesimalGaugeAlgebra r s →L[ℝ] DeformationDomainFiber r s V →L[ℝ] DeformationDomainFiber r s V)
    (ρN : InfinitesimalGaugeAlgebra r s →L[ℝ] PiLp 2 (fun _ : Fin n => DeformationDomainFiber r s V) →L[ℝ] PiLp 2 (fun _ : Fin n => DeformationDomainFiber r s V))
    (e : Frame) (A : GaugePotential r s) (ψ : RealFourSpace → PiLp 2 (fun _ : Fin n => DeformationDomainFiber r s V)) (b0 : Fin n)
    (U : Set RealFourSpace) (κ' : ℝ) (K Cs : ℕ → ℝ)
    (hψ : ContDiffOn ℝ ∞ ψ U) (hbd : ∀ y ∈ U, ‖ψ y‖ ≤ κ') (hκ' : 1 ≤ κ')
    (hdiag : ∀ y ∈ U, ∀ k, iteratedCovariantDerivNormSq e (associatedConnection ρN A) k ψ y = ∑ b, iteratedCovariantDerivNormSq e (associatedConnection Lp A) k (fun z => ψ z b) y)
    (hCs : ∀ k, 0 ≤ Cs k ∧ ∀ u : RealFourSpace → DeformationDomainFiber r s V, ContDiffOn ℝ ∞ u U → ∀ y ∈ U,
      iteratedCovariantDerivNormSq e (P.domainFiberConnection e A) k u y ≤ Cs k * ∑ i ∈ Finset.range (k + 1), iteratedCovariantDerivNormSq e (associatedConnection Lp A) i u y)
    (hK : ∀ k, κ' ≤ K k ∧ Cs (k + 1) * κ' ^ 2 ≤ K k) :
    DomainSectionControl P K e A U (fieldSpinorJetNormSq ρN e A ψ) (fun z => ψ z b0) := by
  have hsm : ContDiffOn ℝ ∞ (fun z => ψ z b0) U := by
    have := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => DeformationDomainFiber r s V) b0).contDiff.comp_contDiffOn hψ
    exact this
  refine ⟨hsm, fun y hy => (PiLp.norm_apply_le (ψ y) b0).trans ((hbd y hy).trans (hK 0).1), ?_⟩
  intro k y hy
  have h1 := (hCs (k + 1)).2 _ hsm y hy
  have hs : ∀ i ∈ Finset.range (k + 1),
      iteratedCovariantDerivNormSq e (associatedConnection Lp A) (i + 1) (fun z => ψ z b0) y ≤ fieldSpinorJetNormSq ρN e A ψ i y := by
    intro i _
    calc iteratedCovariantDerivNormSq e (associatedConnection Lp A) (i + 1) (fun z => ψ z b0) y
        ≤ ∑ b, iteratedCovariantDerivNormSq e (associatedConnection Lp A) (i + 1) (fun z => ψ z b) y :=
          Finset.single_le_sum (f := fun b => iteratedCovariantDerivNormSq e (associatedConnection Lp A) (i + 1) (fun z => ψ z b) y)
            (fun b _ => iteratedCovariantDerivNormSq_nonneg _ _ _ _ _) (Finset.mem_univ b0)
      _ = iteratedCovariantDerivNormSq e (associatedConnection ρN A) (i + 1) ψ y := (hdiag y hy (i + 1)).symm
      _ ≤ fieldSpinorJetNormSq ρN e A ψ i y := by
          simp only [fieldSpinorJetNormSq]
          exact le_add_of_nonneg_left
            (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => iteratedCovariantDerivNormSq_nonneg _ _ _ _ _)
  have h0 : iteratedCovariantDerivNormSq e (associatedConnection Lp A) 0 (fun z => ψ z b0) y ≤ κ' ^ 2 := by
    rw [iteratedCovariantDerivNormSq_zero]
    exact pow_le_pow_left₀ (norm_nonneg _) ((PiLp.norm_apply_le (ψ y) b0).trans (hbd y hy)) 2
  have h2 : ∑ i ∈ Finset.range (k + 1 + 1), iteratedCovariantDerivNormSq e (associatedConnection Lp A) i (fun z => ψ z b0) y ≤
      κ' ^ 2 + ∑ i ∈ Finset.range (k + 1), fieldSpinorJetNormSq ρN e A ψ i y := by
    rw [Finset.sum_range_succ']
    linarith [Finset.sum_le_sum hs]
  have hS : 0 ≤ ∑ i ∈ Finset.range (k + 1), fieldSpinorJetNormSq ρN e A ψ i y :=
    Finset.sum_nonneg fun i _ => fieldSpinorJetNormSq_nonneg _ _ _ _ _ _
  have hC0 := (hCs (k + 1)).1
  have h1k : 1 ≤ κ' ^ 2 := by nlinarith
  calc iteratedCovariantDerivNormSq e (P.domainFiberConnection e A) (k + 1) (fun z => ψ z b0) y
      ≤ Cs (k + 1) * (κ' ^ 2 + ∑ i ∈ Finset.range (k + 1), fieldSpinorJetNormSq ρN e A ψ i y) :=
        h1.trans (mul_le_mul_of_nonneg_left h2 hC0)
    _ ≤ Cs (k + 1) * κ' ^ 2 * (1 + ∑ i ∈ Finset.range (k + 1), fieldSpinorJetNormSq ρN e A ψ i y) := by
        nlinarith [mul_nonneg (mul_nonneg hC0 hS) (sub_nonneg.2 h1k)]
    _ ≤ K k * (1 + ∑ i ∈ Finset.range (k + 1), fieldSpinorJetNormSq ρN e A ψ i y) :=
        mul_le_mul_of_nonneg_right (hK k).2 (by linarith)

end JetDensityControlLocalization
end MonopoleEquations
