import MonopoleEquations.ThickenedFiniteIndexSystems.IndexOfProductOperators
open scoped Topology ContDiff
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace PerturbAndAugmentIndex

section
variable {A B C : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup C] [NormedSpace ℝ C]

def prodRightComm (A B C : Type) [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup C] [NormedSpace ℝ C] : ((A × B) × C) ≃L[ℝ] ((A × C) × B) :=
  ContinuousLinearEquiv.equivOfInverse
    (((ContinuousLinearMap.fst ℝ A B ∘L ContinuousLinearMap.fst ℝ _ _).prod
      (ContinuousLinearMap.snd ℝ _ _)).prod (ContinuousLinearMap.snd ℝ A B ∘L ContinuousLinearMap.fst ℝ _ _))
    (((ContinuousLinearMap.fst ℝ A C ∘L ContinuousLinearMap.fst ℝ _ _).prod
      (ContinuousLinearMap.snd ℝ _ _)).prod (ContinuousLinearMap.snd ℝ A C ∘L ContinuousLinearMap.fst ℝ _ _))
    (fun _ => rfl) (fun _ => rfl)

theorem prodRightComm_apply (p : (A × B) × C) : prodRightComm A B C p = ((p.1.1, p.2), p.1.2) := rfl

theorem differentiableAt_of_contDiffOn_uncurry {X W : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup W]
    [NormedSpace ℝ W] {f : ℝ → X → W} {U : Set (ℝ × X)}
    (hf : ContDiffOn ℝ ∞ (fun z : ℝ × X => f z.1 z.2) U) (hU : IsOpen U) {t : ℝ} {x : X}
    (h : (t, x) ∈ U) : DifferentiableAt ℝ (f t) x := by
  have h1 : DifferentiableAt ℝ (fun z : ℝ × X => f z.1 z.2) (t, x) :=
    (hf.contDiffAt (hU.mem_nhds h)).differentiableAt (by simp)
  exact h1.comp x ((differentiableAt_const t).prodMk differentiableAt_id)

theorem fderiv_prod_const (f : A → B) (c : C) (a : A) (h : DifferentiableAt ℝ f a) :
    fderiv ℝ (fun y => (f y, c)) a = (fderiv ℝ f a).prod 0 := by
  rw [h.fderiv_prodMk (differentiableAt_const c), fderiv_const_apply]

theorem isFiniteRankLimit_fderiv_prod_const [CompleteSpace A] [CompleteSpace B] [CompleteSpace C] [Fact ApproximableIsClosedIdeal]
    (f : A → B) (c : C) (a : A) (h : IsFiniteRankLimit (fderiv ℝ f a)) : IsFiniteRankLimit (fderiv ℝ (fun y => (f y, c)) a) := by
  by_cases hd : DifferentiableAt ℝ f a
  · rw [fderiv_prod_const f c a hd]; exact isFiniteRankLimit_prod h isFiniteRankLimit_zero
  · have : ¬ DifferentiableAt ℝ (fun y => (f y, c)) a := fun h' => hd (h'.fst)
    rw [fderiv_zero_of_not_differentiableAt this]; exact isFiniteRankLimit_zero

theorem norm_prodCongr_refl_le (a : A ≃L[ℝ] B) :
    ‖((a.prodCongr (1 : C ≃L[ℝ] C) : (A × C) ≃L[ℝ] (B × C)) : (A × C) →L[ℝ] (B × C))‖ ≤
      max ‖(a : A →L[ℝ] B)‖ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (le_trans zero_le_one (le_max_right _ _)) fun p => ?_
  show ‖((a p.1, p.2) : B × C)‖ ≤ _
  rw [Prod.norm_def]
  refine max_le ?_ ?_
  · calc ‖a p.1‖ ≤ ‖(a : A →L[ℝ] B)‖ * ‖p.1‖ := (a : A →L[ℝ] B).le_opNorm p.1
      _ ≤ max ‖(a : A →L[ℝ] B)‖ 1 * ‖p‖ :=
        mul_le_mul (le_max_left _ _) (norm_fst_le p) (norm_nonneg _) (le_trans zero_le_one (le_max_right _ _))
  · calc ‖p.2‖ ≤ 1 * ‖p‖ := by rw [one_mul]; exact norm_snd_le p
      _ ≤ max ‖(a : A →L[ℝ] B)‖ 1 * ‖p‖ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
end

section
variable {X Y L L' G : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [NormedAddCommGroup L] [NormedSpace ℝ L]
  [CompleteSpace L] [NormedAddCommGroup L'] [NormedSpace ℝ L'] [CompleteSpace L'] [Group G]
  (𝒢 : ParametrizedGaugeSystem X Y L L' G) {q : ℕ} (σ : ℝ → X → Y) (κ : ℝ → X → RealCoordinateSpace q) (O : Set (ℝ × X))

theorem perturbAndAugment_equationAction (g : G) : (𝒢.perturbAndAugment σ κ O).equationAction g = (𝒢.equationAction g).prodCongr (1 : RealCoordinateSpace q ≃L[ℝ] RealCoordinateSpace q) := rfl

def prodRightCommProdZero (Y L' : Type) [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup L'] [NormedSpace ℝ L']
    (q : ℕ) : ((Y × L') × RealCoordinateSpace q) ≃L[ℝ] (((Y × RealCoordinateSpace q) × L') × RealCoordinateSpace 0) :=
  (prodRightComm Y L' (RealCoordinateSpace q)).trans (equivProdZeroDim _)

theorem prodRightCommProdZero_apply (p : (Y × L') × RealCoordinateSpace q) : prodRightCommProdZero Y L' q p = (((p.1.1, p.2), p.1.2), 0) := rfl

theorem augmentedLinearMap_eq_comp (R : ℝ → X →L[ℝ] (Y × L') × RealCoordinateSpace q) (t : ℝ) :
    augmentedLinearMap R t = (prodRightCommProdZero Y L' q : ((Y × L') × RealCoordinateSpace q) →L[ℝ] (((Y × RealCoordinateSpace q) × L') × RealCoordinateSpace 0)) ∘L R t := by
  ext x <;> rfl

theorem perturbAndAugment_deformationOperator_eq {t : ℝ} {x : X} (hF : DifferentiableAt ℝ (𝒢.fieldEquation t) x) (hσ : DifferentiableAt ℝ (σ t) x)
    (hκ : DifferentiableAt ℝ (κ t) x) :
    (𝒢.perturbAndAugment σ κ O).deformationOperator t x = (prodRightComm Y L' (RealCoordinateSpace q) : ((Y × L') × RealCoordinateSpace q) →L[ℝ] ((Y × RealCoordinateSpace q) × L')) ∘L
      ((𝒢.deformationOperator t x + (fderiv ℝ (σ t) x).prod (0 : X →L[ℝ] L')).prod (fderiv ℝ (κ t) x)) := by
  have hD : (𝒢.perturbAndAugment σ κ O).linearizedEquation t x = (𝒢.linearizedEquation t x + fderiv ℝ (σ t) x).prod (fderiv ℝ (κ t) x) := by
    show fderiv ℝ (fun y => (𝒢.fieldEquation t y + σ t y, κ t y)) x = _
    have hFσ : DifferentiableAt ℝ (fun y => 𝒢.fieldEquation t y + σ t y) x := hF.add hσ
    rw [DifferentiableAt.fderiv_prodMk hFσ hκ]
    show (fderiv ℝ (𝒢.fieldEquation t + σ t) x).prod _ = _
    rw [fderiv_add hF hσ]; rfl
  unfold ParametrizedGaugeSystem.deformationOperator
  rw [hD]
  ext v <;> simp [prodRightComm_apply, ParametrizedGaugeSystem.perturbAndAugment]

end
end PerturbAndAugmentIndex
end MonopoleEquations
