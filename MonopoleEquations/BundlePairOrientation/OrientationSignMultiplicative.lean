import MonopoleEquations.BundlePairOrientation.OrientationSign
open scoped Topology
noncomputable section
namespace MonopoleEquations
namespace OrientationSignClosureProperties
open InnerProductScale

section
variable {S S' S'' : Type} [AddCommGroup S] [Module ℝ S] [AddCommGroup S'] [Module ℝ S']
  [AddCommGroup S''] [Module ℝ S'']

theorem isBoundedLinear_comp [Fact ContinuousExtensionProperties] {σ : InnerProductScale S} {σ' : InnerProductScale S'} {σ'' : InnerProductScale S''} {j k l : ℕ}
    {P : S →ₗ[ℝ] S'} {R : S' →ₗ[ℝ] S''} (hP : σ.IsBoundedLinear σ' j k P) (hR : σ'.IsBoundedLinear σ'' k l R) :
    σ.IsBoundedLinear σ'' j l (R ∘ₗ P) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hcomp⟩ := (Fact.out : ContinuousExtensionProperties) S σ S' σ' j k
  exact ((hcomp S'' σ'' l).1 P R hP hR).1

theorem isBoundedLinear_sub [Fact ContinuousExtensionProperties] {σ : InnerProductScale S} {σ' : InnerProductScale S'} {j k : ℕ}
    {P Q : S →ₗ[ℝ] S'} (hP : σ.IsBoundedLinear σ' j k P) (hQ : σ.IsBoundedLinear σ' j k Q) :
    σ.IsBoundedLinear σ' j k (P - Q) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hadd, -⟩ := (Fact.out : ContinuousExtensionProperties) S σ S' σ' j k
  have := (hadd P Q (-1) hP hQ).1
  rwa [neg_one_smul, ← sub_eq_add_neg] at this

theorem isBoundedLinear_zero {σ : InnerProductScale S} {σ' : InnerProductScale S'} {j k : ℕ} : σ.IsBoundedLinear σ' j k 0 :=
  ⟨0, fun u => by simp [InnerProductScale.levelNorm]⟩

theorem isBoundedLinear_id {σ : InnerProductScale S} {k : ℕ} : σ.IsBoundedLinear σ k k LinearMap.id :=
  ⟨1, fun u => by simp⟩

theorem isBoundedLinear_neg [Fact ContinuousExtensionProperties] {σ : InnerProductScale S} {σ' : InnerProductScale S'} {j k : ℕ}
    {P : S →ₗ[ℝ] S'} (hP : σ.IsBoundedLinear σ' j k P) : σ.IsBoundedLinear σ' j k (-P) := by
  have := isBoundedLinear_sub (isBoundedLinear_zero (σ := σ) (σ' := σ') (j := j) (k := k)) hP
  rwa [zero_sub] at this

theorem isOrderZero_comp [Fact ContinuousExtensionProperties] {σ : InnerProductScale S} {σ' : InnerProductScale S'} {σ'' : InnerProductScale S''}
    {P : S →ₗ[ℝ] S'} {R : S' →ₗ[ℝ] S''} (hP : σ.IsOrderZero σ' P) (hR : σ'.IsOrderZero σ'' R) :
    σ.IsOrderZero σ'' (R ∘ₗ P) := fun k => isBoundedLinear_comp (hP k) (hR k)

theorem isOrderZero_sub [Fact ContinuousExtensionProperties] {σ : InnerProductScale S} {σ' : InnerProductScale S'}
    {P Q : S →ₗ[ℝ] S'} (hP : σ.IsOrderZero σ' P) (hQ : σ.IsOrderZero σ' Q) : σ.IsOrderZero σ' (P - Q) :=
  fun k => isBoundedLinear_sub (hP k) (hQ k)

theorem isOrderZero_add [Fact ContinuousExtensionProperties] {σ : InnerProductScale S} {σ' : InnerProductScale S'}
    {P Q : S →ₗ[ℝ] S'} (hP : σ.IsOrderZero σ' P) (hQ : σ.IsOrderZero σ' Q) : σ.IsOrderZero σ' (P + Q) := by
  have := isOrderZero_sub hP (isOrderZero_sub (fun k => isBoundedLinear_zero) hQ)
  rwa [zero_sub, sub_neg_eq_add] at this

theorem isOrderZero_neg [Fact ContinuousExtensionProperties] {σ : InnerProductScale S} {σ' : InnerProductScale S'}
    {P : S →ₗ[ℝ] S'} (hP : σ.IsOrderZero σ' P) : σ.IsOrderZero σ' (-P) := fun k => isBoundedLinear_neg (hP k)

end
end OrientationSignClosureProperties
end MonopoleEquations

namespace MonopoleEquations
namespace OrientationSignClosureProperties
open InnerProductScale
section
variable {S S' : Type} [AddCommGroup S] [Module ℝ S] [AddCommGroup S'] [Module ℝ S']

theorem isOrderZeroEquiv_refl {σ : InnerProductScale S} : σ.IsOrderZeroEquiv σ (LinearEquiv.refl ℝ S) :=
  ⟨fun k => by simpa using (isBoundedLinear_id (σ := σ) (k := k)), fun k => by simpa using (isBoundedLinear_id (σ := σ) (k := k))⟩

theorem linearEquivNeg_toLinearMap : (LinearEquiv.neg ℝ : S ≃ₗ[ℝ] S).toLinearMap = -LinearMap.id :=
  LinearMap.ext fun u => by simp

theorem isOrderZeroEquiv_neg [Fact ContinuousExtensionProperties] {σ : InnerProductScale S} : σ.IsOrderZeroEquiv σ (LinearEquiv.neg ℝ) := by
  refine ⟨fun k => ?_, fun k => ?_⟩
  · rw [linearEquivNeg_toLinearMap]; exact isBoundedLinear_neg isBoundedLinear_id
  · rw [show (LinearEquiv.neg ℝ : S ≃ₗ[ℝ] S).symm.toLinearMap = -LinearMap.id from
      LinearMap.ext fun u => by simp]; exact isBoundedLinear_neg isBoundedLinear_id

theorem isOrderZeroEquiv_symm {σ : InnerProductScale S} {a : S ≃ₗ[ℝ] S} (h : σ.IsOrderZeroEquiv σ a) : σ.IsOrderZeroEquiv σ a.symm :=
  ⟨h.2, by simpa using h.1⟩

theorem isOrderZeroEquiv_trans [Fact ContinuousExtensionProperties] {σ : InnerProductScale S} {a a' : S ≃ₗ[ℝ] S} (h : σ.IsOrderZeroEquiv σ a)
    (h' : σ.IsOrderZeroEquiv σ a') : σ.IsOrderZeroEquiv σ (a.trans a') := by
  refine ⟨?_, ?_⟩
  · have := isOrderZero_comp h.1 h'.1
    rwa [← LinearEquiv.coe_trans] at this
  · have := isOrderZero_comp h'.2 h.2
    rwa [← LinearEquiv.coe_trans, show a'.symm.trans a.symm = (a.trans a').symm from
      LinearEquiv.ext fun _ => rfl] at this

theorem preservesModOrderZero_refl {σ : InnerProductScale S} {σ' : InnerProductScale S'} {P : S →ₗ[ℝ] S'} :
    PreservesModOrderZero σ σ' P (.refl ℝ S) (.refl ℝ S') := by
  refine ⟨isOrderZeroEquiv_refl, isOrderZeroEquiv_refl, ?_⟩
  have : ((LinearEquiv.refl ℝ S').toLinearMap ∘ₗ P - P ∘ₗ (LinearEquiv.refl ℝ S).toLinearMap) = 0 := by
    ext u; simp
  rw [this]; exact fun k => isBoundedLinear_zero

theorem preservesModOrderZero_neg [Fact ContinuousExtensionProperties] {σ : InnerProductScale S} {σ' : InnerProductScale S'} {P : S →ₗ[ℝ] S'} :
    PreservesModOrderZero σ σ' P (.neg ℝ) (.neg ℝ) := by
  refine ⟨isOrderZeroEquiv_neg, isOrderZeroEquiv_neg, ?_⟩
  have : ((LinearEquiv.neg ℝ : S' ≃ₗ[ℝ] S').toLinearMap ∘ₗ P -
      P ∘ₗ (LinearEquiv.neg ℝ : S ≃ₗ[ℝ] S).toLinearMap) = 0 := by
    ext u; simp
  rw [this]; exact fun k => isBoundedLinear_zero

theorem preservesModOrderZero_symm [Fact ContinuousExtensionProperties] {σ : InnerProductScale S} {σ' : InnerProductScale S'} {P : S →ₗ[ℝ] S'}
    {a : S ≃ₗ[ℝ] S} {b : S' ≃ₗ[ℝ] S'} (h : PreservesModOrderZero σ σ' P a b) : PreservesModOrderZero σ σ' P a.symm b.symm := by
  refine ⟨isOrderZeroEquiv_symm h.left_isOrderZeroEquiv, isOrderZeroEquiv_symm h.right_isOrderZeroEquiv, ?_⟩
  have : (b.symm.toLinearMap ∘ₗ P - P ∘ₗ a.symm.toLinearMap) =
      -(b.symm.toLinearMap ∘ₗ (b.toLinearMap ∘ₗ P - P ∘ₗ a.toLinearMap) ∘ₗ a.symm.toLinearMap) := by
    ext u; simp
  rw [this]
  exact isOrderZero_neg (isOrderZero_comp (isOrderZero_comp h.left_isOrderZeroEquiv.2 h.commutator_isOrderZero) h.right_isOrderZeroEquiv.2)

theorem preservesModOrderZero_trans [Fact ContinuousExtensionProperties] {σ : InnerProductScale S} {σ' : InnerProductScale S'} {P : S →ₗ[ℝ] S'}
    {a a' : S ≃ₗ[ℝ] S} {b b' : S' ≃ₗ[ℝ] S'} (h : PreservesModOrderZero σ σ' P a b) (h' : PreservesModOrderZero σ σ' P a' b') :
    PreservesModOrderZero σ σ' P (a.trans a') (b.trans b') := by
  refine ⟨isOrderZeroEquiv_trans h.left_isOrderZeroEquiv h'.left_isOrderZeroEquiv, isOrderZeroEquiv_trans h.right_isOrderZeroEquiv h'.right_isOrderZeroEquiv, ?_⟩
  have : ((b.trans b').toLinearMap ∘ₗ P - P ∘ₗ (a.trans a').toLinearMap) =
      b'.toLinearMap ∘ₗ (b.toLinearMap ∘ₗ P - P ∘ₗ a.toLinearMap) +
      (b'.toLinearMap ∘ₗ P - P ∘ₗ a'.toLinearMap) ∘ₗ a.toLinearMap := by
    ext u; simp
  rw [this]
  exact isOrderZero_add (isOrderZero_comp h.commutator_isOrderZero h'.right_isOrderZeroEquiv.1) (isOrderZero_comp h.left_isOrderZeroEquiv.1 h'.commutator_isOrderZero)

end
end OrientationSignClosureProperties
end MonopoleEquations

namespace MonopoleEquations
namespace OrientationSignClosureProperties
open InnerProductScale
section
variable {S S' : Type} [AddCommGroup S] [Module ℝ S] [AddCommGroup S'] [Module ℝ S']

theorem isExtension_equivExtension [Fact OrientationSignExtension] {σ : InnerProductScale S} {a : S ≃ₗ[ℝ] S} (h : σ.IsOrderZeroEquiv σ a) (k : ℕ) :
    σ.IsExtension k a (σ.equivExtension k a) :=
  (((Fact.out : OrientationSignExtension) S σ S σ).1 a k h).1

theorem orientationActionSign_eq_orientationSign [Fact OrientationSignExtension] {σ : InnerProductScale S} {σ' : InnerProductScale S'} {P : S →ₗ[ℝ] S'}
    {a : S ≃ₗ[ℝ] S} {b : S' ≃ₗ[ℝ] S'} {k : ℕ} (hE : IsEllipticOrderOne σ σ' P) (hA : PreservesModOrderZero σ σ' P a b)
    {α : σ.CompletedLevel (k + 1) ≃L[ℝ] σ.CompletedLevel (k + 1)} {β : σ'.CompletedLevel k ≃L[ℝ] σ'.CompletedLevel k}
    (hα : σ.IsExtension (k + 1) a α) (hβ : σ'.IsExtension k b β) :
    orientationActionSign (σ.continuousExtension σ' (k + 1) k P) α β = orientationSign σ σ' k P a b :=
  (((Fact.out : OrientationSignExtension) S σ S' σ').2.2 P a b k hE hA).2 α β hα hβ

theorem isFiniteRankLimit_conjugate_equivExtension_sub [Fact OrientationSignExtension] {σ : InnerProductScale S} {σ' : InnerProductScale S'} {P : S →ₗ[ℝ] S'}
    {a : S ≃ₗ[ℝ] S} {b : S' ≃ₗ[ℝ] S'} {k : ℕ} (hE : IsEllipticOrderOne σ σ' P) (hA : PreservesModOrderZero σ σ' P a b) :
    IsFiniteRankLimit (conjugate (σ.equivExtension (k + 1) a) (σ'.equivExtension k b) (σ.continuousExtension σ' (k + 1) k P) - σ.continuousExtension σ' (k + 1) k P) :=
  (((Fact.out : OrientationSignExtension) S σ S' σ').2.2 P a b k hE hA).1

theorem isExtension_trans {σ : InnerProductScale S} {k : ℕ} {a a' : S ≃ₗ[ℝ] S} {α α' : σ.CompletedLevel k ≃L[ℝ] σ.CompletedLevel k}
    (h : σ.IsExtension k a α) (h' : σ.IsExtension k a' α') : σ.IsExtension k (a.trans a') (α.trans α') :=
  fun u => by simp [h u, h' (a u)]

theorem isExtension_refl {σ : InnerProductScale S} {k : ℕ} :
    σ.IsExtension k (LinearEquiv.refl ℝ S) (ContinuousLinearEquiv.refl ℝ _) := fun _ => rfl

theorem isExtension_neg {σ : InnerProductScale S} {k : ℕ} :
    σ.IsExtension k (LinearEquiv.neg ℝ) (ContinuousLinearEquiv.neg ℝ) := fun u => by simp [map_neg]

theorem orientationSign_eq_one_or_neg_one (σ : InnerProductScale S) (σ' : InnerProductScale S') (k : ℕ) (P : S →ₗ[ℝ] S') (a : S ≃ₗ[ℝ] S)
    (b : S' ≃ₗ[ℝ] S') : orientationSign σ σ' k P a b = 1 ∨ orientationSign σ σ' k P a b = -1 := by
  unfold orientationSign orientationActionSign; split_ifs <;> simp

theorem orientationSign_refl [Fact OrientationSignExtension] [Fact OrientationActionSignCalculus] {σ : InnerProductScale S} {σ' : InnerProductScale S'} {P : S →ₗ[ℝ] S'}
    {k : ℕ} (hE : IsEllipticOrderOne σ σ' P) : orientationSign σ σ' k P (.refl ℝ S) (.refl ℝ S') = 1 := by
  rw [← orientationActionSign_eq_orientationSign hE preservesModOrderZero_refl isExtension_refl isExtension_refl]
  exact ((Fact.out : OrientationActionSignCalculus) _ _ _ (hE.hasEllipticRegularity.isFiniteIndex_and_index_eq k).1).1

theorem orientationSign_trans [Fact OrientationSignExtension] [Fact OrientationActionSignCalculus] [Fact ContinuousExtensionProperties] {σ : InnerProductScale S} {σ' : InnerProductScale S'}
    {P : S →ₗ[ℝ] S'} {k : ℕ} (hE : IsEllipticOrderOne σ σ' P) {a a' : S ≃ₗ[ℝ] S} {b b' : S' ≃ₗ[ℝ] S'}
    (hab : PreservesModOrderZero σ σ' P a b) (hab' : PreservesModOrderZero σ σ' P a' b') :
    orientationSign σ σ' k P (a.trans a') (b.trans b') = orientationSign σ σ' k P a b * orientationSign σ σ' k P a' b' := by
  rw [← orientationActionSign_eq_orientationSign hE (preservesModOrderZero_trans hab hab') (isExtension_trans (isExtension_equivExtension hab.left_isOrderZeroEquiv (k + 1)) (isExtension_equivExtension hab'.left_isOrderZeroEquiv (k + 1)))
    (isExtension_trans (isExtension_equivExtension hab.right_isOrderZeroEquiv k) (isExtension_equivExtension hab'.right_isOrderZeroEquiv k))]
  exact (((Fact.out : OrientationActionSignCalculus) _ _ _ (hE.hasEllipticRegularity.isFiniteIndex_and_index_eq k).1).2 _ _ (isFiniteRankLimit_conjugate_equivExtension_sub hE hab)).2.1 _ _
    (isFiniteRankLimit_conjugate_equivExtension_sub hE hab') |>.2

end
end OrientationSignClosureProperties
open OrientationSignClosureProperties InnerProductScale

theorem orientationSignMultiplicative_of_actionSignCalculus [Fact OrientationSignExtension] [Fact OrientationActionSignCalculus] [Fact OrientationActionSignComplexAndScalar] [Fact ContinuousExtensionProperties] : OrientationSignMultiplicative := by
  intro S _ _ σ S' _ _ σ' P k hE
  have hF := hE.hasEllipticRegularity.isFiniteIndex_and_index_eq k
  refine ⟨⟨preservesModOrderZero_refl, orientationSign_refl hE⟩, ⟨preservesModOrderZero_neg, ?_⟩, fun a b hab => ⟨orientationSign_eq_one_or_neg_one .., ⟨preservesModOrderZero_symm hab, ?_⟩,
    fun a' b' hab' => ⟨preservesModOrderZero_trans hab hab', orientationSign_trans hE hab hab'⟩⟩⟩
  · rw [← orientationActionSign_eq_orientationSign hE preservesModOrderZero_neg isExtension_neg isExtension_neg,
      ((Fact.out : OrientationActionSignComplexAndScalar) _ _ _ hF.1 _ _).2 (-1) (Or.inr rfl) (fun x => by simp)
        (fun y => by simp), hF.2]
    norm_num
  · have h1 := orientationSign_trans (k := k) hE hab (preservesModOrderZero_symm hab)
    rw [LinearEquiv.self_trans_symm, LinearEquiv.self_trans_symm, orientationSign_refl hE] at h1
    rcases orientationSign_eq_one_or_neg_one σ σ' k P a b with h | h <;> rcases orientationSign_eq_one_or_neg_one σ σ' k P a.symm b.symm with h' | h' <;>
      rw [h, h'] at h1 <;> rw [h, h'] <;> norm_num at h1

instance instFactOrientationSignMultiplicative
    [Fact OrientationSignExtension] [Fact OrientationActionSignCalculus] [Fact OrientationActionSignComplexAndScalar] [Fact ContinuousExtensionProperties] : Fact OrientationSignMultiplicative :=
  ⟨orientationSignMultiplicative_of_actionSignCalculus⟩

end MonopoleEquations
