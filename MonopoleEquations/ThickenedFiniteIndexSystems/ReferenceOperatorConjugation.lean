import MonopoleEquations.ThickenedFiniteIndexSystems.ProdShuffleReferenceOperator
open scoped Topology
open Set
noncomputable section
namespace MonopoleEquations
namespace CompactPerturbationInvertibility
open ContinuousLinearMap

variable {X Y L L' G Λ H : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  [NormedAddCommGroup L] [NormedSpace ℝ L] [CompleteSpace L]
  [NormedAddCommGroup L'] [NormedSpace ℝ L'] [CompleteSpace L'] [Group G]
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [CompleteSpace Λ]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
  (Θ : EquivariantKernelBundle X Y G Λ H) (𝒢 : ParametrizedGaugeSystem X Y L L' G)

lemma conjugate_referenceOperator {r : ℕ} (S : X →L[ℝ] (Y × L') × RealCoordinateSpace 0) (t : ℝ) (x : X) (φ : RealCoordinateSpace r →L[ℝ] Λ) (g : G)
    (hP : ∀ η, Θ.targetAction g (Θ.kernelOperator t x ((Θ.extensionAction g).symm η)) = Θ.kernelOperator t (𝒢.action t g x) η)
    (hco : ∀ η, Θ.frameCoordinates t φ ((Θ.extensionAction g).symm η) = Θ.frameCoordinates t ((Θ.extensionAction g : Λ →L[ℝ] Λ) ∘L φ) η) :
    conjugate ((Θ.toGaugeSystem 𝒢).configurationAction g) ((((Θ.toGaugeSystem 𝒢).equationAction g).prodCongr ((Θ.toGaugeSystem 𝒢).gaugeFixingAction g)).prodCongr
      (.refl ℝ (RealCoordinateSpace r))) (Θ.referenceOperator S t x φ) =
    Θ.referenceOperator (conjugate (𝒢.configurationAction g) (((𝒢.equationAction g).prodCongr (𝒢.gaugeFixingAction g)).prodCongr (.refl ℝ (RealCoordinateSpace 0))) S) t
      (𝒢.action t g x) ((Θ.extensionAction g : Λ →L[ℝ] Λ) ∘L φ) := by
  refine ContinuousLinearMap.ext fun p => ?_
  simp [conjugate, EquivariantKernelBundle.referenceOperator, EquivariantKernelBundle.toGaugeSystem, prodRepresentation, hP, hco]

lemma relativeSign_referenceOperator_action_eq_one [Fact ApproximableIsClosedIdeal] [Fact RelativeSignCalculus] {r : ℕ} (R : X →L[ℝ] (Y × L') × RealCoordinateSpace 0) (t : ℝ) (x : X)
    (φ : RealCoordinateSpace r →L[ℝ] Λ) (g : G) (hR : R.IsInvertible)
    (hCx : IsFiniteRankLimit ((𝒢.deformationOperator t x).prod 0 - R)) (hCgx : IsFiniteRankLimit ((𝒢.deformationOperator t (𝒢.action t g x)).prod 0 - R))
    (hT : 𝒢.deformationOperator t (𝒢.action t g x) = conjugate (𝒢.configurationAction g) ((𝒢.equationAction g).prodCongr (𝒢.gaugeFixingAction g)) (𝒢.deformationOperator t x))
    (hgauge : relativeSign R (conjugate (𝒢.configurationAction g) (((𝒢.equationAction g).prodCongr (𝒢.gaugeFixingAction g)).prodCongr (.refl ℝ (RealCoordinateSpace 0))) R) = 1)
    (hQ : ((Θ.kernelOperator t (𝒢.action t g x)).prod (Θ.frameCoordinates t ((Θ.extensionAction g : Λ →L[ℝ] Λ) ∘L φ))).IsInvertible)
    (hP : ∀ η, Θ.targetAction g (Θ.kernelOperator t x ((Θ.extensionAction g).symm η)) = Θ.kernelOperator t (𝒢.action t g x) η)
    (hco : ∀ η, Θ.frameCoordinates t φ ((Θ.extensionAction g).symm η) = Θ.frameCoordinates t ((Θ.extensionAction g : Λ →L[ℝ] Λ) ∘L φ) η) :
    relativeSign (Θ.referenceOperator R t (𝒢.action t g x) ((Θ.extensionAction g : Λ →L[ℝ] Λ) ∘L φ))
      (conjugate ((Θ.toGaugeSystem 𝒢).configurationAction g) ((((Θ.toGaugeSystem 𝒢).equationAction g).prodCongr ((Θ.toGaugeSystem 𝒢).gaugeFixingAction g)).prodCongr
        (.refl ℝ (RealCoordinateSpace r))) (Θ.referenceOperator R t x φ)) = 1 := by
  set a := 𝒢.configurationAction g
  set b := ((𝒢.equationAction g).prodCongr (𝒢.gaugeFixingAction g)).prodCongr (.refl ℝ (RealCoordinateSpace 0))
  have hS' : (conjugate a b R).IsInvertible := isInvertible_conjugate _ _ hR
  have hlin : conjugate a b R - conjugate a b ((𝒢.deformationOperator t x).prod 0) =
      (b : _ →L[ℝ] _) ∘L ((R - (𝒢.deformationOperator t x).prod 0) ∘L (a.symm : X →L[ℝ] X)) := by
    refine ContinuousLinearMap.ext fun p => ?_
    simp [conjugate]
  have hprod : conjugate a b ((𝒢.deformationOperator t x).prod 0) = (𝒢.deformationOperator t (𝒢.action t g x)).prod 0 := by
    rw [hT]; refine ContinuousLinearMap.ext fun p => ?_
    simp [conjugate, a, b]
  have hC : IsFiniteRankLimit (conjugate a b R - R) := by
    have e : conjugate a b R - R = (conjugate a b R - conjugate a b ((𝒢.deformationOperator t x).prod 0)) +
        (conjugate a b ((𝒢.deformationOperator t x).prod 0) - R) := by abel
    rw [e, hlin, hprod]
    refine isFiniteRankLimit_add (isFiniteRankLimit_comp_left _ (isFiniteRankLimit_comp_right _ ?_)) hCgx
    simpa using isFiniteRankLimit_neg hCx
  rw [conjugate_referenceOperator Θ 𝒢 R t x φ g hP hco, referenceOperator_eq_conjugate, referenceOperator_eq_conjugate]
  rw [relativeSign_conjugate_prodMap_eq_mul hR hS' hQ hQ hC (by rw [sub_self]; exact isFiniteRankLimit_zero), hgauge,
    ((Fact.out : RelativeSignCalculus) Λ (H × RealCoordinateSpace r)).1 _ hQ, mul_one]

lemma continuousWithinAt_referenceOperator {r : ℕ} (R : ℝ → X →L[ℝ] (Y × L') × RealCoordinateSpace 0) (hR : ContinuousOn R (Prod.fst '' 𝒢.domain))
    (hsub : Θ.domain ⊆ 𝒢.domain) (hP : ContinuousOn (fun z : ℝ × X => Θ.kernelOperator z.1 z.2) Θ.domain)
    (hco : Continuous (fun p : ℝ × (RealCoordinateSpace r →L[ℝ] Λ) => Θ.frameCoordinates p.1 p.2)) (t : ℝ) (x : X)
    (φ : RealCoordinateSpace r →L[ℝ] Λ) (hmem : (t, x) ∈ Θ.domain) :
    ContinuousWithinAt (fun p : (ℝ × X) × (RealCoordinateSpace r →L[ℝ] Λ) => Θ.referenceOperator (R p.1.1) p.1.1 p.1.2 p.2)
      (Θ.domain ×ˢ univ) ((t, x), φ) := by
  have h1 : ContinuousWithinAt (fun p : (ℝ × X) × (RealCoordinateSpace r →L[ℝ] Λ) => R p.1.1) (Θ.domain ×ˢ univ)
      ((t, x), φ) :=
    ContinuousWithinAt.comp (f := fun p : (ℝ × X) × (RealCoordinateSpace r →L[ℝ] Λ) => p.1.1)
      (hR t (Set.mem_image_of_mem Prod.fst (hsub hmem)))
      (continuous_fst.comp continuous_fst).continuousWithinAt
      (fun p hp => Set.mem_image_of_mem Prod.fst (hsub (Set.mem_prod.1 hp).1))
  have h2 : ContinuousWithinAt (fun p : (ℝ × X) × (RealCoordinateSpace r →L[ℝ] Λ) => Θ.kernelOperator p.1.1 p.1.2)
      (Θ.domain ×ˢ univ) ((t, x), φ) :=
    ContinuousWithinAt.comp (g := fun z : ℝ × X => Θ.kernelOperator z.1 z.2)
      (f := fun p : (ℝ × X) × (RealCoordinateSpace r →L[ℝ] Λ) => p.1) (hP (t, x) hmem)
      continuous_fst.continuousWithinAt (fun p hp => (Set.mem_prod.1 hp).1)
  have h3 : ContinuousWithinAt (fun p : (ℝ × X) × (RealCoordinateSpace r →L[ℝ] Λ) => Θ.frameCoordinates p.1.1 p.2)
      (Θ.domain ×ˢ univ) ((t, x), φ) :=
    (hco.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).continuousWithinAt
  have h4 : ContinuousWithinAt (fun p : (ℝ × X) × (RealCoordinateSpace r →L[ℝ] Λ) =>
      (Θ.kernelOperator p.1.1 p.1.2).prod (Θ.frameCoordinates p.1.1 p.2)) (Θ.domain ×ˢ univ) ((t, x), φ) :=
    (ContinuousLinearMap.prodₗᵢ ℝ).continuous.continuousAt.comp_continuousWithinAt (h2.prodMk h3)
  have h5 : ContinuousWithinAt (fun p : (ℝ × X) × (RealCoordinateSpace r →L[ℝ] Λ) =>
      (R p.1.1).prodMap ((Θ.kernelOperator p.1.1 p.1.2).prod (Θ.frameCoordinates p.1.1 p.2))) (Θ.domain ×ˢ univ) ((t, x), φ) :=
    (ContinuousLinearMap.prodMapL ℝ _ _ _ _).continuous.continuousAt.comp_continuousWithinAt
      (h1.prodMk h4)
  have h6 := (continuousWithinAt_const (b := prodShuffleMap Y H L' r)).clm_comp h5
  convert h6 using 1
  funext p; exact referenceOperator_eq_prodShuffleMap_comp Θ _ _ _ _

end CompactPerturbationInvertibility
end MonopoleEquations
