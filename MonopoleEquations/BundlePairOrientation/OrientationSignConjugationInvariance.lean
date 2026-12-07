import MonopoleEquations.BundlePairOrientation.OrientationSignConjugation
open scoped Topology
noncomputable section
namespace MonopoleEquations
namespace OrientationSignConjugationInvariance
open InnerProductScale
variable {S S' S₁ S₁' : Type} [AddCommGroup S] [Module ℝ S] [AddCommGroup S'] [Module ℝ S']
  [AddCommGroup S₁] [Module ℝ S₁] [AddCommGroup S₁'] [Module ℝ S₁']

def zeroOrderCorrection (P : S →ₗ[ℝ] S') (P₁ : S₁ →ₗ[ℝ] S₁') (s : S ≃ₗ[ℝ] S₁) (r : S' ≃ₗ[ℝ] S₁') :
    S₁ →ₗ[ℝ] S₁' :=
  -((r.toLinearMap ∘ₗ P - P₁ ∘ₗ s.toLinearMap) ∘ₗ s.symm.toLinearMap)

theorem comp_comp_symm_add_zeroOrderCorrection (P : S →ₗ[ℝ] S') (P₁ : S₁ →ₗ[ℝ] S₁') (s : S ≃ₗ[ℝ] S₁)
    (r : S' ≃ₗ[ℝ] S₁') : r.toLinearMap ∘ₗ P ∘ₗ s.symm.toLinearMap + zeroOrderCorrection P P₁ s r = P₁ := by
  ext u; simp [zeroOrderCorrection]

theorem isOrderZero_zeroOrderCorrection [Fact ContinuousExtensionProperties] {σ : InnerProductScale S} {τ : InnerProductScale S₁} {τ' : InnerProductScale S₁'} {P : S →ₗ[ℝ] S'}
    {P₁ : S₁ →ₗ[ℝ] S₁'} {s : S ≃ₗ[ℝ] S₁} {r : S' ≃ₗ[ℝ] S₁'} (hs : σ.IsOrderZeroEquiv τ s)
    (hD : σ.IsOrderZero τ' (r.toLinearMap ∘ₗ P - P₁ ∘ₗ s.toLinearMap)) : τ.IsOrderZero τ' (zeroOrderCorrection P P₁ s r) :=
  fun k => isBoundedLinear_neg (isBoundedLinear_comp τ σ τ' (hs.2 k) (hD k))

theorem toLinearMap_symm_trans_trans (s : S ≃ₗ[ℝ] S₁) (a : S ≃ₗ[ℝ] S) :
    (s.symm.trans (a.trans s)).toLinearMap = s.toLinearMap ∘ₗ a.toLinearMap ∘ₗ s.symm.toLinearMap :=
  LinearMap.ext fun _ => rfl

theorem toLinearMap_symm_trans_trans_symm (s : S ≃ₗ[ℝ] S₁) (a : S ≃ₗ[ℝ] S) :
    (s.symm.trans (a.trans s)).symm.toLinearMap =
      s.toLinearMap ∘ₗ a.symm.toLinearMap ∘ₗ s.symm.toLinearMap :=
  LinearMap.ext fun _ => rfl

theorem isOrderZeroEquiv_symm_trans_trans [Fact ContinuousExtensionProperties] {σ : InnerProductScale S} {τ : InnerProductScale S₁} {s : S ≃ₗ[ℝ] S₁} {a : S ≃ₗ[ℝ] S}
    (hs : σ.IsOrderZeroEquiv τ s) (ha : σ.IsOrderZeroEquiv σ a) : τ.IsOrderZeroEquiv τ (s.symm.trans (a.trans s)) := by
  refine ⟨?_, ?_⟩
  · rw [toLinearMap_symm_trans_trans]; exact isOrderZero_comp_comp_symm hs ha.1 hs
  · rw [toLinearMap_symm_trans_trans_symm]; exact isOrderZero_comp_comp_symm hs ha.2 hs

theorem commutator_conj_eq_conj_commutator_add (P : S →ₗ[ℝ] S') (P₁ : S₁ →ₗ[ℝ] S₁') (s : S ≃ₗ[ℝ] S₁) (r : S' ≃ₗ[ℝ] S₁')
    (a : S ≃ₗ[ℝ] S) (b : S' ≃ₗ[ℝ] S') :
    (r.symm.trans (b.trans r)).toLinearMap ∘ₗ P₁ - P₁ ∘ₗ (s.symm.trans (a.trans s)).toLinearMap =
      r.toLinearMap ∘ₗ (b.toLinearMap ∘ₗ P - P ∘ₗ a.toLinearMap) ∘ₗ s.symm.toLinearMap +
        ((r.symm.trans (b.trans r)).toLinearMap ∘ₗ zeroOrderCorrection P P₁ s r -
          zeroOrderCorrection P P₁ s r ∘ₗ (s.symm.trans (a.trans s)).toLinearMap) := by
  ext u; simp [zeroOrderCorrection]; abel

end OrientationSignConjugationInvariance
open OrientationSignConjugationInvariance InnerProductScale

theorem orientationSignTransport_holds [Fact OrientationSignExtension] [Fact ContinuousExtensionProperties] [Fact IndexCalculus] [Fact ApproximableIsClosedIdeal] [Fact HypoellipticLowerOrderPerturbation]
    [Fact OrientationActionSignCalculus] : OrientationSignTransport := by
  intro S _ _ σ S' _ _ σ' S₁ _ _ τ S₁' _ _ τ' P P₁ s r hE hs hr hD
  have hX := (Fact.out : OrientationSignExtension)
  have hsE : ∀ j, ∃ T : σ.CompletedLevel j ≃L[ℝ] τ.CompletedLevel j, ∀ u, T (σ.toCompletedLevel j u) = τ.toCompletedLevel j (s u) :=
    fun j => (hX S σ S₁ τ).2.1 s j hs
  have hrE : ∀ j, ∃ T : σ'.CompletedLevel j ≃L[ℝ] τ'.CompletedLevel j, ∀ u, T (σ'.toCompletedLevel j u) = τ'.toCompletedLevel j (r u) :=
    fun j => (hX S' σ' S₁' τ').2.1 r j hr
  have hreg := hasEllipticRegularity_comp_comp_symm σ σ' τ τ' P s r hsE hrE hE.hasEllipticRegularity
  have hτ := isAdmissible_of_isOrderZeroEquiv hE.isAdmissible_left hs
  have hτ' := isAdmissible_of_isOrderZeroEquiv hE.isAdmissible_right hr
  have hK : τ.IsOrderZero τ' (zeroOrderCorrection P P₁ s r) := isOrderZero_zeroOrderCorrection hs hD
  have hadd := (Fact.out : HypoellipticLowerOrderPerturbation) S₁ τ S₁' τ' 0 _ (zeroOrderCorrection P P₁ s r) hτ hτ' hreg (fun k => hK k)
  rw [comp_comp_symm_add_zeroOrderCorrection] at hadd
  have hEll : IsEllipticOrderOne τ τ' P₁ := ⟨hτ, hτ', hadd.1⟩
  refine ⟨hEll, by rw [hadd.2.1, algebraicIndex_comp_comp_symm], fun a b k hA => ?_⟩
  have ha₁ : τ.IsOrderZeroEquiv τ (s.symm.trans (a.trans s)) := isOrderZeroEquiv_symm_trans_trans hs hA.left_isOrderZeroEquiv
  have hb₁ : τ'.IsOrderZeroEquiv τ' (r.symm.trans (b.trans r)) := isOrderZeroEquiv_symm_trans_trans hr hA.right_isOrderZeroEquiv
  have hAdm : PreservesModOrderZero τ τ' P₁ (s.symm.trans (a.trans s)) (r.symm.trans (b.trans r)) := by
    refine ⟨ha₁, hb₁, ?_⟩
    rw [commutator_conj_eq_conj_commutator_add]
    exact fun k => isBoundedLinear_add (isOrderZero_comp_comp_symm hs hA.commutator_isOrderZero hr k)
      (isBoundedLinear_sub (isBoundedLinear_comp τ τ' τ' (hK k) (hb₁.1 k)) (isBoundedLinear_comp τ τ τ' (ha₁.1 k) (hK k)))
  refine ⟨hAdm, ?_⟩
  obtain ⟨es, hes⟩ := hsE (k + 1)
  obtain ⟨er, her⟩ := hrE k
  have hB := (hE.hasEllipticRegularity.isFiniteIndex_and_index_eq k).1
  have hX0 := (hX S σ S' σ').2.2 P a b k hE hA
  have hα0 := ((hX S σ S σ).1 a (k + 1) hA.left_isOrderZeroEquiv).1
  have hβ0 := ((hX S' σ' S' σ').1 b k hA.right_isOrderZeroEquiv).1
  have hα : es.symm.trans ((σ.equivExtension (k + 1) a).trans es) =
      τ.equivExtension (k + 1) (s.symm.trans (a.trans s)) :=
    ((hX S₁ τ S₁ τ).1 _ (k + 1) ha₁).2 _ (fun u => by
      simp only [ContinuousLinearEquiv.trans_apply, symm_toCompletedLevel_of_extension es hes, hα0 (s.symm u), hes]; rfl)
  have hβ : er.symm.trans ((σ'.equivExtension k b).trans er) = τ'.equivExtension k (r.symm.trans (b.trans r)) :=
    ((hX S₁' τ' S₁' τ').1 _ k hb₁).2 _ (fun u => by
      simp only [ContinuousLinearEquiv.trans_apply, symm_toCompletedLevel_of_extension er her, hβ0 (r.symm u), her]; rfl)
  have hconj := continuousExtension_comp_comp_symm σ σ' τ τ' P s r (hE.hasEllipticRegularity.isBoundedLinear k) es hes er her
  have hKb : τ.IsBoundedLinear τ' (k + 1) k (zeroOrderCorrection P P₁ s r) := isBoundedLinear_mono (Nat.le_succ k) (hK k)
  have hsum := continuousExtension_add_smul τ τ' 1 hconj.1 hKb
  simp only [one_smul] at hsum
  rw [comp_comp_symm_add_zeroOrderCorrection] at hsum
  have hB1 : IsFiniteIndex (τ.continuousExtension τ' (k + 1) k P₁) := (hEll.hasEllipticRegularity.isFiniteIndex_and_index_eq k).1
  have hc1 := ((hX S₁ τ S₁' τ').2.2 P₁ _ _ k hEll hAdm).1
  have hKc : IsFiniteRankLimit (τ.continuousExtension τ' (k + 1) k (zeroOrderCorrection P P₁ s r)) := hadd.2.2 k
  have hdiff : IsFiniteRankLimit (τ.continuousExtension τ' (k + 1) k (r.toLinearMap ∘ₗ P ∘ₗ s.symm.toLinearMap) -
      τ.continuousExtension τ' (k + 1) k P₁) := by
    rw [hsum.2]
    have := ((Fact.out : ApproximableIsClosedIdeal) (τ.CompletedLevel (k + 1)) (τ'.CompletedLevel k) (τ'.CompletedLevel k)).2.2.1 (-1) _ hKc
    convert this using 1
    rw [neg_one_smul]; abel
  have hAS := (Fact.out : OrientationActionSignCalculus)
  have e1 := ((hAS _ _ _ hB1).2 _ _ hc1).1 _ hdiff
  have e2 := ((hAS _ _ _ hB).2 _ _ hX0.1).2.2.1 _ _ es er
  unfold orientationSign
  rw [← e1, hconj.2, ← hα, ← hβ, e2]

instance instFactOrientationSignTransport
    [Fact OrientationSignExtension] [Fact ContinuousExtensionProperties] [Fact IndexCalculus] [Fact ApproximableIsClosedIdeal] [Fact HypoellipticLowerOrderPerturbation]
    [Fact OrientationActionSignCalculus] : Fact OrientationSignTransport := ⟨orientationSignTransport_holds⟩

end MonopoleEquations
