import MonopoleEquations.BubblingCompactness.InfinitesimalUnitaryInvariance
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace InfinitesimalUnitaryAction

theorem mem_subwords_self {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X} (w : OperatorWord 𝒜 r s V) : w ∈ w.subwords := by
  cases w <;> simp [OperatorWord.subwords]

def actionCentralizer {r s : ℕ} {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (Lp : InfinitesimalGaugeAlgebra r s →L[ℝ] W →L[ℝ] W) : Submodule ℝ (W →L[ℝ] W) where
  carrier := {T | ∀ ξ v, Lp ξ (T v) = T (Lp ξ v)}
  add_mem' := by
    intro a b ha hb ξ v
    simp [ha ξ v, hb ξ v]
  zero_mem' := by intro ξ v; simp
  smul_mem' := by
    intro c a ha ξ v
    simp [ha ξ v]

end InfinitesimalUnitaryAction

open InfinitesimalUnitaryAction in
theorem hasWeightWordSource [Fact SourcesAreSmoothSections] [Fact WeightPreservedByEquivariantMul] [Fact HasWeightBilinearRule] [Fact HasWeightMonotoneAndBoundedSections] [Fact HasWeightLinearityRules] [Fact UniformContDiffBoundComp] :
    HasWeightWordSource := by
  intro r s V _ _ _ X _ _ _ _ _ _ _ P 𝒜 B M hP Lp Lm Gp Sp Sneg hW ι F A a K v w hJ hFU hA hK hKU hUK hw hsub
  have hO := (Fact.out : SourcesAreSmoothSections) r s V X P 𝒜 B M hP
  have hLin := (Fact.out : HasWeightLinearityRules) ι (DeformationDomainFiber r s V) (DeformationDomainFiber r s V) F (fun n => associatedConnection Lp (A n)) (fun n => associatedConnection Lp (A n))
  have hOne := (Fact.out : HasWeightMonotoneAndBoundedSections) ι (DeformationDomainFiber r s V) F (fun n => associatedConnection Lp (A n)) hJ
  have hGs := hW.isSmoothOrthogonalAction_domain.contDiff
  have hG1 := hW.isSmoothOrthogonalAction_domain.map_one
  have hGd := hW.isSmoothOrthogonalAction_domain.fderiv_one_eq
  have hsm : ∀ n, ContDiffOn ℝ ∞ (associatedConnection Lp (A n)) (F.domain n) := (hsub w (mem_subwords_self w)).contDiffOn_connection
  have hev : ∀ᶠ n in (⊤ : Filter ι), IsOpen (F.domain n) ∧ F.domain n ⊆ K :=
    Filter.eventually_top.2 fun n => ⟨(F.frame_isSmoothOn n).isOpen, hUK n⟩
  cases w with
  | field =>
    have h0 := hLin.2.2.2.2.1 0 _ 1 1 hsm (by intros; simp) (hsub .field (mem_subwords_self _))
    exact hOne.1 _ _ _ _ (hLin.1 _ _ _ _ h0 (fun n x _ => by simp [OperatorWord.sourceTerm])) (by norm_num)
  | constant b =>
    obtain ⟨c, hc⟩ : ∃ c : DeformationDomainFiber r s V, c = orthogonalSumMk 0 (orthogonalSumMk (InfinitesimalGaugeAlgebra.basisVector (.inr b)) 0) := ⟨_, rfl⟩
    have hfix : ∀ ξ, Lp ξ c = 0 := fun ξ =>
      infinitesimal_apply_eq_zero_of_unitary_fixed Gp Lp hGs hG1 hGd c (fun g hg => by rw [hW.domainAction_eq, hc]; exact hO.2.2.2.2.2.2 g hg b) ξ
    have hUB : ∀ k, UniformContDiffBound ⊤ F.domain k (fun (_ : ι) (_ : RealFourSpace) => c) := fun k =>
      ((Fact.out : UniformContDiffBoundComp) ι RealFourSpace RealFourSpace (DeformationDomainFiber r s V) ⊤ F.domain k (fun _ x => x)).2.2 univ K (fun _ => c)
        isOpen_univ hK (subset_univ _) contDiffOn_const hev
    have h0 := (hOne.2 hFU).2.2 (fun _ _ => c) hUB hsm ⟨Submodule.span ℝ {c},
      fun n x => Submodule.mem_span_singleton_self c, fun n x i u hu => by
        obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hu
        simp [associatedConnection, hfix]⟩
    have h1 := hOne.1 _ _ _ _ h0 (show 0 ≤ 2 by norm_num)
    have h2 := hLin.2.1 _ _ _ _ h1 (show 0 ≤ 1 by norm_num)
    exact hLin.1 _ _ _ _ h2 (fun n x _ => by simp [OperatorWord.sourceTerm, hc])
  | applyMap o w' =>
    obtain ⟨ho, hw'⟩ := hw
    obtain ⟨-, -, ⟨L, C, hLs, hLe, -⟩, hLg⟩ := hO.1 o ho
    have hw's : F.HasWeight (fun n => associatedConnection Lp (A n)) (fun n => v n w' a) 1 1 :=
      hsub w' (List.mem_cons_of_mem _ (mem_subwords_self w'))
    have hUB : ∀ k, UniformContDiffBound ⊤ F.domain k (fun (_ : ι) => L a) := fun k =>
      ((Fact.out : UniformContDiffBoundComp) ι RealFourSpace RealFourSpace (DeformationDomainFiber r s V →L[ℝ] DeformationDomainFiber r s V) ⊤ F.domain k (fun _ x => x)).2.2 (𝒜.chartTarget a) K (L a)
        (𝒜.chart a).open_target hK hKU (hLs a) hev
    have hN : ∀ (n : ι) x, L a x ∈ actionCentralizer Lp := fun n x ξ u =>
      (comm_infinitesimal_of_comm_unitary Gp Lp hGs hG1 hGd (L a x)
        (fun g hg u => by simp only [hW.domainAction_eq, hLe]; exact hLg a x g hg u) ξ u).symm
    have h0 := (Fact.out : WeightPreservedByEquivariantMul) ι (DeformationDomainFiber r s V) (DeformationDomainFiber r s V) F (fun n => associatedConnection Lp (A n)) (fun n => associatedConnection Lp (A n))
      (fun _ => L a) (actionCentralizer Lp) hJ hFU hUB hsm hN
      (fun T hT n x i u => hT (A n x i) u) _ 1 1 hw's
    exact hOne.1 _ _ _ _ (hLin.1 _ _ _ _ h0 (fun n x _ => by simp [OperatorWord.sourceTerm, hLe])) (by norm_num)
  | momentMap w₁ w₂ =>
    obtain ⟨Q₁, Q₂, hQe, hQg⟩ := hO.2.2.2.2.2.1
    have h1 := hsub w₁ (List.mem_cons_of_mem _ (List.mem_append_left _ (mem_subwords_self w₁)))
    have h2 := hsub w₂ (List.mem_cons_of_mem _ (List.mem_append_right _ (mem_subwords_self w₂)))
    have h0 := (Fact.out : HasWeightBilinearRule) ι (DeformationDomainFiber r s V) (DeformationDomainFiber r s V) (DeformationDomainFiber r s V) F (fun n => associatedConnection Lp (A n))
      (fun n => associatedConnection Lp (A n)) (fun n => associatedConnection Lp (A n)) Q₁ hsm
      (fun n x i u u' => infinitesimal_bilinear_eq_add_of_equivariant Gp Lp hGs hG1 hGd Q₁
        (fun g hg u u' => by simp only [hW.domainAction_eq]; exact (hQg g hg u u').1) (A n x i) u u')
      _ _ 1 1 1 h1 h2
    exact hLin.1 _ _ _ _ h0 (fun n x _ => by simp [OperatorWord.sourceTerm, (hQe _ _).1])
  | action w₁ w₂ =>
    obtain ⟨Q₁, Q₂, hQe, hQg⟩ := hO.2.2.2.2.2.1
    have h1 := hsub w₁ (List.mem_cons_of_mem _ (List.mem_append_left _ (mem_subwords_self w₁)))
    have h2 := hsub w₂ (List.mem_cons_of_mem _ (List.mem_append_right _ (mem_subwords_self w₂)))
    have h0 := (Fact.out : HasWeightBilinearRule) ι (DeformationDomainFiber r s V) (DeformationDomainFiber r s V) (DeformationDomainFiber r s V) F (fun n => associatedConnection Lp (A n))
      (fun n => associatedConnection Lp (A n)) (fun n => associatedConnection Lp (A n)) Q₂ hsm
      (fun n x i u u' => infinitesimal_bilinear_eq_add_of_equivariant Gp Lp hGs hG1 hGd Q₂
        (fun g hg u u' => by simp only [hW.domainAction_eq]; exact (hQg g hg u u').2) (A n x i) u u')
      _ _ 1 1 1 h1 h2
    exact hLin.1 _ _ _ _ h0 (fun n x _ => by simp [OperatorWord.sourceTerm, (hQe _ _).2])

instance instFactHasWeightWordSource
    [Fact SourcesAreSmoothSections] [Fact WeightPreservedByEquivariantMul] [Fact HasWeightBilinearRule] [Fact HasWeightMonotoneAndBoundedSections] [Fact HasWeightLinearityRules] [Fact UniformContDiffBoundComp] :
    Fact HasWeightWordSource := ⟨hasWeightWordSource⟩

end MonopoleEquations
