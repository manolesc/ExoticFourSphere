import ClassicalDifferentialTopology.ClassicalTopology.SingularHomology.RelativeSmallChains

universe w v u

noncomputable section

open CategoryTheory CategoryTheory.Limits Simplicial Opposite AlgebraicTopology

namespace ClassicalDifferentialTopology.ClassicalTopology.SingularHomology

open SingularSimplex

section

variable (C : Type u) [Category.{v} C] [Abelian C] [HasCoproducts.{w} C] (R : C)
  {A B X : TopCat.{w}} (i : A ⟶ B) (j : B ⟶ X) (ij : A ⟶ X) (hij : i ≫ j = ij)

include hij

lemma singularChainsMap_comp_of_eq : singularChainsMap C R i ≫ singularChainsMap C R j = singularChainsMap C R ij := by
  change ((singularChainComplexFunctor C).obj R).map i ≫ ((singularChainComplexFunctor C).obj R).map j =
    ((singularChainComplexFunctor C).obj R).map ij
  rw [← CategoryTheory.Functor.map_comp, hij]

abbrev tripleChainsInclusion : cokernel (singularChainsMap C R i) ⟶ cokernel (singularChainsMap C R ij) :=
  relativeSingularChainsMap C R i ij (𝟙 A) j (by rw [Category.id_comp, hij])

abbrev tripleChainsProjection : cokernel (singularChainsMap C R ij) ⟶ cokernel (singularChainsMap C R j) :=
  relativeSingularChainsMap C R ij j i (𝟙 X) (by rw [Category.comp_id, hij])

@[reassoc]
lemma cokernelProjection_comp_tripleChainsProjection :
    cokernel.π (singularChainsMap C R ij) ≫ tripleChainsProjection C R i j ij hij = cokernel.π (singularChainsMap C R j) := by
  rw [cokernelProj_comp_relativeSingularChainsMap]
  change ((singularChainComplexFunctor C).obj R).map (𝟙 X) ≫ _ = _
  rw [CategoryTheory.Functor.map_id, Category.id_comp]

@[reassoc]
lemma cokernelProjection_comp_tripleChainsInclusion :
    cokernel.π (singularChainsMap C R i) ≫ tripleChainsInclusion C R i j ij hij =
      singularChainsMap C R j ≫ cokernel.π (singularChainsMap C R ij) :=
  cokernelProj_comp_relativeSingularChainsMap C R _ _ _ _ _

@[reassoc]
lemma tripleChainsInclusion_comp_tripleChainsProjection : tripleChainsInclusion C R i j ij hij ≫ tripleChainsProjection C R i j ij hij = 0 := by
  apply coequalizer.hom_ext
  change cokernel.π _ ≫ _ = cokernel.π _ ≫ _
  rw [comp_zero, cokernelProjection_comp_tripleChainsInclusion_assoc, cokernelProjection_comp_tripleChainsProjection]
  exact cokernel.condition _

abbrev tripleShortComplex : ShortComplex (ChainComplex C ℕ) :=
  ShortComplex.mk _ _ (tripleChainsInclusion_comp_tripleChainsProjection C R i j ij hij)

variable {i j ij}

theorem tripleShortComplex_shortExact (hj : Function.Injective j) :
    (tripleShortComplex C R i j ij hij).ShortExact := by
  have hmj : Mono (singularChainsMap C R j) := mono_singularChainsMap_of_injective C R hj
  have haux : (ShortComplex.mk (singularChainsMap C R i)
      (singularChainsMap C R j ≫ cokernel.π (singularChainsMap C R ij))
      (by rw [← Category.assoc, singularChainsMap_comp_of_eq C R i j ij hij]; exact cokernel.condition _)).Exact := by
    rw [ShortComplex.exact_iff_exact_up_to_refinements]
    intro T x₂ hx₂
    have hex : (ShortComplex.mk (singularChainsMap C R ij) (cokernel.π (singularChainsMap C R ij))
        (cokernel.condition _)).Exact := ShortComplex.cokernelSequence_exact _
    obtain ⟨T', π, hπ, x₁, fac⟩ := hex.exact_up_to_refinements
      (x₂ ≫ singularChainsMap C R j) (by simpa only [Category.assoc] using hx₂)
    refine ⟨T', π, hπ, x₁, ?_⟩
    rw [← cancel_mono (singularChainsMap C R j), Category.assoc, fac]
    change x₁ ≫ singularChainsMap C R ij = (x₁ ≫ singularChainsMap C R i) ≫ singularChainsMap C R j
    rw [Category.assoc, singularChainsMap_comp_of_eq C R i j ij hij]
  refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
  · rw [ShortComplex.exact_iff_exact_up_to_refinements]
    intro T z hz
    have hz' : z ≫ tripleChainsProjection C R i j ij hij = 0 := hz
    obtain ⟨T', π, hπ, x, hx⟩ := surjective_up_to_refinements_of_epi (cokernel.π (singularChainsMap C R ij)) z
    have hx' : x ≫ cokernel.π (singularChainsMap C R j) = 0 := by
      rw [← cokernelProjection_comp_tripleChainsProjection C R i j ij hij, ← Category.assoc, ← hx, Category.assoc, hz', comp_zero]
    have hex : (ShortComplex.mk (singularChainsMap C R j) (cokernel.π (singularChainsMap C R j))
        (cokernel.condition _)).Exact := ShortComplex.cokernelSequence_exact _
    obtain ⟨T'', π', hπ', y, hy'⟩ := hex.exact_up_to_refinements x hx'
    refine ⟨T'', π' ≫ π, epi_comp _ _, y ≫ cokernel.π (singularChainsMap C R i), ?_⟩
    calc (π' ≫ π) ≫ z = π' ≫ (π ≫ z) := Category.assoc _ _ _
      _ = (π' ≫ x) ≫ cokernel.π (singularChainsMap C R ij) := by rw [hx, Category.assoc]
      _ = y ≫ singularChainsMap C R j ≫ cokernel.π (singularChainsMap C R ij) := by rw [hy', Category.assoc]
      _ = (y ≫ cokernel.π (singularChainsMap C R i)) ≫ tripleChainsInclusion C R i j ij hij := by
          rw [Category.assoc, cokernelProjection_comp_tripleChainsInclusion]
  · have he : tripleChainsInclusion C R i j ij hij =
        cokernel.desc (singularChainsMap C R i) (singularChainsMap C R j ≫ cokernel.π (singularChainsMap C R ij))
          (by rw [← Category.assoc, singularChainsMap_comp_of_eq C R i j ij hij]; exact cokernel.condition _) := by
      apply coequalizer.hom_ext
      change cokernel.π _ ≫ _ = cokernel.π _ ≫ _
      rw [cokernelProjection_comp_tripleChainsInclusion, cokernel.π_desc]
    change Mono (tripleChainsInclusion C R i j ij hij)
    rw [he]
    exact haux.mono_cokernelDesc
  · exact epi_of_epi_fac (cokernelProjection_comp_tripleChainsProjection C R i j ij hij)

variable (i j ij)

abbrev tripleHomologyInclusion (n : ℕ) : relativeSingularHomology C R i n ⟶ relativeSingularHomology C R ij n :=
  HomologicalComplex.homologyMap (tripleChainsInclusion C R i j ij hij) n

abbrev tripleHomologyProjection (n : ℕ) : relativeSingularHomology C R ij n ⟶ relativeSingularHomology C R j n :=
  HomologicalComplex.homologyMap (tripleChainsProjection C R i j ij hij) n

variable {i j ij}

abbrev tripleConnectingHom (hj : Function.Injective j) (n m : ℕ) (h : m + 1 = n) :
    relativeSingularHomology C R j n ⟶ relativeSingularHomology C R i m :=
  (tripleShortComplex_shortExact C R hij hj).δ n m (by simpa [ComplexShape.down_Rel] using h)

lemma tripleHomologyInclusion_comp_tripleHomologyProjection (n : ℕ) :
    tripleHomologyInclusion C R i j ij hij n ≫ tripleHomologyProjection C R i j ij hij n = 0 :=
  homologyMap_comp_eq_zero_of_comp_eq_zero C _ _ (tripleChainsInclusion_comp_tripleChainsProjection C R i j ij hij) n

theorem exact_tripleConnectingHom_tripleHomologyInclusion (hj : Function.Injective j) (n m : ℕ) (h : m + 1 = n) :
    (ShortComplex.mk (tripleConnectingHom C R hij hj n m h) (tripleHomologyInclusion C R i j ij hij m)
      ((tripleShortComplex_shortExact C R hij hj).δ_comp n m _)).Exact :=
  (tripleShortComplex_shortExact C R hij hj).homology_exact₁ n m _

theorem exact_tripleHomologyInclusion_tripleHomologyProjection (hj : Function.Injective j) (n : ℕ) :
    (ShortComplex.mk (tripleHomologyInclusion C R i j ij hij n) (tripleHomologyProjection C R i j ij hij n)
      (tripleHomologyInclusion_comp_tripleHomologyProjection C R hij n)).Exact :=
  (tripleShortComplex_shortExact C R hij hj).homology_exact₂ n

theorem exact_tripleHomologyProjection_tripleConnectingHom (hj : Function.Injective j) (n m : ℕ) (h : m + 1 = n) :
    (ShortComplex.mk (tripleHomologyProjection C R i j ij hij n) (tripleConnectingHom C R hij hj n m h)
      ((tripleShortComplex_shortExact C R hij hj).comp_δ n m _)).Exact :=
  (tripleShortComplex_shortExact C R hij hj).homology_exact₃ n m _

variable (i j ij) in
@[simps]
def pairToTripleShortComplex : pairShortComplex C R j ⟶ tripleShortComplex C R i j ij hij where
  τ₁ := cokernel.π (singularChainsMap C R i)
  τ₂ := cokernel.π (singularChainsMap C R ij)
  τ₃ := 𝟙 _
  comm₁₂ := by exact cokernelProjection_comp_tripleChainsInclusion C R i j ij hij
  comm₂₃ := by exact (cokernelProjection_comp_tripleChainsProjection C R i j ij hij).trans (Category.comp_id _).symm

theorem pairConnectingHom_comp_toRelativeSingularHomology (hj : Function.Injective j) (n m : ℕ) (h : m + 1 = n) :
    pairConnectingHom C R j hj n m h ≫ toRelativeSingularHomology C R i m = tripleConnectingHom C R hij hj n m h := by
  have hnat := HomologicalComplex.HomologySequence.δ_naturality (pairToTripleShortComplex C R i j ij hij)
    (pairShortComplex_shortExact C R j hj) (tripleShortComplex_shortExact C R hij hj) n m
    (by simpa [ComplexShape.down_Rel] using h)
  dsimp only [pairToTripleShortComplex] at hnat
  erw [HomologicalComplex.homologyMap_id, Category.id_comp] at hnat
  exact hnat

@[reassoc]
lemma toRelativeSingularHomology_comp_tripleHomologyProjection (n : ℕ) :
    toRelativeSingularHomology C R ij n ≫ tripleHomologyProjection C R i j ij hij n = toRelativeSingularHomology C R j n := by
  have h := congrArg (HomologicalComplex.homologyMap · n) (cokernelProjection_comp_tripleChainsProjection C R i j ij hij)
  simp only [HomologicalComplex.homologyMap_comp] at h
  exact h

end

end ClassicalDifferentialTopology.ClassicalTopology.SingularHomology
