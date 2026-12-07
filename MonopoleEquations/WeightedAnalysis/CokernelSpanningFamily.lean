import MonopoleEquations.WeightedAnalysis.AlgebraicWellPosedness
import MonopoleEquations.ThickenedFiniteIndexSystems.SurjectivityNearCompactSet
open scoped Topology ContDiff
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace CokernelSpanningFamily
open ParametrizedGaugeSystem

section
variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

def augmentedOperator (D : X →L[ℝ] Y) {n : ℕ} (w : Fin n → Y) : X × RealCoordinateSpace n →L[ℝ] Y :=
  D.comp (ContinuousLinearMap.fst ℝ X (RealCoordinateSpace n)) +
    ∑ j, ((EuclideanSpace.proj j : RealCoordinateSpace n →L[ℝ] ℝ).comp (ContinuousLinearMap.snd ℝ X (RealCoordinateSpace n))).smulRight (w j)

theorem augmentedOperator_apply (D : X →L[ℝ] Y) {n : ℕ} (w : Fin n → Y) (v : X) (c : RealCoordinateSpace n) :
    augmentedOperator D w (v, c) = D v + ∑ j, c j • w j := by
  simp [augmentedOperator]

theorem exists_eq_add_sum_iff_surjective (D : X →L[ℝ] Y) {n : ℕ} (w : Fin n → Y) :
    (∀ y, ∃ (v : X) (c : RealCoordinateSpace n), y = D v + ∑ j, c j • w j) ↔ Function.Surjective (augmentedOperator D w) := by
  constructor
  · intro h y
    obtain ⟨v, c, hy⟩ := h y
    exact ⟨(v, c), by rw [augmentedOperator_apply, hy]⟩
  · intro h y
    obtain ⟨⟨v, c⟩, hy⟩ := h y
    exact ⟨v, c, by rw [← hy, augmentedOperator_apply]⟩

theorem exists_eq_add_sum_iff_range_sup_span_eq_top (D : X →L[ℝ] Y) {n : ℕ} (w : Fin n → Y) :
    (∀ y, ∃ (v : X) (c : RealCoordinateSpace n), y = D v + ∑ j, c j • w j) ↔
      (D : X →ₗ[ℝ] Y).range ⊔ Submodule.span ℝ (Set.range w) = ⊤ := by
  constructor
  · intro h
    refine eq_top_iff.2 fun y _ => ?_
    obtain ⟨v, c, rfl⟩ := h y
    exact Submodule.add_mem _ (Submodule.mem_sup_left ⟨v, rfl⟩) (Submodule.mem_sup_right
      (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)))
  · intro hsp y
    have hy : y ∈ (D : X →ₗ[ℝ] Y).range ⊔ Submodule.span ℝ (Set.range w) := by
      rw [hsp]; exact Submodule.mem_top
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hy
    obtain ⟨h, rfl⟩ := LinearMap.mem_range.1 ha
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hb
    exact ⟨h, WithLp.toLp 2 c, by simp⟩

theorem continuousOn_augmentedOperator {Z : Type} [TopologicalSpace Z] {n : ℕ} (D : Z → X →L[ℝ] Y) (w : Fin n → Z → Y)
    (s : Set Z) (hD : ContinuousOn D s) (hw : ∀ j, ContinuousOn (w j) s) :
    ContinuousOn (fun z => augmentedOperator (D z) (fun j => w j z)) s := by
  unfold augmentedOperator
  refine (hD.clm_comp continuousOn_const).add ?_
  refine continuousOn_finsetSum _ fun j _ => ?_
  exact (ContinuousLinearMap.smulRightL ℝ _ _ _).continuous.comp_continuousOn (hw j)

end

section
variable {X Y L L' G : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [NormedAddCommGroup L] [NormedSpace ℝ L]
  [CompleteSpace L] [NormedAddCommGroup L'] [NormedSpace ℝ L'] [CompleteSpace L'] [Group G]

def SpansCokernel (𝒢 : ParametrizedGaugeSystem X Y L L' G) (t : ℝ) (x : X) {n : ℕ} (w : Fin n → ℝ → X → Y) : Prop :=
  ∀ y, ∃ (v : X) (c : RealCoordinateSpace n), y = 𝒢.linearizedEquation t x v + ∑ j, c j • w j t x

theorem spansCokernel_action [Fact OrbitDirectionsEquivariant] (𝒢 : ParametrizedGaugeSystem X Y L L' G) (hV : 𝒢.IsAdmissible) {t : ℝ} {x : X}
    (hx : (t, x) ∈ 𝒢.domain) {n : ℕ} (w : Fin n → ℝ → X → Y) (hw : ∀ j, 𝒢.IsEquivariantPerturbation 𝒢.domain (w j))
    (h : SpansCokernel 𝒢 t x w) (g : G) : SpansCokernel 𝒢 t (𝒢.action t g x) w := by
  have hT := (((Fact.out : OrbitDirectionsEquivariant) X Y L L' G 𝒢 hV).2.2.2.2 t x hx).2 g |>.2
  have key : ∀ v, 𝒢.linearizedEquation t (𝒢.action t g x) v = 𝒢.equationAction g (𝒢.linearizedEquation t x ((𝒢.configurationAction g).symm v)) := by
    intro v
    have h1 := congrArg (fun A : X →L[ℝ] Y × L' => (A v).1) hT
    simpa [ParametrizedGaugeSystem.deformationOperator, conjugate] using h1
  intro y
  obtain ⟨v, c, hy⟩ := h ((𝒢.equationAction g).symm y)
  refine ⟨𝒢.configurationAction g v, c, ?_⟩
  rw [key]
  simp only [ContinuousLinearEquiv.symm_apply_apply, fun j => (hw j).apply_action_eq t x g hx]
  have := congrArg (𝒢.equationAction g) hy
  simp only [ContinuousLinearEquiv.apply_symm_apply] at this
  rw [this, map_add, map_sum]
  simp [map_smul]

theorem isOpen_setOf_spansCokernel [Fact OrbitDirectionsEquivariant] (𝒢 : ParametrizedGaugeSystem X Y L L' G) (hV : 𝒢.IsAdmissible) (t : ℝ) {n : ℕ}
    (w : Fin n → ℝ → X → Y) (hw : ∀ j, 𝒢.IsEquivariantPerturbation 𝒢.domain (w j)) :
    IsOpen {x | (t, x) ∈ 𝒢.domain ∧ SpansCokernel 𝒢 t x w} := by
  have hc : Continuous fun x : X => (t, x) := continuous_const.prodMk continuous_id
  have hs : IsOpen {x : X | (t, x) ∈ 𝒢.domain} := hV.isOpen_domain.preimage hc
  have hT := ((Fact.out : OrbitDirectionsEquivariant) X Y L L' G 𝒢 hV).2.2.2.1
  have hD : ContinuousOn (fun x => 𝒢.linearizedEquation t x) {x : X | (t, x) ∈ 𝒢.domain} := by
    have h1 : ContinuousOn (fun x : X => 𝒢.deformationOperator t x) {x : X | (t, x) ∈ 𝒢.domain} :=
      hT.comp hc.continuousOn fun x hx => hx
    refine ((continuousOn_const (c := ContinuousLinearMap.fst ℝ Y L')).clm_comp h1).congr
      fun x _ => ?_
    simp [ParametrizedGaugeSystem.deformationOperator]
  have hW : ∀ j, ContinuousOn (fun x => w j t x) {x : X | (t, x) ∈ 𝒢.domain} := fun j =>
    (hw j).contDiffOn.continuousOn.comp hc.continuousOn fun x hx => hx
  have hA := continuousOn_augmentedOperator (fun x => 𝒢.linearizedEquation t x) (fun j x => w j t x) _ hD hW
  have hop : IsOpen {S : X × RealCoordinateSpace n →L[ℝ] Y | Function.Surjective S} :=
    isOpen_iff_mem_nhds.2 fun S hS => SurjectiveThickeningExistence.eventually_surjective_nhds S hS
  have := hA.isOpen_inter_preimage hs hop
  convert this using 1
  ext x
  exact and_congr Iff.rfl (exists_eq_add_sum_iff_surjective (𝒢.linearizedEquation t x) fun j => w j t x)

theorem spansCokernel_of_subfamily (𝒢 : ParametrizedGaugeSystem X Y L L' G) {t : ℝ} {x : X} {α : Type} (σ : α → ℝ → X → Y) {n m : ℕ}
    (a : Fin n → α) (b : Fin m → α) (hab : ∀ j, ∃ k, b k = a j)
    (h : SpansCokernel 𝒢 t x fun j => σ (a j)) : SpansCokernel 𝒢 t x fun k => σ (b k) := by
  unfold SpansCokernel at *
  rw [exists_eq_add_sum_iff_range_sup_span_eq_top] at *
  refine eq_top_iff.2 ?_
  rw [← h]
  refine sup_le_sup le_rfl (Submodule.span_mono ?_)
  rintro _ ⟨j, rfl⟩
  obtain ⟨k, hk⟩ := hab j
  exact ⟨k, by simp [hk]⟩

theorem exists_finite_family_spansCokernel_of_isCompact [Fact OrbitDirectionsEquivariant] [Fact OperationsPreserveAdmissibility] [Fact OrbitZeroSetCompactIffCompactLift] (𝒢 : ParametrizedGaugeSystem X Y L L' G) (hV : 𝒢.IsAdmissible) (t : ℝ)
    (α : Type) (σ : α → ℝ → X → Y) (hK : IsCompact (𝒢.orbitZeroSetOn {t})) (hσ : ∀ a, 𝒢.IsEquivariantPerturbation 𝒢.domain (σ a))
    (hsp : ∀ x, (t, x) ∈ 𝒢.zeroSet → ∃ (γ : G) (n : ℕ) (a : Fin n → α), ∀ y, ∃ (v : X) (c : RealCoordinateSpace n),
      y = 𝒢.linearizedEquation t (𝒢.action t γ x) v + ∑ j, c j • σ (a j) t (𝒢.action t γ x)) :
    ∃ (n : ℕ) (a : Fin n → α), ∀ x, (t, x) ∈ 𝒢.zeroSet → ∀ y, ∃ (v : X) (c : RealCoordinateSpace n),
      y = 𝒢.linearizedEquation t x v + ∑ j, c j • σ (a j) t x := by
  have hW : 𝒢.IsWeaklyAdmissible := ((Fact.out : OperationsPreserveAdmissibility) X Y L L' G 𝒢 hV).1
  obtain ⟨K, hKc, hKZ, hKall⟩ :=
    ((Fact.out : OrbitZeroSetCompactIffCompactLift) X Y L L' G 𝒢 hW {t} isCompact_singleton).1.1 hK
  have loc : ∀ x, (t, x) ∈ 𝒢.zeroSet → ∃ (n : ℕ) (a : Fin n → α), SpansCokernel 𝒢 t x fun j => σ (a j) := by
    intro x hx
    obtain ⟨γ, n, a, h⟩ := hsp x hx
    have hx' : (t, 𝒢.action t γ x) ∈ 𝒢.domain := hV.act_mem_domain t x γ hx.1
    have h2 := spansCokernel_action 𝒢 hV hx' _ (fun j => hσ (a j)) h γ⁻¹
    rw [← hV.act_mul, inv_mul_cancel, hV.act_one] at h2
    exact ⟨n, a, h2⟩
  choose n a ha using loc
  have hK'Z : ∀ x ∈ Prod.snd '' K, (t, x) ∈ 𝒢.zeroSet := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨hzZ, hzt⟩ := hKZ hz
    have e : z = (t, z.2) := Prod.ext hzt rfl
    rw [← e]; exact hzZ
  set N : Prod.snd '' K → ℕ := fun i => n i.1 (hK'Z i.1 i.2) with hN
  set A : ∀ i : Prod.snd '' K, Fin (N i) → α := fun i => a i.1 (hK'Z i.1 i.2) with hA
  obtain ⟨s, hs⟩ := (hKc.image continuous_snd).elim_finite_subcover
    (fun i : Prod.snd '' K => {x | (t, x) ∈ 𝒢.domain ∧ SpansCokernel 𝒢 t x fun j => σ (A i j)})
    (fun i => isOpen_setOf_spansCokernel 𝒢 hV t _ fun j => hσ _)
    (fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, (hK'Z x hx).1, ha x (hK'Z x hx)⟩)
  let ι := Σ i : s, Fin (N i.1)
  let b : ι → α := fun p => A p.1.1 p.2
  let e := Fintype.equivFin ι
  refine ⟨Fintype.card ι, fun k => b (e.symm k), fun x hx => ?_⟩
  obtain ⟨g, hg⟩ := hKall (t, x) ⟨hx, rfl⟩
  have hgx : 𝒢.action t g x ∈ Prod.snd '' K := ⟨_, hg, rfl⟩
  obtain ⟨i, hi, hgi⟩ := mem_iUnion₂.1 (hs hgx)
  have h1 : SpansCokernel 𝒢 t (𝒢.action t g x) fun k => σ (b (e.symm k)) :=
    spansCokernel_of_subfamily 𝒢 σ (A i) (fun k => b (e.symm k)) (fun j => ⟨e ⟨⟨i, hi⟩, j⟩, by simp [b]⟩) hgi.2
  have h2 := spansCokernel_action 𝒢 hV hgi.1 _ (fun k => hσ _) h1 g⁻¹
  rw [← hV.act_mul, inv_mul_cancel, hV.act_one] at h2
  exact h2

end
end CokernelSpanningFamily

theorem finiteSubfamilySpans [Fact OrbitDirectionsEquivariant] [Fact OperationsPreserveAdmissibility] [Fact OrbitZeroSetCompactIffCompactLift] : FiniteSubfamilySpans := by
  intro X Y L L' G _ _ _ _ _ _ _ _ _ _ _ _ _ 𝒢 hV t α σ hK hσ hsp
  exact CokernelSpanningFamily.exists_finite_family_spansCokernel_of_isCompact 𝒢 hV t α σ hK hσ hsp

instance instFactFiniteSubfamilySpans [Fact OrbitDirectionsEquivariant] [Fact OperationsPreserveAdmissibility] [Fact OrbitZeroSetCompactIffCompactLift] :
    Fact FiniteSubfamilySpans := ⟨finiteSubfamilySpans⟩

end MonopoleEquations
