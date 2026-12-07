import ClassicalDifferentialTopology.ClassicalTopology.CriticalPointTheory.CWCellAttachment

open scoped Topology Manifold ContDiff
open Set Filter Metric Function Module
open ClassicalDifferentialTopology.ClassicalTopology.VectorFieldFlow (sublevelSet mem_sublevelSet exists_sublevelSetHomeomorph_of_not_isCriticalPoint)

noncomputable section

universe u w

namespace ClassicalDifferentialTopology.ClassicalTopology.CriticalPointTheory

namespace CWComplex

def CellAttachmentAddsCWCell : Prop :=
  ∀ {Z : Type u} [TopologicalSpace Z] {A e : Set Z} {n : ℕ} (_h : CellAttachingData Z A e n)
    {K : Type w} [TopologicalSpace K] [T2Space K] [Topology.CWComplex (univ : Set K)]
    [Topology.RelCWComplex.Finite (univ : Set K)] (_f : ContinuousMap.HomotopyEquiv A K),
    ∃ (K' : Type w) (_ : TopologicalSpace K') (_ : T2Space K') (_ : Topology.CWComplex (univ : Set K'))
      (_ : Topology.RelCWComplex.Finite (univ : Set K')),
      Nonempty (ContinuousMap.HomotopyEquiv Z K') ∧
        ∀ m : ℕ, Nat.card (Topology.RelCWComplex.cell (univ : Set K') m)
          = Nat.card (Topology.RelCWComplex.cell (univ : Set K) m) + (if m = n then 1 else 0)

def HasFiniteCWTypeWithCellCount (Z : Type u) [TopologicalSpace Z] (c : ℕ → ℕ) : Prop :=
  ∃ (K : Type u) (_ : TopologicalSpace K) (_ : T2Space K) (_ : Topology.CWComplex (univ : Set K))
    (_ : Topology.RelCWComplex.Finite (univ : Set K)),
    Nonempty (ContinuousMap.HomotopyEquiv Z K) ∧
      ∀ m : ℕ, Nat.card (Topology.RelCWComplex.cell (univ : Set K) m) = c m

variable {Z Z' : Type u} [TopologicalSpace Z] [TopologicalSpace Z'] {c c' : ℕ → ℕ}

lemma card_cell_univ_pempty (m : ℕ) :
    Nat.card (Topology.RelCWComplex.cell (univ : Set PEmpty.{u + 1}) m) = 0 :=
  (Nat.card_of_isEmpty : Nat.card PEmpty.{u + 1} = 0)

variable (Z) in
lemma HasFiniteCWTypeWithCellCount.of_isEmpty [IsEmpty Z] : HasFiniteCWTypeWithCellCount Z fun _ => 0 :=
  ⟨PEmpty.{u + 1}, inferInstance, inferInstance, inferInstance, inferInstance,
    ⟨(Homeomorph.empty : Z ≃ₜ PEmpty.{u + 1}).toHomotopyEquiv⟩, card_cell_univ_pempty⟩

lemma HasFiniteCWTypeWithCellCount.of_homotopyEquiv (h : HasFiniteCWTypeWithCellCount Z c)
    (e : ContinuousMap.HomotopyEquiv Z' Z) : HasFiniteCWTypeWithCellCount Z' c := by
  obtain ⟨K, t, t2, cw, fin, ⟨g⟩, hc⟩ := h
  exact ⟨K, t, t2, cw, fin, ⟨e.trans g⟩, hc⟩

lemma HasFiniteCWTypeWithCellCount.congr_cellCount (h : HasFiniteCWTypeWithCellCount Z c) (hc : ∀ m, c m = c' m) :
    HasFiniteCWTypeWithCellCount Z c' := by
  obtain ⟨K, t, t2, cw, fin, hne, h⟩ := h
  exact ⟨K, t, t2, cw, fin, hne, fun m => (h m).trans (hc m)⟩

lemma CellAttachmentAddsCWCell.hasFiniteCWTypeWithCellCount (h2 : CellAttachmentAddsCWCell.{u, u})
    {A e : Set Z} {n : ℕ} (att : CellAttachingData Z A e n) (hA : HasFiniteCWTypeWithCellCount ↥A c) :
    HasFiniteCWTypeWithCellCount Z fun m => c m + if m = n then 1 else 0 := by
  obtain ⟨K, t, t2, cw, fin, ⟨g⟩, hc⟩ := hA
  obtain ⟨K', t', t2', cw', fin', hne, hc'⟩ := h2 att g
  exact ⟨K', t', t2', cw', fin', hne, fun m => by rw [hc' m, hc m]⟩

end CWComplex

open CWComplex

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M] {f : M → ℝ}

def criticalPointsOfIndexBelow (I : ModelWithCorners ℝ E H) [I.Boundaryless] (f : M → ℝ) (a : ℝ) (m : ℕ) : Set M :=
  {q | IsCriticalPoint I f q ∧ f q < a ∧ negativeIndex (secondDeriv I f q) = m}

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [CompactSpace M] in
lemma criticalPointsOfIndexBelow_subset (a : ℝ) (m : ℕ) :
    criticalPointsOfIndexBelow I f a m ⊆ {q | IsCriticalPoint I f q ∧ f q < a} := fun _ hq => ⟨hq.1, hq.2.1⟩

theorem hasFiniteCWTypeWithCellCount_sublevelSet (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hM : HasNondegenerateCriticalPoints I f)
    (hinj : HasNondegenerateCriticalPoints.InjOnCriticalPoints I f) (h2 : CellAttachmentAddsCWCell.{u, u}) :
    ∀ (n : ℕ) (a : ℝ), (∀ q, IsCriticalPoint I f q → f q ≠ a) →
      {q | IsCriticalPoint I f q ∧ f q < a}.ncard ≤ n →
        HasFiniteCWTypeWithCellCount ↥(sublevelSet f a) fun m => (criticalPointsOfIndexBelow I f a m).ncard := by
  have hS : {x | IsCriticalPoint I f x}.Finite := hM.finite_setOf_isCriticalPoint (hf.of_le ENat.LEInfty.out)
  have hempty : ∀ a : ℝ, (∀ q, IsCriticalPoint I f q → f q ≠ a) →
      {q | IsCriticalPoint I f q ∧ f q < a} = ∅ →
        HasFiniteCWTypeWithCellCount ↥(sublevelSet f a) fun m => (criticalPointsOfIndexBelow I f a m).ncard := by
    intro a hreg hT
    have h0 : sublevelSet f a = ∅ :=
      sublevelSet_eq_empty_of_forall_not_lt hf hreg fun q hq hlt =>
        (eq_empty_iff_forall_notMem.1 hT) q ⟨hq, hlt⟩
    haveI : IsEmpty ↥(sublevelSet f a) := isEmpty_coe_sort.2 h0
    refine (HasFiniteCWTypeWithCellCount.of_isEmpty _).congr_cellCount fun m => ?_
    rw [eq_empty_of_subset_empty (hT ▸ criticalPointsOfIndexBelow_subset a m : criticalPointsOfIndexBelow I f a m ⊆ ∅), ncard_empty]
  intro n
  induction n with
  | zero =>
    intro a hreg hcard
    exact hempty a hreg ((ncard_eq_zero (hS.subset fun q hq => hq.1)).1 (Nat.le_zero.1 hcard))
  | succ n ih =>
    intro a hreg hcard
    by_cases hT : {q | IsCriticalPoint I f q ∧ f q < a} = ∅
    · exact hempty a hreg hT
    have hfin : {q | IsCriticalPoint I f q ∧ f q < a}.Finite := hS.subset fun q hq => hq.1
    obtain ⟨p, ⟨hp, hpa⟩, hmax⟩ :=
      exists_max_image _ f hfin (nonempty_iff_ne_empty.2 hT)
    obtain ⟨ε₀, hε₀, hstep⟩ := exists_cell_attachment hf hp (hM p hp)
    have hS' : ({x | IsCriticalPoint I f x} \ {p}).Finite := hS.diff
    have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioi (0 : ℝ) ∧ ε ≤ ε₀ ∧ f p + ε < a ∧
        ∀ q ∈ {x | IsCriticalPoint I f x} \ {p}, ε < |f q - f p| := by
      refine eventually_mem_nhdsWithin.and (Eventually.and ?_ (Eventually.and ?_ ?_))
      · exact (eventually_le_nhds hε₀).filter_mono nhdsWithin_le_nhds
      · have hc : (0 : ℝ) < a - f p := by linarith
        exact ((eventually_lt_nhds hc).filter_mono nhdsWithin_le_nhds).mono fun ε hε => by linarith
      · refine hS'.eventually_all.2 fun q hq => ?_
        have hne : f q ≠ f p := fun h => hq.2 (hinj hq.1 hp h)
        have hpos : 0 < |f q - f p| := abs_pos.2 (sub_ne_zero.2 hne)
        exact (eventually_lt_nhds hpos).filter_mono nhdsWithin_le_nhds
    obtain ⟨ε, hε, hεε₀, hεa, hεS⟩ := hev.exists
    rw [mem_Ioi] at hε
    have hbelow : ∀ q, IsCriticalPoint I f q → f q < a → q ≠ p → f q < f p - ε := by
      intro q hq hqa hqp
      have h1 := hεS q ⟨hq, hqp⟩
      have h2 : f q ≤ f p := hmax q ⟨hq, hqa⟩
      rw [abs_of_nonpos (by linarith)] at h1
      linarith
    have honly : ∀ x, IsCriticalPoint I f x → f x ∈ Icc (f p - ε) (f p + ε) → x = p := by
      intro x hx hxI
      by_contra hxp
      have h1 := hεS x ⟨hx, hxp⟩
      have h2 : |f x - f p| ≤ ε := abs_sub_le_iff.2 ⟨by linarith [hxI.2], by linarith [hxI.1]⟩
      linarith
    obtain ⟨e, he, ⟨χ, hχ⟩, ⟨G, -⟩⟩ := hstep ε hε hεε₀ honly
    have hreg' : ∀ q, IsCriticalPoint I f q → f q ≠ f p - ε := by
      intro q hq h
      by_cases hqp : q = p
      · subst hqp; linarith
      · have := hεS q ⟨hq, hqp⟩
        rw [h, sub_sub_cancel_left, abs_neg, abs_of_pos hε] at this
        exact lt_irrefl _ this
    have hcard' : {q | IsCriticalPoint I f q ∧ f q < f p - ε}.ncard ≤ n := by
      have hsub : {q | IsCriticalPoint I f q ∧ f q < f p - ε} ⊂ {q | IsCriticalPoint I f q ∧ f q < a} := by
        refine ⟨fun q hq => ⟨hq.1, by linarith [hq.2]⟩, fun hle => ?_⟩
        have := (hle ⟨hp, hpa⟩).2
        linarith
      have := ncard_lt_ncard hsub hfin
      omega
    have hK := ih (f p - ε) hreg' hcard'
    have hB : IsClosed (sublevelSet f (f p - ε)) := isClosed_le hf.continuous continuous_const
    have hA := hK.of_homotopyEquiv
      (CWComplex.Homeomorph.preimageValOfSubset
        (subset_union_left : sublevelSet f (f p - ε) ⊆ sublevelSet f (f p - ε) ∪ e)).toHomotopyEquiv
    have hZ := h2.hasFiniteCWTypeWithCellCount (cellAttachmentOfUnion hB he χ hχ) hA
    have hplus := hZ.of_homotopyEquiv G.symm
    have hcrit : ∀ x, f x ∈ Icc (f p + ε) a → ¬ IsCriticalPoint I f x := by
      intro x hxI hx
      have hlt : f x < a := lt_of_le_of_ne hxI.2 (hreg x hx)
      have := hmax x ⟨hx, hlt⟩
      linarith [hxI.1]
    obtain ⟨⟨φ⟩, -⟩ := exists_sublevelSetHomeomorph_of_not_isCriticalPoint hf hεa.le hcrit
    refine (hplus.of_homotopyEquiv φ.toHomotopyEquiv).congr_cellCount fun m => ?_
    have hsub : criticalPointsOfIndexBelow I f (f p - ε) m ⊆ criticalPointsOfIndexBelow I f a m :=
      fun q hq => ⟨hq.1, by linarith [hq.2.1], hq.2.2⟩
    have hsup : criticalPointsOfIndexBelow I f a m ⊆ insert p (criticalPointsOfIndexBelow I f (f p - ε) m) := by
      intro q hq
      by_cases hqp : q = p
      · exact Or.inl hqp
      · exact Or.inr ⟨hq.1, hbelow q hq.1 hq.2.1 hqp, hq.2.2⟩
    have hpnot : p ∉ criticalPointsOfIndexBelow I f (f p - ε) m := fun h => by linarith [h.2.1]
    have hfin' : (criticalPointsOfIndexBelow I f (f p - ε) m).Finite := hS.subset fun q hq => hq.1
    by_cases hm : m = negativeIndex (secondDeriv I f p)
    · have hpin : p ∈ criticalPointsOfIndexBelow I f a m := ⟨hp, hpa, hm.symm⟩
      have heq : criticalPointsOfIndexBelow I f a m = insert p (criticalPointsOfIndexBelow I f (f p - ε) m) :=
        hsup.antisymm (insert_subset hpin hsub)
      rw [heq, ncard_insert_of_notMem hpnot hfin', if_pos hm]
    · have hpnot' : p ∉ criticalPointsOfIndexBelow I f a m := fun h => hm h.2.2.symm
      have heq : criticalPointsOfIndexBelow I f a m = criticalPointsOfIndexBelow I f (f p - ε) m := by
        refine Subset.antisymm (fun q hq => (hsup hq).resolve_left ?_) hsub
        rintro rfl
        exact hpnot' hq
      rw [heq, if_neg hm, add_zero]

theorem exists_finiteCW_homotopyEquiv_of_cellAttachment (h2 : CellAttachmentAddsCWCell.{u, u})
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hM : HasNondegenerateCriticalPoints I f) (hinj : HasNondegenerateCriticalPoints.InjOnCriticalPoints I f) :
    ∃ (K : Type u) (_ : TopologicalSpace K) (_ : T2Space K) (_ : Topology.CWComplex (univ : Set K))
      (_ : Topology.RelCWComplex.Finite (univ : Set K)),
      Nonempty (ContinuousMap.HomotopyEquiv M K) ∧
        ∀ m : ℕ, Nat.card (Topology.RelCWComplex.cell (univ : Set K) m)
          = {p | IsCriticalPoint I f p ∧ negativeIndex (secondDeriv I f p) = m}.ncard := by
  obtain ⟨B, hB⟩ : ∃ B : ℝ, ∀ x : M, f x ≤ B := by
    rcases isEmpty_or_nonempty M with hM0 | hM0
    · exact ⟨0, fun x => (IsEmpty.false x).elim⟩
    · obtain ⟨m, -, hm⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hf.continuous.continuousOn
      exact ⟨f m, fun x => hm (mem_univ x)⟩
  have hS : {x | IsCriticalPoint I f x}.Finite := hM.finite_setOf_isCriticalPoint (hf.of_le ENat.LEInfty.out)
  have hreg : ∀ q, IsCriticalPoint I f q → f q ≠ B + 1 := fun q _ h => by linarith [hB q]
  have hcard : {q | IsCriticalPoint I f q ∧ f q < B + 1}.ncard ≤ {x | IsCriticalPoint I f x}.ncard :=
    ncard_le_ncard (fun q hq => hq.1) hS
  have h := hasFiniteCWTypeWithCellCount_sublevelSet hf hM hinj h2 _ (B + 1) hreg hcard
  have huniv : sublevelSet f (B + 1) = univ :=
    eq_univ_of_forall fun x => show f x ≤ B + 1 by linarith [hB x]
  have h' := (h.of_homotopyEquiv
    ((Homeomorph.Set.univ M).symm.trans (Homeomorph.setCongr huniv).symm).toHomotopyEquiv).congr_cellCount
    (c' := fun m => {p | IsCriticalPoint I f p ∧ negativeIndex (secondDeriv I f p) = m}.ncard) fun m => by
      simp only [criticalPointsOfIndexBelow]
      congr 1
      ext q
      exact ⟨fun hq => ⟨hq.1, hq.2.2⟩, fun hq => ⟨hq.1, by linarith [hB q], hq.2⟩⟩
  exact h'

variable (I) in
theorem exists_nondegenerate_finiteCW_homotopyEquiv_of_cellAttachment (h2 : CellAttachmentAddsCWCell.{u, u}) :
    ∃ f : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ f ∧ HasNondegenerateCriticalPoints I f ∧ HasNondegenerateCriticalPoints.InjOnCriticalPoints I f ∧
      ∃ (K : Type u) (_ : TopologicalSpace K) (_ : T2Space K) (_ : Topology.CWComplex (univ : Set K))
        (_ : Topology.RelCWComplex.Finite (univ : Set K)),
        Nonempty (ContinuousMap.HomotopyEquiv M K) ∧
          ∀ m : ℕ, Nat.card (Topology.RelCWComplex.cell (univ : Set K) m)
            = {p | IsCriticalPoint I f p ∧ negativeIndex (secondDeriv I f p) = m}.ncard := by
  obtain ⟨f, hf, hM, hinj⟩ := exists_contMDiff_hasNondegenerateCriticalPoints_injOn I (M := M)
  exact ⟨f, hf, hM, hinj, exists_finiteCW_homotopyEquiv_of_cellAttachment h2 hf hM hinj⟩

end

end ClassicalDifferentialTopology.ClassicalTopology.CriticalPointTheory

end
