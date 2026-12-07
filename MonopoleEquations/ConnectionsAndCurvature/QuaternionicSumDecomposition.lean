import MonopoleEquations.ConnectionsAndCurvature.SubrepresentationRestriction
open scoped Quaternion RealInnerProductSpace ContDiff
noncomputable section
namespace MonopoleEquations
namespace QuaternionicSumDecomposition

section
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

def inlCLM : QuaternionInnerProductSpace ι →L[ℝ] QuaternionInnerProductSpace (ι ⊕ κ) := LinearMap.toContinuousLinearMap
  { toFun := QuaternionInnerProductSpace.inl
    map_add' := fun x y => by
      ext1 i; rcases i with i | i <;> simp [QuaternionInnerProductSpace.inl]
    map_smul' := fun c x => by
      ext1 i; rcases i with i | i <;> simp [QuaternionInnerProductSpace.inl] }
def inrCLM : QuaternionInnerProductSpace κ →L[ℝ] QuaternionInnerProductSpace (ι ⊕ κ) := LinearMap.toContinuousLinearMap
  { toFun := QuaternionInnerProductSpace.inr
    map_add' := fun x y => by
      ext1 i; rcases i with i | i <;> simp [QuaternionInnerProductSpace.inr]
    map_smul' := fun c x => by
      ext1 i; rcases i with i | i <;> simp [QuaternionInnerProductSpace.inr] }
def projLeftCLM : QuaternionInnerProductSpace (ι ⊕ κ) →L[ℝ] QuaternionInnerProductSpace ι := LinearMap.toContinuousLinearMap
  { toFun := fun w => WithLp.toLp 2 fun i => w (.inl i)
    map_add' := fun x y => by ext1 i; simp
    map_smul' := fun c x => by ext1 i; simp }
def projRightCLM : QuaternionInnerProductSpace (ι ⊕ κ) →L[ℝ] QuaternionInnerProductSpace κ := LinearMap.toContinuousLinearMap
  { toFun := fun w => WithLp.toLp 2 fun i => w (.inr i)
    map_add' := fun x y => by ext1 i; simp
    map_smul' := fun c x => by ext1 i; simp }

@[simp] theorem inlCLM_apply (v : QuaternionInnerProductSpace ι) : (inlCLM v : QuaternionInnerProductSpace (ι ⊕ κ)) = QuaternionInnerProductSpace.inl v := rfl
@[simp] theorem inrCLM_apply (v : QuaternionInnerProductSpace κ) : (inrCLM v : QuaternionInnerProductSpace (ι ⊕ κ)) = QuaternionInnerProductSpace.inr v := rfl
@[simp] theorem projLeftCLM_apply (w : QuaternionInnerProductSpace (ι ⊕ κ)) (i : ι) : projLeftCLM w i = w (.inl i) := rfl
@[simp] theorem projRightCLM_apply (w : QuaternionInnerProductSpace (ι ⊕ κ)) (i : κ) : projRightCLM w i = w (.inr i) := rfl

theorem inner_inl_eq_inner_projLeftCLM (v : QuaternionInnerProductSpace ι) (w : QuaternionInnerProductSpace (ι ⊕ κ)) : ⟪(QuaternionInnerProductSpace.inl v : QuaternionInnerProductSpace (ι ⊕ κ)), w⟫ = ⟪v, projLeftCLM w⟫ := by
  simp [PiLp.inner_apply, Fintype.sum_sum_type, QuaternionInnerProductSpace.inl]
theorem inner_inr_eq_inner_projRightCLM (v : QuaternionInnerProductSpace κ) (w : QuaternionInnerProductSpace (ι ⊕ κ)) : ⟪(QuaternionInnerProductSpace.inr v : QuaternionInnerProductSpace (ι ⊕ κ)), w⟫ = ⟪v, projRightCLM w⟫ := by
  simp [PiLp.inner_apply, Fintype.sum_sum_type, QuaternionInnerProductSpace.inr]
theorem projLeftCLM_inl (v : QuaternionInnerProductSpace ι) : projLeftCLM (QuaternionInnerProductSpace.inl v : QuaternionInnerProductSpace (ι ⊕ κ)) = v := by
  ext1 i; simp [QuaternionInnerProductSpace.inl]
theorem projRightCLM_inr (v : QuaternionInnerProductSpace κ) : projRightCLM (QuaternionInnerProductSpace.inr v : QuaternionInnerProductSpace (ι ⊕ κ)) = v := by
  ext1 i; simp [QuaternionInnerProductSpace.inr]
theorem inl_projLeftCLM (v : QuaternionInnerProductSpace (ι ⊕ κ)) : QuaternionInnerProductSpace.inl (projLeftCLM v) = QuaternionInnerProductSpace.projInl v := by
  ext1 i
  rcases i with i | i <;> simp [QuaternionInnerProductSpace.inl, QuaternionInnerProductSpace.projInl, QuaternionInnerProductSpace.rightMatrixAction, blockDiagonal, Fintype.sum_sum_type]
theorem inr_projRightCLM (v : QuaternionInnerProductSpace (ι ⊕ κ)) : QuaternionInnerProductSpace.inr (projRightCLM v) = QuaternionInnerProductSpace.projInr v := by
  ext1 i
  rcases i with i | i <;> simp [QuaternionInnerProductSpace.inr, QuaternionInnerProductSpace.projInr, QuaternionInnerProductSpace.rightMatrixAction, blockDiagonal, Fintype.sum_sum_type]
theorem leftMul_inl (a : ℍ) (v : QuaternionInnerProductSpace ι) :
    QuaternionInnerProductSpace.leftMul a (QuaternionInnerProductSpace.inl v : QuaternionInnerProductSpace (ι ⊕ κ)) = QuaternionInnerProductSpace.inl (QuaternionInnerProductSpace.leftMul a v) := by
  ext1 i
  rcases i with i | i <;> simp [QuaternionInnerProductSpace.inl, QuaternionInnerProductSpace.leftMul]
theorem leftMul_inr (a : ℍ) (v : QuaternionInnerProductSpace κ) :
    QuaternionInnerProductSpace.leftMul a (QuaternionInnerProductSpace.inr v : QuaternionInnerProductSpace (ι ⊕ κ)) = QuaternionInnerProductSpace.inr (QuaternionInnerProductSpace.leftMul a v) := by
  ext1 i
  rcases i with i | i <;> simp [QuaternionInnerProductSpace.inr, QuaternionInnerProductSpace.leftMul]
end

theorem setOf_isSign_finite : {e : ℝ | IsSign e}.Finite :=
  (Set.toFinite ({1, -1} : Set ℝ)).subset fun e he => by simpa [IsSign] using he

theorem norm_apply_of_mem_unitary {r s : ℕ} {g : GaugeAmbientAlgebra r s} (hg : g ∈ unitary (GaugeAmbientAlgebra r s)) (a : Fin r) :
    ‖g.1 a‖ = 1 := by
  have h := congrFun (congrArg Prod.fst (Unitary.star_mul_self_of_mem hg)) a
  have h' : star (g.1 a) * g.1 a = 1 := h
  have hn := congrArg norm h'
  rw [norm_mul, norm_star, norm_one] at hn
  nlinarith [norm_nonneg (g.1 a)]

theorem leftRightMulMatrix_neg_left (p p' : ℍ) (m n : Fin 4) : leftRightMulMatrix (-p) p' m n = - leftRightMulMatrix p p' m n := by
  fin_cases m <;> simp [leftRightMulMatrix, quaternionCoords]

theorem leftRightMulMatrix_sign_mul_left {ε : ℝ} (h : IsSign ε) (p p' : ℍ) (m n : Fin 4) :
    leftRightMulMatrix ((ε : ℍ) * p) p' m n = ε * leftRightMulMatrix p p' m n := by
  rcases h with rfl | rfl
  · simp
  · simpa using leftRightMulMatrix_neg_left p p' m n

theorem leftRightMulMatrix_smul_star_of_rightMatrixAction_eq_one {g₁ g₂ g₃ : ℍ} (h : QuaternionInnerProductSpace.rightMatrixAction (trifundamentalHalfMatrix g₁ g₂ g₃) = 1) (m n : Fin 4) :
    leftRightMulMatrix g₂ g₃ m n • star g₁ = if m = n then 1 else 0 := by
  have := congrArg (fun T : QuaternionInnerProductSpace (Fin 4) →L[ℝ] QuaternionInnerProductSpace (Fin 4) =>
    T (WithLp.toLp 2 fun j => if j = n then (1 : ℍ) else 0) m) h
  simpa [QuaternionInnerProductSpace.rightMatrixAction, trifundamentalHalfMatrix] using this

theorem eq_one_or_neg_one_of_trifundamentalRep_groupAction_eq_one [Fact LeftRightMulMatrixEqOneIff] {g : GaugeAmbientAlgebra 3 0} (hg : g ∈ unitary (GaugeAmbientAlgebra 3 0)) (h : trifundamentalRep.groupAction g = 1)
    (a : Fin 3) : g.1 a = 1 ∨ g.1 a = -1 := by
  have hact : QuaternionInnerProductSpace.rightMatrixAction (trifundamentalHalfMatrix (g.1 0) (g.1 1) (g.1 2)) = 1 := h
  have E := leftRightMulMatrix_smul_star_of_rightMatrixAction_eq_one hact
  have n1 := norm_apply_of_mem_unitary hg 1
  have n2 := norm_apply_of_mem_unitary hg 2
  have e00 : leftRightMulMatrix (g.1 1) (g.1 2) 0 0 • star (g.1 0) = 1 := by simpa using E 0 0
  have hn : |leftRightMulMatrix (g.1 1) (g.1 2) 0 0| = 1 := by
    have := congrArg norm e00
    rw [norm_smul, norm_star, norm_apply_of_mem_unitary hg 0, mul_one, norm_one] at this
    simpa using this
  obtain ⟨ε, hε, hg0⟩ : ∃ ε : ℝ, IsSign ε ∧ g.1 0 = (ε : ℍ) := by
    rcases (abs_eq (zero_le_one)).1 hn with hc | hc
    · refine ⟨1, Or.inl rfl, ?_⟩
      rw [hc, one_smul] at e00
      have := congrArg star e00
      simpa using this
    · refine ⟨-1, Or.inr rfl, ?_⟩
      rw [hc, neg_smul, one_smul, neg_eq_iff_eq_neg] at e00
      have := congrArg star e00
      simpa using this
  have hδ : ∀ m n, leftRightMulMatrix ((ε : ℍ) * g.1 1) (g.1 2) m n = if m = n then 1 else 0 := by
    intro m n
    rw [leftRightMulMatrix_sign_mul_left hε]
    have := congrArg QuaternionAlgebra.re (E m n)
    rw [hg0] at this
    have hε0 : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
    by_cases hmn : m = n
    · simp [hmn] at this ⊢; linarith
    · simp [hmn, hε0] at this ⊢; exact this
  have hn' : ‖(ε : ℍ) * g.1 1‖ = 1 := by
    rcases hε with rfl | rfl <;> simp [n1]
  obtain ⟨ε', hε', h1, h2⟩ := (Fact.out : LeftRightMulMatrixEqOneIff) _ _ hn' n2 |>.1 hδ
  fin_cases a
  · rcases hε with rfl | rfl <;> simp [hg0]
  · rcases hε with rfl | rfl <;> rcases hε' with rfl | rfl <;>
      simp [neg_eq_iff_eq_neg] at h1 <;> simp [h1]
  · rcases hε' with rfl | rfl <;> simp [h2]

theorem finite_trifundamentalRep_kernel [Fact LeftRightMulMatrixEqOneIff] : {g ∈ unitary (GaugeAmbientAlgebra 3 0) | trifundamentalRep.groupAction g = 1}.Finite := by
  have hf : (Set.pi Set.univ fun _ : Fin 3 => ({1, -1} : Set ℍ)).Finite :=
    Set.Finite.pi fun _ => Set.toFinite _
  refine (hf.image fun x => ((x, 0) : GaugeAmbientAlgebra 3 0)).subset fun g hg => ?_
  refine ⟨g.1, fun a _ => ?_, Prod.ext rfl (Subsingleton.elim _ _)⟩
  simpa using eq_one_or_neg_one_of_trifundamentalRep_groupAction_eq_one hg.1 hg.2 a

theorem isEquivariantProjection_one {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (P : QuaternionicRepresentation r s V) :
    P.IsEquivariantProjection 1 :=
  ⟨one_mul _, fun _ _ => rfl, fun _ => by simp, fun _ => by simp⟩

theorem isEquivariantProjection_of_isUnitChargeBlock {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {P : QuaternionicRepresentation r s V} {b : Fin s} {π : V →L[ℝ] V} (h : P.IsUnitChargeBlock b π) : P.IsEquivariantProjection π :=
  ⟨h.proj_mul_proj, h.isSymmetric, h.commute_quaternionMul, h.commute_groupAction⟩

theorem isEquivariantProjection_one_sub {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {P : QuaternionicRepresentation r s V} {π : V →L[ℝ] V} (h : P.IsEquivariantProjection π) : P.IsEquivariantProjection (1 - π) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨by rw [mul_sub, sub_mul, sub_mul, h1]; simp, fun v w => ?_, fun a => ?_, fun g => ?_⟩
  · simp [inner_sub_left, inner_sub_right, h2]
  · rw [sub_mul, mul_sub, h3]; simp
  · rw [sub_mul, mul_sub, h4]; simp

theorem irreducibleDecomposition_single {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {P : QuaternionicRepresentation r s V} (h : P.IsIrreducibleOn 1) : P.IrreducibleDecomposition 1 ![1] where
  isEquivariantProjection β := by fin_cases β; simpa using isEquivariantProjection_one P
  sum_eq_one := by simp
  irreducible β N hN := by fin_cases β; simpa using h N (by simpa using hN)

theorem irreducibleDecomposition_pair {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {P : QuaternionicRepresentation r s V} {π π' : V →L[ℝ] V} (b : P.IsEquivariantProjection π) (b' : P.IsEquivariantProjection π') (hs : π + π' = 1)
    (h : P.IsIrreducibleOn π) (h' : P.IsIrreducibleOn π') : P.IrreducibleDecomposition 2 ![π, π'] where
  isEquivariantProjection β := by fin_cases β <;> simpa
  sum_eq_one := by simpa [Fin.sum_univ_two] using hs
  irreducible β N hN := by
    fin_cases β
    · simpa using h N (by simpa using hN)
    · simpa using h' N (by simpa using hN)

theorem isSubrepresentation_bifundamentalDoubletFirstRep (h : ∀ g v, bifundamentalDoubletFirstRep.groupAction g (QuaternionInnerProductSpace.inl v) = QuaternionInnerProductSpace.inl (bifundamentalRep.groupAction (g.1, ![g.2 0]) v)) :
    IsSubrepresentation bifundamentalRep bifundamentalDoubletFirstRep ![0] inlCLM projLeftCLM where
  injective_factorIndex := fun a b _ => Subsingleton.elim a b
  inner_incl_eq_inner_proj := inner_inl_eq_inner_projLeftCLM
  proj_incl := projLeftCLM_inl
  quaternionMul_incl a v := leftMul_inl a v
  groupAction_incl g v := by
    have : GaugeAmbientAlgebra.restrict ![0] g = (g.1, ![g.2 0]) := Prod.ext rfl (by ext i; fin_cases i; rfl)
    rw [this]; exact h g v

theorem isSubrepresentation_bifundamentalDoubletSecondRep (h : ∀ g v, bifundamentalDoubletSecondRep.groupAction g (QuaternionInnerProductSpace.inl v) = QuaternionInnerProductSpace.inl (bifundamentalRep.groupAction (g.1, ![g.2 0]) v)) :
    IsSubrepresentation bifundamentalRep bifundamentalDoubletSecondRep ![0] inlCLM projLeftCLM where
  injective_factorIndex := fun a b _ => Subsingleton.elim a b
  inner_incl_eq_inner_proj := inner_inl_eq_inner_projLeftCLM
  proj_incl := projLeftCLM_inl
  quaternionMul_incl a v := leftMul_inl a v
  groupAction_incl g v := by
    have : GaugeAmbientAlgebra.restrict ![0] g = (g.1, ![g.2 0]) := Prod.ext rfl (by ext i; fin_cases i; rfl)
    rw [this]; exact h g v

theorem isSubrepresentation_bifundamentalTrifundamentalRep (h : ∀ g v, bifundamentalTrifundamentalRep.groupAction g (QuaternionInnerProductSpace.inr v) = QuaternionInnerProductSpace.inr (trifundamentalRep.groupAction (g.1, 1) v)) :
    IsSubrepresentation trifundamentalRep bifundamentalTrifundamentalRep ![] inrCLM projRightCLM where
  injective_factorIndex := fun a _ _ => a.elim0
  inner_incl_eq_inner_proj := inner_inr_eq_inner_projRightCLM
  proj_incl := projRightCLM_inr
  quaternionMul_incl a v := leftMul_inr a v
  groupAction_incl g v := by
    have : GaugeAmbientAlgebra.restrict ![] g = (g.1, 1) := Prod.ext rfl (Subsingleton.elim _ _)
    rw [this]; exact h g v

end QuaternionicSumDecomposition

open QuaternionicSumDecomposition in
theorem examplesSatisfyAlgebraicHypotheses [Fact RepsHaveUnitChargeBlocks] [Fact IrreducibleOnSummands] [Fact RepsRestrictToSubreps] [Fact BifundamentalRepKernel] [Fact BifundamentalDoubletFirstRepKernel]
    [Fact BifundamentalDoubletSecondRepKernel] [Fact BifundamentalTrifundamentalRepKernel] [Fact LeftRightMulMatrixEqOneIff] : ExamplesSatisfyAlgebraicHypotheses := by
  obtain ⟨bS, bU1l, bU1r, bU2l, bU2r, bAl, sU, sA⟩ := (Fact.out : RepsHaveUnitChargeBlocks)
  obtain ⟨iS, iU1l, iU1r, iU2l, iU2r, iAl, iAr, iT, -⟩ := (Fact.out : IrreducibleOnSummands)
  obtain ⟨s1, -, s3, -⟩ := (Fact.out : RepsRestrictToSubreps)
  have hpr : (QuaternionInnerProductSpace.projInr : QuaternionInnerProductSpace (BifundamentalIndex ⊕ Fin 4) →L[ℝ] _) = 1 - QuaternionInnerProductSpace.projInl := eq_sub_of_add_eq' sA
  refine ⟨irreducibleDecomposition_single iS, irreducibleDecomposition_single iT,
    irreducibleDecomposition_pair (isEquivariantProjection_of_isUnitChargeBlock bU1l) (isEquivariantProjection_of_isUnitChargeBlock bU1r) sU iU1l iU1r,
    irreducibleDecomposition_pair (isEquivariantProjection_of_isUnitChargeBlock bU2l) (isEquivariantProjection_of_isUnitChargeBlock bU2r) sU iU2l iU2r,
    irreducibleDecomposition_pair (isEquivariantProjection_of_isUnitChargeBlock bAl) (hpr ▸ isEquivariantProjection_one_sub (isEquivariantProjection_of_isUnitChargeBlock bAl)) sA iAl iAr,
    ?_, ?_, ?_, ?_, finite_trifundamentalRep_kernel,
    ⟨inlCLM, projLeftCLM, isSubrepresentation_bifundamentalDoubletFirstRep fun g v => (s1 g v).1, isSubrepresentation_bifundamentalDoubletSecondRep fun g v => (s1 g v).2, fun _ => rfl, inl_projLeftCLM⟩,
    ⟨inrCLM, projRightCLM, isSubrepresentation_bifundamentalTrifundamentalRep s3, fun _ => rfl, inr_projRightCLM⟩⟩
  · refine (Set.Finite.image2 (fun e₁ e₂ : ℝ => (centralElement ![e₁, e₂] ![e₁] : GaugeAmbientAlgebra 2 1)) setOf_isSign_finite setOf_isSign_finite).subset
      fun g hg => ?_
    obtain ⟨e₁, e₂, h₁, h₂, rfl⟩ := ((Fact.out : BifundamentalRepKernel) g hg.1).1 hg.2
    exact Set.mem_image2_of_mem h₁ h₂
  · refine (Set.Finite.image2 (fun e₁ e₂ : ℝ => (centralElement ![e₁, e₂] ![e₁, e₁] : GaugeAmbientAlgebra 2 2)) setOf_isSign_finite setOf_isSign_finite).subset
      fun g hg => ?_
    obtain ⟨e₁, e₂, h₁, h₂, rfl⟩ := ((Fact.out : BifundamentalDoubletFirstRepKernel) g hg.1).1 hg.2
    exact Set.mem_image2_of_mem h₁ h₂
  · refine (Set.Finite.image2 (fun e₁ e₂ : ℝ => (centralElement ![e₁, e₂] ![e₁, e₂] : GaugeAmbientAlgebra 2 2)) setOf_isSign_finite setOf_isSign_finite).subset
      fun g hg => ?_
    obtain ⟨e₁, e₂, h₁, h₂, rfl⟩ := ((Fact.out : BifundamentalDoubletSecondRepKernel) g hg.1).1 hg.2
    exact Set.mem_image2_of_mem h₁ h₂
  · refine (Set.Finite.image2 (fun e₁ e₂ : ℝ => (centralElement ![e₁, e₂, e₁ * e₂] ![e₁] : GaugeAmbientAlgebra 3 1)) setOf_isSign_finite setOf_isSign_finite).subset
      fun g hg => ?_
    obtain ⟨e₁, e₂, h₁, h₂, rfl⟩ := ((Fact.out : BifundamentalTrifundamentalRepKernel) g hg.1).1 hg.2
    exact Set.mem_image2_of_mem h₁ h₂

instance instFactExamplesSatisfyAlgebraicHypotheses
    [Fact RepsHaveUnitChargeBlocks] [Fact IrreducibleOnSummands] [Fact RepsRestrictToSubreps] [Fact BifundamentalRepKernel] [Fact BifundamentalDoubletFirstRepKernel]
    [Fact BifundamentalDoubletSecondRepKernel] [Fact BifundamentalTrifundamentalRepKernel] [Fact LeftRightMulMatrixEqOneIff] : Fact ExamplesSatisfyAlgebraicHypotheses := ⟨examplesSatisfyAlgebraicHypotheses⟩

end MonopoleEquations
