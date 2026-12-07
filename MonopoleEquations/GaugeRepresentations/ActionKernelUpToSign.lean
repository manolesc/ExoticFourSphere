import MonopoleEquations.GaugeRepresentations.QuaternionCentralizer
import MonopoleEquations.GaugeRepresentations.MatrixRepresentationCriterion
open scoped Quaternion RealInnerProductSpace
noncomputable section
namespace MonopoleEquations
namespace ActionKernelUpToSign
open ActionKernel QuaternionStarNorm

theorem leftMul_mul_rightMatrixAction {ι : Type} [Fintype ι] (ε : ℝ) (M : ι → ι → ℍ) :
    QuaternionInnerProductSpace.leftMul (ε : ℍ) * QuaternionInnerProductSpace.rightMatrixAction M = QuaternionInnerProductSpace.rightMatrixAction (fun i j => (ε : ℍ) * M i j) := by
  refine ContinuousLinearMap.ext fun v => ?_
  apply PiLp.ext; intro i
  show QuaternionInnerProductSpace.leftMul (ε : ℍ) (QuaternionInnerProductSpace.rightMatrixAction M v) i = QuaternionInnerProductSpace.rightMatrixAction _ v i
  rw [QuaternionInnerProductSpace.leftMul_apply, QuaternionInnerProductSpace.rightMatrixAction_apply, QuaternionInnerProductSpace.rightMatrixAction_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Quaternion.coe_mul_eq_smul, Quaternion.coe_mul_eq_smul, mul_smul_comm]

theorem ofReal_mul_blockDiagonal {ι κ : Type} (ε : ℝ) (M : ι → ι → ℍ) (N : κ → κ → ℍ) (i j : ι ⊕ κ) :
    (ε : ℍ) * blockDiagonal M N i j = blockDiagonal (fun i j => (ε : ℍ) * M i j) (fun i j => (ε : ℍ) * N i j) i j := by
  rcases i with i | i <;> rcases j with j | j <;> simp [blockDiagonal]

theorem complexMulMatrix_ofReal_mul (ε : ℝ) (z : ℂ) (a b : Fin 2) : complexMulMatrix ((ε : ℂ) * z) a b = ε * complexMulMatrix z a b := by
  fin_cases a <;> fin_cases b <;> simp [complexMulMatrix]

theorem ofReal_mul_bifundamentalMatrix (ε : ℝ) (g₁ g₂ : ℍ) (z : ℂ) (i j : BifundamentalIndex) :
    (ε : ℍ) * bifundamentalMatrix g₁ g₂ z i j = bifundamentalMatrix g₁ g₂ ((ε : ℂ) * z) i j := by
  simp only [bifundamentalMatrix, complexMulMatrix_ofReal_mul, Quaternion.coe_mul_eq_smul, smul_smul, mul_assoc]

theorem ofReal_mul_doubletMatrix (ε : ℝ) (g : ℍ) (z : ℂ) (a b : Fin 2) :
    (ε : ℍ) * doubletMatrix g z a b = doubletMatrix g ((ε : ℂ) * z) a b := by
  simp only [doubletMatrix, complexMulMatrix_ofReal_mul, Quaternion.coe_mul_eq_smul, smul_smul]

theorem leftRightMulMatrix_ofReal_mul (ε : ℝ) (g h : ℍ) (m n : Fin 4) : leftRightMulMatrix g ((ε : ℍ) * h) m n = ε * leftRightMulMatrix g h m n := by
  have e : g * quaternionBasis n * star ((ε : ℍ) * h) = ε • (g * quaternionBasis n * star h) := by
    rw [star_mul, Quaternion.star_coe, ← mul_assoc, Quaternion.mul_coe_eq_smul]
  simp only [leftRightMulMatrix, e]
  fin_cases m <;> simp [quaternionCoords]

theorem ofReal_mul_trifundamentalHalfMatrix (ε : ℝ) (g₁ g₂ g₃ : ℍ) (m n : Fin 4) :
    (ε : ℍ) * trifundamentalHalfMatrix g₁ g₂ g₃ m n = trifundamentalHalfMatrix g₁ g₂ ((ε : ℍ) * g₃) m n := by
  rw [trifundamentalHalfMatrix, trifundamentalHalfMatrix, leftRightMulMatrix_ofReal_mul, Quaternion.coe_mul_eq_smul, smul_smul]

theorem norm_complex_ofReal_mul_of_isSign {ε : ℝ} (he : IsSign ε) (z : ℂ) : ‖(ε : ℂ) * z‖ = ‖z‖ := by
  rcases he with rfl | rfl <;> simp

theorem norm_quaternion_ofReal_mul_of_isSign {ε : ℝ} (he : IsSign ε) (p : ℍ) : ‖(ε : ℍ) * p‖ = ‖p‖ := by
  rw [norm_mul]; rcases he with rfl | rfl <;> simp

theorem sign_mul_complex_eq_ofReal_iff {ε : ℝ} (he : IsSign ε) (z : ℂ) (e : ℝ) : (ε : ℂ) * z = e ↔ z = ((ε * e : ℝ) : ℂ) := by
  have h : (ε : ℂ) * ε = 1 := by exact_mod_cast mul_self_eq_one_of_isSign he
  constructor
  · intro h'; push_cast; rw [← h', ← mul_assoc, h, one_mul]
  · intro h'; rw [h']; push_cast; rw [← mul_assoc, h, one_mul]

theorem sign_mul_quaternion_eq_ofReal_iff {ε : ℝ} (he : IsSign ε) (p : ℍ) (a b : ℝ) :
    (ε : ℍ) * p = ((a * b : ℝ) : ℍ) ↔ p = ((ε * a * b : ℝ) : ℍ) := by
  have h : (ε : ℍ) * ε = 1 := by rw [← Quaternion.coe_mul, mul_self_eq_one_of_isSign he, Quaternion.coe_one]
  have e : ((ε * a * b : ℝ) : ℍ) = (ε : ℍ) * ((a * b : ℝ) : ℍ) := by
    rw [← Quaternion.coe_mul, mul_assoc]
  rw [e]
  constructor
  · intro h'; rw [← h', ← mul_assoc, h, one_mul]
  · intro h'; rw [h', ← mul_assoc, h, one_mul]

theorem eq_centralElement_two_one_iff (g : GaugeAmbientAlgebra 2 1) (e₁ e₂ : ℝ) (z : ℂ) :
    g = centralElement ![e₁, e₂] ![z] ↔ g.1 0 = e₁ ∧ g.1 1 = e₂ ∧ g.2 0 = z := by
  constructor
  · rintro rfl; simp [centralElement]
  · rintro ⟨h0, h1, h2⟩
    refine Prod.ext (funext fun a => ?_) (funext fun b => ?_)
    · fin_cases a <;> simp [centralElement, h0, h1]
    · fin_cases b; simp [centralElement, h2]

theorem eq_centralElement_three_one_iff (g : GaugeAmbientAlgebra 3 1) (e₁ e₂ e₃ : ℝ) (z : ℂ) :
    g = centralElement ![e₁, e₂, e₃] ![z] ↔ g.1 0 = e₁ ∧ g.1 1 = e₂ ∧ g.1 2 = e₃ ∧ g.2 0 = z := by
  constructor
  · rintro rfl; simp [centralElement]
  · rintro ⟨h0, h1, h2, h3⟩
    refine Prod.ext (funext fun a => ?_) (funext fun b => ?_)
    · fin_cases a <;> simp [centralElement, h0, h1, h2]
    · fin_cases b; simp [centralElement, h3]

end ActionKernelUpToSign
open ActionKernelUpToSign ActionKernel QuaternionStarNorm

theorem signTwistedActionKernels : SignTwistedActionKernels := by
  intro ε he
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro g hg
    have hu := (mem_unitary_iff g).1 hg
    have hg' : ((g.1, fun b => (ε : ℂ) * g.2 b) : GaugeAmbientAlgebra 2 1) ∈ unitary (GaugeAmbientAlgebra 2 1) :=
      (mem_unitary_iff _).2 ⟨hu.1, fun b => by simp only [norm_complex_ofReal_mul_of_isSign he, hu.2]⟩
    have ea : bifundamentalRep.quaternionMul ε * bifundamentalRep.groupAction g = bifundamentalRep.groupAction (g.1, fun b => (ε : ℂ) * g.2 b) := by
      show QuaternionInnerProductSpace.leftMul (ε : ℍ) * QuaternionInnerProductSpace.rightMatrixAction _ = QuaternionInnerProductSpace.rightMatrixAction _
      rw [leftMul_mul_rightMatrixAction]; congr 1; funext i j; exact ofReal_mul_bifundamentalMatrix _ _ _ _ _ _
    rw [ea, (Fact.out : BifundamentalRepKernel) _ hg']
    refine exists_congr fun e₁ => exists_congr fun e₂ => ?_
    rw [eq_centralElement_two_one_iff, eq_centralElement_two_one_iff]
    dsimp only
    rw [sign_mul_complex_eq_ofReal_iff he]
  · intro g hg
    have hu := (mem_unitary_iff g).1 hg
    have hg' : ((g.1, fun b => (ε : ℂ) * g.2 b) : GaugeAmbientAlgebra 2 2) ∈ unitary (GaugeAmbientAlgebra 2 2) :=
      (mem_unitary_iff _).2 ⟨hu.1, fun b => by simp only [norm_complex_ofReal_mul_of_isSign he, hu.2]⟩
    have ea : bifundamentalDoubletFirstRep.quaternionMul ε * bifundamentalDoubletFirstRep.groupAction g = bifundamentalDoubletFirstRep.groupAction (g.1, fun b => (ε : ℂ) * g.2 b) := by
      show QuaternionInnerProductSpace.leftMul (ε : ℍ) * QuaternionInnerProductSpace.rightMatrixAction _ = QuaternionInnerProductSpace.rightMatrixAction _
      rw [leftMul_mul_rightMatrixAction]; congr 1; funext i j
      rw [ofReal_mul_blockDiagonal]; congr 1 <;> funext i j
      · exact ofReal_mul_bifundamentalMatrix _ _ _ _ _ _
      · exact ofReal_mul_doubletMatrix _ _ _ _ _
    rw [ea, (Fact.out : BifundamentalDoubletFirstRepKernel) _ hg']
    refine exists_congr fun e₁ => exists_congr fun e₂ => ?_
    rw [eq_centralElement_iff_two_two, eq_centralElement_iff_two_two]
    dsimp only
    rw [sign_mul_complex_eq_ofReal_iff he, sign_mul_complex_eq_ofReal_iff he]
  · intro g hg
    have hu := (mem_unitary_iff g).1 hg
    have hg' : ((g.1, fun b => (ε : ℂ) * g.2 b) : GaugeAmbientAlgebra 2 2) ∈ unitary (GaugeAmbientAlgebra 2 2) :=
      (mem_unitary_iff _).2 ⟨hu.1, fun b => by simp only [norm_complex_ofReal_mul_of_isSign he, hu.2]⟩
    have ea : bifundamentalDoubletSecondRep.quaternionMul ε * bifundamentalDoubletSecondRep.groupAction g = bifundamentalDoubletSecondRep.groupAction (g.1, fun b => (ε : ℂ) * g.2 b) := by
      show QuaternionInnerProductSpace.leftMul (ε : ℍ) * QuaternionInnerProductSpace.rightMatrixAction _ = QuaternionInnerProductSpace.rightMatrixAction _
      rw [leftMul_mul_rightMatrixAction]; congr 1; funext i j
      rw [ofReal_mul_blockDiagonal]; congr 1 <;> funext i j
      · exact ofReal_mul_bifundamentalMatrix _ _ _ _ _ _
      · exact ofReal_mul_doubletMatrix _ _ _ _ _
    rw [ea, (Fact.out : BifundamentalDoubletSecondRepKernel) _ hg']
    refine exists_congr fun e₁ => exists_congr fun e₂ => ?_
    rw [eq_centralElement_iff_two_two, eq_centralElement_iff_two_two]
    dsimp only
    rw [sign_mul_complex_eq_ofReal_iff he, sign_mul_complex_eq_ofReal_iff he]
  · intro g hg
    have hu := (mem_unitary_iff g).1 hg
    have h0 : Function.update g.1 2 ((ε : ℍ) * g.1 2) 0 = g.1 0 := Function.update_of_ne (by decide) _ _
    have h1 : Function.update g.1 2 ((ε : ℍ) * g.1 2) 1 = g.1 1 := Function.update_of_ne (by decide) _ _
    have h2 : Function.update g.1 2 ((ε : ℍ) * g.1 2) 2 = (ε : ℍ) * g.1 2 := Function.update_self _ _ _
    have hg' : ((Function.update g.1 2 ((ε : ℍ) * g.1 2), fun b => (ε : ℂ) * g.2 b) : GaugeAmbientAlgebra 3 1) ∈
        unitary (GaugeAmbientAlgebra 3 1) := by
      refine (mem_unitary_iff _).2 ⟨fun a => ?_, fun b => by simp only [norm_complex_ofReal_mul_of_isSign he, hu.2]⟩
      fin_cases a
      · simp only [Fin.zero_eta]; rw [h0]; exact hu.1 0
      · simp only [Fin.mk_one]; rw [h1]; exact hu.1 1
      · show ‖Function.update g.1 2 ((ε : ℍ) * g.1 2) 2‖ = 1
        rw [h2, norm_quaternion_ofReal_mul_of_isSign he]; exact hu.1 2
    have ea : bifundamentalTrifundamentalRep.quaternionMul ε * bifundamentalTrifundamentalRep.groupAction g =
        bifundamentalTrifundamentalRep.groupAction (Function.update g.1 2 ((ε : ℍ) * g.1 2), fun b => (ε : ℂ) * g.2 b) := by
      show QuaternionInnerProductSpace.leftMul (ε : ℍ) * QuaternionInnerProductSpace.rightMatrixAction _ = QuaternionInnerProductSpace.rightMatrixAction _
      rw [leftMul_mul_rightMatrixAction]; congr 1; funext i j
      dsimp only
      rw [h0, h1, h2, ofReal_mul_blockDiagonal]; congr 1 <;> funext i j
      · exact ofReal_mul_bifundamentalMatrix _ _ _ _ _ _
      · exact ofReal_mul_trifundamentalHalfMatrix _ _ _ _ _ _
    rw [ea, (Fact.out : BifundamentalTrifundamentalRepKernel) _ hg']
    refine exists_congr fun e₁ => exists_congr fun e₂ => ?_
    rw [eq_centralElement_three_one_iff, eq_centralElement_three_one_iff]
    dsimp only
    rw [h0, h1, h2, sign_mul_complex_eq_ofReal_iff he, sign_mul_quaternion_eq_ofReal_iff he]

instance instFactSignTwistedActionKernels : Fact SignTwistedActionKernels := ⟨signTwistedActionKernels⟩

end MonopoleEquations
