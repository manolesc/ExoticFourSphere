import MonopoleEquations.GaugeRepresentations.InfinitesimalActionIdentities
import MonopoleEquations.GaugeRepresentations.NormalFormsAndComplexMoments
open scoped Quaternion RealInnerProductSpace ContDiff
noncomputable section
namespace MonopoleEquations
namespace FirstRepSeedStabilizer

def seedVector (τ : ℝ) : QuaternionInnerProductSpace (BifundamentalIndex ⊕ Fin 2) :=
  WithLp.toLp 2 (Sum.elim (fun i => (![![1, 0, 0], ![0, τ, τ]] i.1 i.2 : ℝ) • imaginaryUnits i.2) ![1, 0])

theorem firstRepBasePoint_eq_seedVector (σ : ℝ) : firstRepBasePoint σ = seedVector (σ / √2) := rfl

theorem quaternionMul_add_infinitesimalAction_seedVector_inl (τ : ℝ) (w : ℍ) (η : InfinitesimalGaugeAlgebra 2 2) (i : BifundamentalIndex) :
    (bifundamentalDoubletFirstRep.quaternionMul w (seedVector τ) + bifundamentalDoubletFirstRep.infinitesimalAction η (seedVector τ)) (.inl i) =
      w * seedVector τ (.inl i) + bifundamentalAction (η.spComponent 0) (η.spComponent 1) (η (.inr 0)) (fun j => seedVector τ (.inl j)) i := by
  rw [PiLp.add_apply, ((Fact.out : BifundamentalDoubletFirstRepInfinitesimalActionEq) η (seedVector τ)).1 i]; rfl

theorem quaternionMul_add_infinitesimalAction_seedVector_inr (τ : ℝ) (w : ℍ) (η : InfinitesimalGaugeAlgebra 2 2) (a : Fin 2) :
    (bifundamentalDoubletFirstRep.quaternionMul w (seedVector τ) + bifundamentalDoubletFirstRep.infinitesimalAction η (seedVector τ)) (.inr a) =
      w * seedVector τ (.inr a) + doubletAction (η.spComponent 0) (η (.inr 1)) (fun b => seedVector τ (.inr b)) a := by
  rw [PiLp.add_apply, ((Fact.out : BifundamentalDoubletFirstRepInfinitesimalActionEq) η (seedVector τ)).2 a]; rfl

theorem eq_of_quaternionMul_add_infinitesimalAction_seedVector_eq_zero (τ : ℝ) (hτ : τ ≠ 0) (w : ℍ) (η : InfinitesimalGaugeAlgebra 2 2) (hw : star w = -w)
    (H : bifundamentalDoubletFirstRep.quaternionMul w (seedVector τ) + bifundamentalDoubletFirstRep.infinitesimalAction η (seedVector τ) = 0) :
    w = w.imI • imaginaryUnits 0 ∧ η = w.imI • (InfinitesimalGaugeAlgebra.basisVector (.inl (0, 0)) + InfinitesimalGaugeAlgebra.basisVector (.inl (1, 0))) := by
  have hR := fun i => (quaternionMul_add_infinitesimalAction_seedVector_inl τ w η i).symm.trans (congrArg (fun u => u (.inl i)) H)
  have hX := fun a => (quaternionMul_add_infinitesimalAction_seedVector_inr τ w η a).symm.trans (congrArg (fun u => u (.inr a)) H)
  have hre : w.re = 0 := by have := congrArg (fun q : ℍ => q.re) hw; simp at this; linarith
  have x0 := QuaternionAlgebra.ext_iff.1 (hX 0)
  have x1 := QuaternionAlgebra.ext_iff.1 (hX 1)
  have r00 := QuaternionAlgebra.ext_iff.1 (hR (0, 0))
  have r01 := QuaternionAlgebra.ext_iff.1 (hR (0, 1))
  have r02 := QuaternionAlgebra.ext_iff.1 (hR (0, 2))
  have r11 := QuaternionAlgebra.ext_iff.1 (hR (1, 1))
  simp [seedVector, bifundamentalAction, doubletAction, InfinitesimalGaugeAlgebra.spComponent, imaginaryQuaternion, imCoords, imaginaryUnits, complexMulMatrix, Fin.sum_univ_two, Fin.sum_univ_three] at x0 x1 r00 r01 r02 r11
  have hθ : η (.inr 0) = 0 := r01.2.resolve_right hτ
  have h10 : η (.inl (1, 0)) = w.imI := by
    have : τ * (w.imI + η (.inl (0, 0)) - 2 * η (.inl (1, 0))) = 0 := by linear_combination r11.2.2.2
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hτ
    · linarith [x0.2.1]
  have hJ : w.imJ = 0 := by linarith [x0.2.2.1, r00.2.2.2]
  have hK : w.imK = 0 := by linarith [x0.2.2.2, r00.2.2.1]
  constructor
  · ext <;> simp [imaginaryUnits, hre, hJ, hK]
  · ext α
    rcases α with ⟨a, k⟩ | b
    · fin_cases a <;> fin_cases k <;> simp [InfinitesimalGaugeAlgebra.basisVector] <;> linarith [x0.2.1, x0.2.2.1, x0.2.2.2, r01.1, r02.1]
    · fin_cases b <;> simp [InfinitesimalGaugeAlgebra.basisVector, hθ, x1]

theorem quaternionMul_add_infinitesimalAction_seedVector_eq_zero (τ θ : ℝ) :
    bifundamentalDoubletFirstRep.quaternionMul (θ • imaginaryUnits 0) (seedVector τ) + bifundamentalDoubletFirstRep.infinitesimalAction (θ • (InfinitesimalGaugeAlgebra.basisVector (.inl (0, 0)) + InfinitesimalGaugeAlgebra.basisVector (.inl (1, 0)))) (seedVector τ) = 0 := by
  refine PiLp.ext fun i => ?_
  rw [PiLp.zero_apply]
  rcases i with ⟨a, k⟩ | b
  · rw [quaternionMul_add_infinitesimalAction_seedVector_inl]
    fin_cases a <;> fin_cases k <;> ext <;>
      simp [seedVector, bifundamentalAction, InfinitesimalGaugeAlgebra.spComponent, InfinitesimalGaugeAlgebra.basisVector, imaginaryQuaternion, imCoords, imaginaryUnits, complexMulMatrix, Fin.sum_univ_two, Fin.sum_univ_three] <;> ring
  · rw [quaternionMul_add_infinitesimalAction_seedVector_inr]
    fin_cases b <;> ext <;> simp [seedVector, doubletAction, InfinitesimalGaugeAlgebra.spComponent, InfinitesimalGaugeAlgebra.basisVector, imaginaryQuaternion, imaginaryUnits, complexMulMatrix, Fin.sum_univ_two]

end FirstRepSeedStabilizer
end MonopoleEquations
