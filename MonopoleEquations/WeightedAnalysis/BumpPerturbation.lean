import MonopoleEquations.WeightedAnalysis.GenericPerturbations
open scoped Quaternion ContDiff
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations hiding radialCutoff puncturedPlane
namespace NegationLiftConjugation

theorem conjugate_add (k : SpinGaugeMonoid 2 2) (a b : BoundedPolynomialMap) : (a + b).conjugate k = a.conjugate k + b.conjugate k := by
  funext d; ext v; simp [BoundedPolynomialMap.conjugate]

theorem conjugate_smul (k : SpinGaugeMonoid 2 2) (c : ℝ) (a : BoundedPolynomialMap) : (c • a).conjugate k = c • a.conjugate k := by
  funext d; ext v; simp [BoundedPolynomialMap.conjugate]

theorem exp_neg_pi_mul_I : Complex.exp (((-Real.pi : ℝ) : ℂ) * Complex.I) = -1 := by
  push_cast; rw [neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num

variable [hA : Fact FrameChangeActionProperties]

theorem negationLift_mem_unitary : negationLift ∈ unitary (SpinGaugeMonoid 2 2) := by
  obtain ⟨-, -, -, -, h5, -, h7, -, h9, -⟩ := hA.out
  rw [h7]; exact h5 _ _ h9

theorem conjugate_negationLift_mul_self (e : BoundedPolynomialMap) : e.conjugate (negationLift * negationLift) = e := by
  obtain ⟨h1, hx1, -, -, -, -, -, -, -, -, -, -, -, hxx, hyy, -⟩ := hA.out
  have hz := negationLift_mem_unitary (hA := hA)
  have hc : negationLift * negationLift ∈ unitary (SpinGaugeMonoid 2 2) := mul_mem hz hz
  have hzz := h1 negationLift negationLift hz hz
  have hY : ∀ y, equationSymmetryAction (negationLift * negationLift) y = y := fun y => by rw [hzz.2.1]; exact hyy y
  have hX : ∀ v, fieldSymmetryAction (negationLift * negationLift) v = v := fun v => by rw [hzz.1]; exact hxx v
  have hS : ∀ v : MatterSpace, bifundamentalDoubletFirstRep.positiveAction (star (negationLift * negationLift)) v = v := fun v => by
    have h2 := (h1 (star (negationLift * negationLift)) (negationLift * negationLift) (Unitary.star_mem hc) hc).1 (WithLp.toLp 2 (0, v) : FieldSpace)
    rw [Unitary.star_mul_self_of_mem hc, hx1, hX] at h2
    exact (congrArg (fun w : FieldSpace => w.snd) h2).symm
  funext d
  ext m
  show equationSymmetryAction (negationLift * negationLift) (e d fun i => bifundamentalDoubletFirstRep.positiveAction (star (negationLift * negationLift)) (m i)) = e d m
  simp only [hY, hS]

theorem conjugate_rotationLift_neg_pi_eq_negationLift (e : BoundedPolynomialMap) (he : e.IsEquivariant) : e.conjugate (rotationLift (-Real.pi) 1) = e.conjugate negationLift := by
  obtain ⟨h1, -, -, -, -, -, h7, -⟩ := hA.out
  have hz := negationLift_mem_unitary (hA := hA)
  rw [((h1 negationLift negationLift hz hz).2.2.2.2.2.2.1 e he).2, h7]; rfl

theorem isEquivariant_conjugate_rotationLift_neg_pi (e : BoundedPolynomialMap) (he : e.IsEquivariant) : (e.conjugate (rotationLift (-Real.pi) 1)).IsEquivariant := by
  have hz := negationLift_mem_unitary (hA := hA)
  rw [conjugate_rotationLift_neg_pi_eq_negationLift e he]
  exact ((hA.out.1 negationLift negationLift hz hz).2.2.2.2.2.2.1 e he).1

theorem conjugate_conjugate_rotationLift_neg_pi (e : BoundedPolynomialMap) (he : e.IsEquivariant) :
    (e.conjugate (rotationLift (-Real.pi) 1)).conjugate (rotationLift (-Real.pi) 1) = e := by
  have hz := negationLift_mem_unitary (hA := hA)
  rw [conjugate_rotationLift_neg_pi_eq_negationLift _ (isEquivariant_conjugate_rotationLift_neg_pi e he), conjugate_rotationLift_neg_pi_eq_negationLift e he,
    ← (hA.out.1 negationLift negationLift hz hz).2.2.1 e, conjugate_negationLift_mul_self]

end NegationLiftConjugation
open NegationLiftConjugation

theorem bumpPerturbationAdmissible [hA : Fact FrameChangeActionProperties] : BumpPerturbationAdmissible := by
  intro R₁ R₂ e₀ φ he hφ hs
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (hφ.smul contDiff_const).add ((hφ.comp contDiff_neg).smul contDiff_const)
  · intro z hz
    have hz' : ‖-z‖ ≤ R₁ ∨ R₂ ≤ ‖-z‖ := by rwa [norm_neg]
    simp only [hs z hz, hs (-z) hz', zero_smul, add_zero]
  · intro z g hg
    rw [conjugate_add, conjugate_smul, conjugate_smul, he g hg, isEquivariant_conjugate_rotationLift_neg_pi e₀ he g hg]
  · intro z
    rw [exp_neg_pi_mul_I, neg_one_mul, conjugate_add, conjugate_smul, conjugate_smul, conjugate_conjugate_rotationLift_neg_pi e₀ he, neg_neg, add_comm]

instance instFactBumpPerturbation [Fact FrameChangeActionProperties] : Fact BumpPerturbationAdmissible := ⟨bumpPerturbationAdmissible⟩
end MonopoleEquations
