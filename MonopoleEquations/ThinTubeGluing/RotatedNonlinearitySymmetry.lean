import MonopoleEquations.ThinTubeGluing.DeformationOperatorProperties
import MonopoleEquations.GaugeRepresentations.QuaternionicRepresentationFacts
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open Filter Set Metric
noncomputable section
namespace MonopoleEquations
namespace RotatedNonlinearity
open PlanarFieldEquations DeckPeriodicTubeSolutions

theorem bifundamentalDoubletFirstRep_isQuaternionicUnitary : bifundamentalDoubletFirstRep.IsQuaternionicUnitary := QuaternionicRepresentationFacts.bifundamentalDoubletFirstRepIsQuaternionicUnitary

theorem mem_unitary_spinGaugeMonoid_iff {k : SpinGaugeMonoid 2 2} :
    k ∈ unitary (SpinGaugeMonoid 2 2) ↔ k.1 ∈ unitary ℍ ∧ k.2.1 ∈ unitary ℍ ∧ k.2.2 ∈ unitary (GaugeAmbientAlgebra 2 2) := by
  simp only [Unitary.mem_iff, Prod.ext_iff, Prod.fst_mul, Prod.snd_mul, Prod.fst_star, Prod.snd_star,
    Prod.fst_one, Prod.snd_one]
  tauto

theorem quaternionMul_mul_groupAction_mul (a a' : ℍ) (g g' : GaugeAmbientAlgebra 2 2) :
    bifundamentalDoubletFirstRep.quaternionMul (a * a') * bifundamentalDoubletFirstRep.groupAction (g * g') = bifundamentalDoubletFirstRep.quaternionMul a * bifundamentalDoubletFirstRep.groupAction g * (bifundamentalDoubletFirstRep.quaternionMul a' * bifundamentalDoubletFirstRep.groupAction g') := by
  rw [bifundamentalDoubletFirstRep_isQuaternionicUnitary.quaternionMul_mul, bifundamentalDoubletFirstRep_isQuaternionicUnitary.groupAction_mul, mul_assoc, mul_assoc, ← mul_assoc (bifundamentalDoubletFirstRep.quaternionMul a'), ← bifundamentalDoubletFirstRep_isQuaternionicUnitary.groupAction_commute_quaternionMul,
    mul_assoc]

theorem positiveAction_mul (k k' : SpinGaugeMonoid 2 2) : bifundamentalDoubletFirstRep.positiveAction (k * k') = bifundamentalDoubletFirstRep.positiveAction k * bifundamentalDoubletFirstRep.positiveAction k' :=
  quaternionMul_mul_groupAction_mul _ _ _ _

theorem positiveAction_mul_apply (k k' : SpinGaugeMonoid 2 2) (v : MatterSpace) :
    bifundamentalDoubletFirstRep.positiveAction (k * k') v = bifundamentalDoubletFirstRep.positiveAction k (bifundamentalDoubletFirstRep.positiveAction k' v) := by rw [positiveAction_mul]; rfl

theorem positiveAction_mk_one_one_eq_groupAction (g : GaugeAmbientAlgebra 2 2) (v : MatterSpace) : bifundamentalDoubletFirstRep.positiveAction ((1 : ℍ), (1 : ℍ), g) v = bifundamentalDoubletFirstRep.groupAction g v := by
  show (bifundamentalDoubletFirstRep.quaternionMul (1 : ℍ) * bifundamentalDoubletFirstRep.groupAction g) v = _
  rw [bifundamentalDoubletFirstRep_isQuaternionicUnitary.quaternionMul_one, one_mul]

theorem positiveAction_rotationLift_one_apply (α : ℝ) (v : MatterSpace) : bifundamentalDoubletFirstRep.positiveAction (rotationLift α 1) v = bifundamentalDoubletFirstRep.quaternionMul (quaternionExpJ (-α / 2)) v := by
  show (bifundamentalDoubletFirstRep.quaternionMul (quaternionExpJ (-α / 2)) * bifundamentalDoubletFirstRep.groupAction 1) v = _
  rw [bifundamentalDoubletFirstRep_isQuaternionicUnitary.groupAction_one, mul_one]

theorem groupAction_positiveAction_rotationLift_comm (g : GaugeAmbientAlgebra 2 2) (α : ℝ) (v : MatterSpace) :
    bifundamentalDoubletFirstRep.groupAction g (bifundamentalDoubletFirstRep.positiveAction (rotationLift α 1) v) = bifundamentalDoubletFirstRep.positiveAction (rotationLift α 1) (bifundamentalDoubletFirstRep.groupAction g v) := by
  rw [positiveAction_rotationLift_one_apply, positiveAction_rotationLift_one_apply]
  rw [← ContinuousLinearMap.mul_apply, bifundamentalDoubletFirstRep_isQuaternionicUnitary.groupAction_commute_quaternionMul, ContinuousLinearMap.mul_apply]

theorem quaternionExpJ_zero : quaternionExpJ 0 = 1 := by
  ext <;> simp [quaternionExpJ, quaternionMk]

theorem rotationLift_zero (h : GaugeAmbientAlgebra 2 2) : rotationLift 0 h = ((1 : ℍ), (1 : ℍ), h) := by
  simp [rotationLift, quaternionExpJ_zero]

theorem norm_quaternionExpJ (t : ℝ) : ‖quaternionExpJ t‖ = 1 := by
  have h : Quaternion.normSq (quaternionExpJ t) = 1 := by
    rw [Quaternion.normSq_def']; simp [quaternionExpJ, quaternionMk, Real.cos_sq_add_sin_sq]
  have h2 := Quaternion.normSq_eq_norm_mul_self (quaternionExpJ t)
  rw [h] at h2
  have h3 := norm_nonneg (quaternionExpJ t)
  exact le_antisymm (by nlinarith) (by nlinarith)

section
variable [hA : Fact FrameChangeActionProperties]

theorem equationSymmetryAction_mul {k k' : SpinGaugeMonoid 2 2} (hk : k ∈ unitary (SpinGaugeMonoid 2 2)) (hk' : k' ∈ unitary (SpinGaugeMonoid 2 2)) (y : EquationSpace) :
    equationSymmetryAction (k * k') y = equationSymmetryAction k (equationSymmetryAction k' y) := (hA.out.1 k k' hk hk').2.1 y
theorem norm_equationSymmetryAction {k : SpinGaugeMonoid 2 2} (hk : k ∈ unitary (SpinGaugeMonoid 2 2)) (y : EquationSpace) : ‖equationSymmetryAction k y‖ = ‖y‖ :=
  (hA.out.1 k k hk hk).2.2.2.2.1 y
theorem eval_conjugate_positiveAction {k : SpinGaugeMonoid 2 2} (hk : k ∈ unitary (SpinGaugeMonoid 2 2)) (e : BoundedPolynomialMap) (v : MatterSpace) :
    (e.conjugate k).eval (bifundamentalDoubletFirstRep.positiveAction k v) = equationSymmetryAction k (e.eval v) := (hA.out.1 k k hk hk).2.2.2.2.2.1 e v
theorem conjugate_eq_conjugate_of_isEquivariant {k : SpinGaugeMonoid 2 2} (hk : k ∈ unitary (SpinGaugeMonoid 2 2)) {e : BoundedPolynomialMap} (he : e.IsEquivariant) :
    e.conjugate k = e.conjugate (k.1, k.2.1, 1) := ((hA.out.1 k k hk hk).2.2.2.2.2.2.1 e he).2
theorem rotationLift_mem_unitary (α : ℝ) {h : GaugeAmbientAlgebra 2 2} (hh : h ∈ unitary (GaugeAmbientAlgebra 2 2)) : rotationLift α h ∈ unitary (SpinGaugeMonoid 2 2) := by
  obtain ⟨-, -, -, -, h, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -⟩ := hA.out; exact h α _ hh
theorem rotationLift_add_mul (α β : ℝ) (h h' : GaugeAmbientAlgebra 2 2) : rotationLift (α + β) (h * h') = rotationLift α h * rotationLift β h' := by
  obtain ⟨-, -, -, -, -, h, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -⟩ := hA.out; exact h α β _ _
theorem negationLift_eq_rotationLift : negationLift = rotationLift (-Real.pi) imaginaryUnitGauge := by
  obtain ⟨-, -, -, -, -, -, h, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -⟩ := hA.out; exact h
theorem imaginaryUnitGauge_mem_unitary : imaginaryUnitGauge ∈ unitary (GaugeAmbientAlgebra 2 2) := by
  obtain ⟨-, -, -, -, -, -, -, -, h, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -⟩ := hA.out; exact h
theorem torusExp_mem_unitary (y : Fin 4 → ℝ) (θ : ℝ) : torusExp y θ ∈ unitary (GaugeAmbientAlgebra 2 2) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, h, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -⟩ := hA.out; exact h y θ
theorem exists_continuousLinearMap_eval : ∃ L : BoundedPolynomialMap →L[ℝ] MatterSpace → EquationSpace, ∀ e v, L e v = e.eval v := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -, -, -, -⟩ := hA.out; exact h
theorem contDiff_eval : ContDiff ℝ ∞ (fun p : BoundedPolynomialMap × MatterSpace => p.1.eval p.2) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -, -, -⟩ := hA.out; exact h
theorem contDiff_equationSymmetryAction : ContDiff ℝ ∞ (equationSymmetryAction : SpinGaugeMonoid 2 2 → _) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h⟩ := hA.out; exact h

theorem rotationLift_one_mem_unitary (α : ℝ) : rotationLift α 1 ∈ unitary (SpinGaugeMonoid 2 2) := rotationLift_mem_unitary α (one_mem _)
theorem rotationLift_one_add (α β : ℝ) : rotationLift (α + β) 1 = rotationLift α 1 * rotationLift β 1 := by
  have := rotationLift_add_mul α β 1 1; rwa [mul_one] at this
theorem rotationLift_zero_one : rotationLift 0 (1 : GaugeAmbientAlgebra 2 2) = 1 := by rw [rotationLift_zero]; rfl
theorem star_rotationLift_one (α : ℝ) : star (rotationLift α 1) = rotationLift (-α) 1 := by
  have h1 : rotationLift α 1 * rotationLift (-α) 1 = 1 := by rw [← rotationLift_one_add, add_neg_cancel, rotationLift_zero_one]
  calc star (rotationLift α 1) = star (rotationLift α 1) * (rotationLift α 1 * rotationLift (-α) 1) := by rw [h1, mul_one]
    _ = rotationLift (-α) 1 := by rw [← mul_assoc, Unitary.star_mul_self_of_mem (rotationLift_one_mem_unitary α), one_mul]
theorem mk_one_one_mem_unitary {g : GaugeAmbientAlgebra 2 2} (hg : g ∈ unitary (GaugeAmbientAlgebra 2 2)) : ((1 : ℍ), (1 : ℍ), g) ∈ unitary (SpinGaugeMonoid 2 2) := by
  rw [← rotationLift_zero]; exact rotationLift_mem_unitary 0 hg
theorem negationLift_mem_unitary : negationLift ∈ unitary (SpinGaugeMonoid 2 2) := by rw [negationLift_eq_rotationLift]; exact rotationLift_mem_unitary _ imaginaryUnitGauge_mem_unitary

def rotatedNonlinearity (N : ℂ → MatterSpace → EquationSpace) (α : ℝ) (z : ℂ) (v : MatterSpace) : EquationSpace :=
  equationSymmetryAction (rotationLift α 1) (N z (bifundamentalDoubletFirstRep.positiveAction (rotationLift (-α) 1) v))

theorem rotatedNonlinearity_add_pi_neg {R₁ R₂ : ℝ} {N : ℂ → MatterSpace → EquationSpace} (hN : AnnularEquivariantPerturbation R₁ R₂ N) (α : ℝ) (z : ℂ) :
    rotatedNonlinearity N (α + Real.pi) (-z) = rotatedNonlinearity N α z := by
  funext v
  unfold rotatedNonlinearity
  have hzK : negationLift = rotationLift (-Real.pi) 1 * rotationLift 0 imaginaryUnitGauge := by rw [negationLift_eq_rotationLift, ← rotationLift_add_mul, add_zero, one_mul]
  have hK : rotationLift 0 imaginaryUnitGauge * ((1 : ℍ), (1 : ℍ), star imaginaryUnitGauge) = 1 := by
    rw [← rotationLift_zero, ← rotationLift_add_mul, add_zero, Unitary.mul_star_self_of_mem imaginaryUnitGauge_mem_unitary, rotationLift_zero_one]
  set w := bifundamentalDoubletFirstRep.positiveAction (rotationLift (-α) 1) v with hw
  have h1 : bifundamentalDoubletFirstRep.positiveAction (rotationLift (-(α + Real.pi)) 1) v = bifundamentalDoubletFirstRep.positiveAction negationLift (bifundamentalDoubletFirstRep.groupAction (star imaginaryUnitGauge) w) := by
    rw [← positiveAction_mk_one_one_eq_groupAction (star imaginaryUnitGauge), ← positiveAction_mul_apply, hzK, mul_assoc, hK, mul_one, hw, ← positiveAction_mul_apply, ← rotationLift_one_add]
    congr 2; ring
  have h2 : N (-z) (bifundamentalDoubletFirstRep.positiveAction negationLift (bifundamentalDoubletFirstRep.groupAction (star imaginaryUnitGauge) w)) = equationSymmetryAction negationLift (N z (bifundamentalDoubletFirstRep.groupAction (star imaginaryUnitGauge) w)) := by
    have := hN.map_negationLift (-z) (bifundamentalDoubletFirstRep.groupAction (star imaginaryUnitGauge) w); rwa [neg_neg] at this
  rw [h1, h2, hN.map_groupAction z _ (Unitary.star_mem imaginaryUnitGauge_mem_unitary), ← equationSymmetryAction_mul (rotationLift_one_mem_unitary _) negationLift_mem_unitary,
    ← equationSymmetryAction_mul (mul_mem (rotationLift_one_mem_unitary _) negationLift_mem_unitary) (mk_one_one_mem_unitary (Unitary.star_mem imaginaryUnitGauge_mem_unitary))]
  congr 1
  rw [hzK, ← rotationLift_zero, mul_assoc, mul_assoc, ← rotationLift_add_mul, Unitary.mul_star_self_of_mem imaginaryUnitGauge_mem_unitary, add_zero,
    rotationLift_zero_one, mul_one, ← rotationLift_one_add]
  congr 1; ring

theorem rotatedNonlinearity_add_int_mul_pi {R₁ R₂ : ℝ} {N : ℂ → MatterSpace → EquationSpace} (hN : AnnularEquivariantPerturbation R₁ R₂ N) (n : ℤ) (α : ℝ) (z : ℂ) :
    rotatedNonlinearity N (α + Real.pi * n) ((-1 : ℂ) ^ n * z) = rotatedNonlinearity N α z := by
  have h0 : (-1 : ℂ) ≠ 0 := by norm_num
  refine Int.induction_on n ?_ ?_ ?_
  · simp
  · intro i ih
    have e1 : α + Real.pi * ((i : ℤ) + 1 : ℤ) = (α + Real.pi * (i : ℤ)) + Real.pi := by push_cast; ring
    have e2 : (-1 : ℂ) ^ ((i : ℤ) + 1) * z = -((-1 : ℂ) ^ (i : ℤ) * z) := by
      rw [zpow_add_one₀ h0]; ring
    rw [e1, e2, rotatedNonlinearity_add_pi_neg hN, ih]
  · intro i ih
    have h := rotatedNonlinearity_add_pi_neg hN (α + Real.pi * ((-(i : ℤ) - 1 : ℤ))) ((-1 : ℂ) ^ (-(i : ℤ) - 1) * z)
    have e1 : α + Real.pi * ((-(i : ℤ) - 1 : ℤ)) + Real.pi = α + Real.pi * (-(i : ℤ) : ℤ) := by
      push_cast; ring
    have e2 : -((-1 : ℂ) ^ (-(i : ℤ) - 1) * z) = (-1 : ℂ) ^ (-(i : ℤ)) * z := by
      rw [zpow_sub_one₀ h0]; simp
    rw [e1, e2, ih] at h
    exact h.symm

theorem rhsFromZetaFrame_eq_rotatedNonlinearity (N : ℂ → MatterSpace → EquationSpace) (x : RealFourSpace) (v : MatterSpace) :
    rhsFromZetaFrame N x v = rotatedNonlinearity N (Complex.arg (planeComplexCoord x) / 2) (threeHalvesPow (planeComplexCoord x)) v := by
  simp only [rhsFromZetaFrame, DeckPeriodicTubeSolutions.toZetaFrame, DeckPeriodicTubeSolutions.spinFrameChange, rotatedNonlinearity, star_rotationLift_one]
end

theorem exists_int_eq_arg_add_two_pi_mul_of_norm_mul_exp_eq {u : ℂ} (hu : u ≠ 0) (t : ℝ) (ht : (‖u‖ : ℂ) * Complex.exp (t * Complex.I) = u) :
    ∃ n : ℤ, t = Complex.arg u + 2 * Real.pi * n := by
  have h2 := Complex.norm_mul_exp_arg_mul_I u
  have hn0 : (‖u‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hu
  have h3 : Complex.exp (t * Complex.I) = Complex.exp (Complex.arg u * Complex.I) :=
    mul_left_cancel₀ hn0 (ht.trans h2.symm)
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h3
  refine ⟨n, ?_⟩
  have := congrArg Complex.im hn
  simp at this
  linarith

theorem log_eq_log_norm_add_arg_mul_I {u : ℂ} : Complex.log u = (Real.log ‖u‖ : ℂ) + (Complex.arg u : ℂ) * Complex.I :=
  Complex.ext (by simp [Complex.log_re]) (by simp [Complex.log_im])

theorem threeHalvesPow_eq_exp_log_mul {u : ℂ} (hu : u ≠ 0) :
    threeHalvesPow u = Complex.exp (((Real.log ‖u‖ : ℂ) + (Complex.arg u : ℂ) * Complex.I) * (3 / 2)) := by
  rw [threeHalvesPow, Complex.cpow_def_of_ne_zero hu, log_eq_log_norm_add_arg_mul_I]

theorem exp_arg_add_mul_threeHalves_eq_mul_threeHalvesPow {u : ℂ} (hu : u ≠ 0) (s : ℝ) :
    Complex.exp (((Real.log ‖u‖ : ℂ) + ((Complex.arg u + s : ℝ) : ℂ) * Complex.I) * (3 / 2)) =
      Complex.exp ((3 / 2 * s : ℝ) * Complex.I) * threeHalvesPow u := by
  rw [threeHalvesPow_eq_exp_log_mul hu, ← Complex.exp_add]; congr 1; push_cast; ring

theorem exp_three_pi_mul_I : Complex.exp ((3 * Real.pi : ℝ) * Complex.I) = -1 := by
  have : ((3 * Real.pi : ℝ) : ℂ) * Complex.I = Real.pi * Complex.I + 2 * Real.pi * Complex.I := by
    push_cast; ring
  rw [this, Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_two_pi_mul_I]; ring

theorem exp_three_pi_int_mul_I_eq_neg_one_zpow (n : ℤ) : Complex.exp ((3 / 2 * (2 * Real.pi * n) : ℝ) * Complex.I) = (-1 : ℂ) ^ n := by
  have : ((3 / 2 * (2 * Real.pi * n) : ℝ) : ℂ) * Complex.I = n * (((3 * Real.pi : ℝ) : ℂ) * Complex.I) := by
    push_cast; ring
  rw [this, Complex.exp_int_mul, exp_three_pi_mul_I]

theorem exists_threeHalvesPow_rotate_eq_neg_one_zpow_mul (β : ℝ) {u : ℂ} (hu : u * Complex.exp (-β * Complex.I) ∈ Complex.slitPlane) :
    u ≠ 0 ∧ ∃ n : ℤ, (β + Complex.arg (u * Complex.exp (-β * Complex.I))) / 2 = Complex.arg u / 2 + Real.pi * n ∧
      Complex.exp (3 / 2 * β * Complex.I) * threeHalvesPow (u * Complex.exp (-β * Complex.I)) = (-1 : ℂ) ^ n * threeHalvesPow u := by
  set w := u * Complex.exp (-β * Complex.I) with hw
  have hw0 : w ≠ 0 := Complex.slitPlane_ne_zero hu
  have hu0 : u ≠ 0 := by rintro rfl; simp [hw] at hw0
  have hnw : ‖w‖ = ‖u‖ := by
    rw [hw, norm_mul, show -(β : ℂ) * Complex.I = ((-β : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  refine ⟨hu0, ?_⟩
  obtain ⟨n, hn⟩ := exists_int_eq_arg_add_two_pi_mul_of_norm_mul_exp_eq hu0 (β + Complex.arg w) (by
    have h2 := Complex.norm_mul_exp_arg_mul_I w
    rw [hnw] at h2
    calc (‖u‖ : ℂ) * Complex.exp (((β + Complex.arg w : ℝ) : ℂ) * Complex.I)
        = Complex.exp (β * Complex.I) * ((‖u‖ : ℂ) * Complex.exp (Complex.arg w * Complex.I)) := by
          rw [← mul_assoc, mul_comm (Complex.exp _), mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
      _ = u := by
          rw [h2, hw, ← mul_assoc, mul_comm (Complex.exp _), mul_assoc, ← Complex.exp_add]
          simp)
  refine ⟨n, by rw [hn]; ring, ?_⟩
  rw [threeHalvesPow_eq_exp_log_mul hw0, hnw, ← Complex.exp_add]
  have := exp_arg_add_mul_threeHalves_eq_mul_threeHalvesPow hu0 (2 * Real.pi * n)
  rw [exp_three_pi_int_mul_I_eq_neg_one_zpow] at this
  rw [← this, ← hn]; congr 1; push_cast; ring

end RotatedNonlinearity
end MonopoleEquations
