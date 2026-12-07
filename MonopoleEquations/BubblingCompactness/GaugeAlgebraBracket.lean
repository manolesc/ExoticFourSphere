import MonopoleEquations.BubblingCompactness.ScaleWeightedJetBounds
import MonopoleEquations.GaugeRepresentations.QuaternionCoordinates
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations.InfinitesimalActionBracket
variable {r s : ℕ}

theorem toGaugeAlgebra_fst_apply (ξ : InfinitesimalGaugeAlgebra r s) (a : Fin r) :
    (InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ).1 a = imaginaryQuaternion fun k => ξ (.inl (a, k)) := rfl
theorem toGaugeAlgebra_snd_apply (ξ : InfinitesimalGaugeAlgebra r s) (b : Fin s) : (InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ).2 b = ⟨0, ξ (.inr b)⟩ := rfl
theorem ofGaugeAlgebra_inl (g : GaugeAmbientAlgebra r s) (a : Fin r) (k : Fin 3) :
    InfinitesimalGaugeAlgebra.ofGaugeAlgebra g (.inl (a, k)) = imCoords (g.1 a) k := rfl
theorem ofGaugeAlgebra_inr (g : GaugeAmbientAlgebra r s) (b : Fin s) : InfinitesimalGaugeAlgebra.ofGaugeAlgebra g (.inr b) = (g.2 b).im := rfl
theorem bracket_eq_ofGaugeAlgebra_commutator (ξ η : InfinitesimalGaugeAlgebra r s) :
    InfinitesimalGaugeAlgebra.bracket ξ η = InfinitesimalGaugeAlgebra.ofGaugeAlgebra (InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ * InfinitesimalGaugeAlgebra.toGaugeAlgebra η - InfinitesimalGaugeAlgebra.toGaugeAlgebra η * InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ) := rfl

theorem ofGaugeAlgebra_toGaugeAlgebra (ξ : InfinitesimalGaugeAlgebra r s) : InfinitesimalGaugeAlgebra.ofGaugeAlgebra (InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ) = ξ := by
  ext (⟨a, k⟩ | b)
  · rw [ofGaugeAlgebra_inl, toGaugeAlgebra_fst_apply]; fin_cases k <;> simp [imCoords]
  · rw [ofGaugeAlgebra_inr, toGaugeAlgebra_snd_apply]

theorem toGaugeAlgebra_injective : Function.Injective (InfinitesimalGaugeAlgebra.toGaugeAlgebra : InfinitesimalGaugeAlgebra r s → GaugeAmbientAlgebra r s) :=
  Function.LeftInverse.injective ofGaugeAlgebra_toGaugeAlgebra

theorem star_toGaugeAlgebra (ξ : InfinitesimalGaugeAlgebra r s) : star (InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ) = -InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ := by
  refine Prod.ext (funext fun a => ?_) (funext fun b => ?_)
  · simp only [Prod.fst_star, Prod.fst_neg, Pi.star_apply, Pi.neg_apply, toGaugeAlgebra_fst_apply]
    ext <;> simp
  · simp only [Prod.snd_star, Prod.snd_neg, Pi.star_apply, Pi.neg_apply, toGaugeAlgebra_snd_apply]
    apply Complex.ext <;> simp

theorem toGaugeAlgebra_ofGaugeAlgebra_of_star_eq_neg {g : GaugeAmbientAlgebra r s} (hg : star g = -g) : InfinitesimalGaugeAlgebra.toGaugeAlgebra (InfinitesimalGaugeAlgebra.ofGaugeAlgebra g) = g := by
  refine Prod.ext (funext fun a => ?_) (funext fun b => ?_)
  · have h : star (g.1 a) = -g.1 a := congrFun (congrArg Prod.fst hg) a
    exact imaginaryQuaternion_imCoords h
  · have h : star (g.2 b) = -g.2 b := congrFun (congrArg Prod.snd hg) b
    have h2 := congrArg Complex.re h
    simp only [Complex.star_def, Complex.conj_re, Complex.neg_re] at h2
    rw [toGaugeAlgebra_snd_apply, ofGaugeAlgebra_inr]
    apply Complex.ext
    · simp; linarith
    · simp

theorem toGaugeAlgebra_bracket (ξ η : InfinitesimalGaugeAlgebra r s) :
    InfinitesimalGaugeAlgebra.toGaugeAlgebra (InfinitesimalGaugeAlgebra.bracket ξ η) = InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ * InfinitesimalGaugeAlgebra.toGaugeAlgebra η - InfinitesimalGaugeAlgebra.toGaugeAlgebra η * InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ := by
  rw [bracket_eq_ofGaugeAlgebra_commutator]
  apply toGaugeAlgebra_ofGaugeAlgebra_of_star_eq_neg
  simp only [star_sub, star_mul, star_toGaugeAlgebra, neg_mul_neg]
  abel

theorem bracket_skew (ξ η : InfinitesimalGaugeAlgebra r s) : InfinitesimalGaugeAlgebra.bracket ξ η = -InfinitesimalGaugeAlgebra.bracket η ξ := by
  apply toGaugeAlgebra_injective
  rw [map_neg, toGaugeAlgebra_bracket, toGaugeAlgebra_bracket]; abel

theorem ring_commutator_commutator_eq_sub {R : Type*} [Ring R] (x y z : R) :
    (x * y - y * x) * z - z * (x * y - y * x) =
      x * (y * z - z * y) - (y * z - z * y) * x - (y * (x * z - z * x) - (x * z - z * x) * y) := by
  noncomm_ring

theorem bracket_bracket (ξ η : InfinitesimalGaugeAlgebra r s) : InfinitesimalGaugeAlgebra.bracket (InfinitesimalGaugeAlgebra.bracket ξ η) = InfinitesimalGaugeAlgebra.bracket ξ * InfinitesimalGaugeAlgebra.bracket η - InfinitesimalGaugeAlgebra.bracket η * InfinitesimalGaugeAlgebra.bracket ξ := by
  ext1 ζ
  apply toGaugeAlgebra_injective
  have h : (InfinitesimalGaugeAlgebra.bracket ξ * InfinitesimalGaugeAlgebra.bracket η - InfinitesimalGaugeAlgebra.bracket η * InfinitesimalGaugeAlgebra.bracket ξ) ζ =
      InfinitesimalGaugeAlgebra.bracket ξ (InfinitesimalGaugeAlgebra.bracket η ζ) - InfinitesimalGaugeAlgebra.bracket η (InfinitesimalGaugeAlgebra.bracket ξ ζ) := rfl
  rw [h, map_sub, toGaugeAlgebra_bracket, toGaugeAlgebra_bracket, toGaugeAlgebra_bracket, toGaugeAlgebra_bracket, toGaugeAlgebra_bracket, toGaugeAlgebra_bracket]
  exact ring_commutator_commutator_eq_sub (InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ) (InfinitesimalGaugeAlgebra.toGaugeAlgebra η) (InfinitesimalGaugeAlgebra.toGaugeAlgebra ζ)

def traceForm (g : GaugeAmbientAlgebra r s) : ℝ := ∑ a, (g.1 a).re + ∑ b, (g.2 b).re

theorem traceForm_sub (g h : GaugeAmbientAlgebra r s) : traceForm (g - h) = traceForm g - traceForm h := by
  simp [traceForm, Finset.sum_sub_distrib]; ring

theorem traceForm_mul_comm (g h : GaugeAmbientAlgebra r s) : traceForm (g * h) = traceForm (h * g) := by
  simp only [traceForm, Prod.fst_mul, Prod.snd_mul, Pi.mul_apply]
  congr 1
  · refine Finset.sum_congr rfl fun a _ => ?_
    simp only [Quaternion.re_mul]; ring
  · refine Finset.sum_congr rfl fun a _ => ?_
    simp only [Complex.mul_re]; ring

theorem inner_eq_neg_traceForm_mul (ξ η : InfinitesimalGaugeAlgebra r s) : ⟪ξ, η⟫ = -traceForm (InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ * InfinitesimalGaugeAlgebra.toGaugeAlgebra η) := by
  simp only [traceForm, Prod.fst_mul, Prod.snd_mul, Pi.mul_apply, toGaugeAlgebra_fst_apply, toGaugeAlgebra_snd_apply, PiLp.inner_apply,
    Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_three, Quaternion.re_mul,
    Complex.mul_re, imaginaryQuaternion_re, imaginaryQuaternion_imI, imaginaryQuaternion_imJ, imaginaryQuaternion_imK, RCLike.inner_apply, conj_trivial]
  rw [neg_add, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun a _ => ?_
    ring
  · refine Finset.sum_congr rfl fun a _ => ?_
    simp; ring

theorem inner_bracket_eq_neg_inner_bracket (ξ η ζ : InfinitesimalGaugeAlgebra r s) : ⟪InfinitesimalGaugeAlgebra.bracket ξ η, ζ⟫ = -⟪η, InfinitesimalGaugeAlgebra.bracket ξ ζ⟫ := by
  rw [inner_eq_neg_traceForm_mul, inner_eq_neg_traceForm_mul, toGaugeAlgebra_bracket, toGaugeAlgebra_bracket]
  generalize InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ = x
  generalize InfinitesimalGaugeAlgebra.toGaugeAlgebra η = y
  generalize InfinitesimalGaugeAlgebra.toGaugeAlgebra ζ = z
  have h1 : (x * y - y * x) * z = x * y * z - y * x * z := by noncomm_ring
  have h2 : y * (x * z - z * x) = y * x * z - y * z * x := by noncomm_ring
  have h3 : traceForm (y * z * x) = traceForm (x * y * z) := by rw [traceForm_mul_comm, mul_assoc]
  rw [h1, h2, traceForm_sub, traceForm_sub, h3]; ring

theorem toGaugeAlgebra_couplingScale_fst_apply (t : GaugeFactor r s → ℝ) (η : InfinitesimalGaugeAlgebra r s) (a : Fin r) :
    (InfinitesimalGaugeAlgebra.toGaugeAlgebra (InfinitesimalGaugeAlgebra.couplingScale t η)).1 a = t (.inl a) • (InfinitesimalGaugeAlgebra.toGaugeAlgebra η).1 a := by
  rw [toGaugeAlgebra_fst_apply, toGaugeAlgebra_fst_apply]
  ext <;> simp [InfinitesimalGaugeAlgebra.couplingScale, GaugeAlgebraBasisIndex.factor]

theorem couplingScale_apply (t : GaugeFactor r s → ℝ) (ξ : InfinitesimalGaugeAlgebra r s) (α : GaugeAlgebraBasisIndex r s) :
    InfinitesimalGaugeAlgebra.couplingScale t ξ α = t α.factor * ξ α := rfl

theorem couplingScale_bracket (t : GaugeFactor r s → ℝ) (ξ η : InfinitesimalGaugeAlgebra r s) :
    InfinitesimalGaugeAlgebra.couplingScale t (InfinitesimalGaugeAlgebra.bracket ξ η) = InfinitesimalGaugeAlgebra.bracket ξ (InfinitesimalGaugeAlgebra.couplingScale t η) := by
  ext (⟨a, k⟩ | b)
  · rw [couplingScale_apply, bracket_eq_ofGaugeAlgebra_commutator, bracket_eq_ofGaugeAlgebra_commutator, ofGaugeAlgebra_inl, ofGaugeAlgebra_inl]
    simp only [Prod.fst_sub, Prod.fst_mul, Pi.sub_apply, Pi.mul_apply, toGaugeAlgebra_couplingScale_fst_apply,
      mul_smul_comm, smul_mul_assoc, ← smul_sub]
    fin_cases k <;> simp [imCoords, GaugeAlgebraBasisIndex.factor]
  · rw [couplingScale_apply, bracket_eq_ofGaugeAlgebra_commutator, bracket_eq_ofGaugeAlgebra_commutator, ofGaugeAlgebra_inr, ofGaugeAlgebra_inr]
    simp only [Prod.snd_sub, Prod.snd_mul, Pi.sub_apply, Pi.mul_apply]
    rw [mul_comm ((InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ).2 b), mul_comm ((InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ).2 b)]
    simp

end MonopoleEquations.InfinitesimalActionBracket
