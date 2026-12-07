import MonopoleEquations.GaugeRepresentations.ConjugationLiftsAndKernels
import MonopoleEquations.GaugeRepresentations.QuaternionCoordinates
open scoped Quaternion RealInnerProductSpace ContDiff
noncomputable section
namespace MonopoleEquations.ConjugateFactorLift
variable {r s : ℕ}

theorem conjFactor_fst (b : Fin s) (g : GaugeAmbientAlgebra r s) : (GaugeAmbientAlgebra.conjFactor b g).1 = g.1 := rfl
theorem conjFactor_snd (b : Fin s) (g : GaugeAmbientAlgebra r s) (c : Fin s) :
    (GaugeAmbientAlgebra.conjFactor b g).2 c = if c = b then star (g.2 c) else g.2 c := rfl

def conjFactorCLM (b : Fin s) : GaugeAmbientAlgebra r s →L[ℝ] GaugeAmbientAlgebra r s := LinearMap.toContinuousLinearMap
  { toFun := GaugeAmbientAlgebra.conjFactor b
    map_add' := fun x y => Prod.ext rfl (funext fun c => by
      simp only [conjFactor_snd, Prod.snd_add, Pi.add_apply]; split_ifs <;> simp)
    map_smul' := fun t x => Prod.ext rfl (funext fun c => by
      simp only [conjFactor_snd, Prod.smul_snd, Pi.smul_apply, RingHom.id_apply]; split_ifs <;> simp) }

theorem conjFactorCLM_apply (b : Fin s) (g : GaugeAmbientAlgebra r s) : conjFactorCLM b g = GaugeAmbientAlgebra.conjFactor b g := rfl

theorem conjFactor_mul (b : Fin s) (g h : GaugeAmbientAlgebra r s) : GaugeAmbientAlgebra.conjFactor b (g * h) = GaugeAmbientAlgebra.conjFactor b g * GaugeAmbientAlgebra.conjFactor b h :=
  Prod.ext rfl (funext fun c => by
    simp only [conjFactor_snd, Prod.snd_mul, Pi.mul_apply]; split_ifs <;> simp)

theorem conjFactor_sub (b : Fin s) (g h : GaugeAmbientAlgebra r s) : GaugeAmbientAlgebra.conjFactor b (g - h) = GaugeAmbientAlgebra.conjFactor b g - GaugeAmbientAlgebra.conjFactor b h :=
  map_sub (conjFactorCLM b) g h

theorem conjFactor_star (b : Fin s) (g : GaugeAmbientAlgebra r s) : GaugeAmbientAlgebra.conjFactor b (star g) = star (GaugeAmbientAlgebra.conjFactor b g) :=
  Prod.ext rfl (funext fun c => by
    simp only [conjFactor_snd, Prod.snd_star, Pi.star_apply]; split_ifs <;> simp)

theorem conjFactor_conjFactor (b : Fin s) (g : GaugeAmbientAlgebra r s) : GaugeAmbientAlgebra.conjFactor b (GaugeAmbientAlgebra.conjFactor b g) = g :=
  Prod.ext rfl (funext fun c => by
    simp only [conjFactor_snd]; split_ifs <;> simp)

theorem conjFactor_one (b : Fin s) : GaugeAmbientAlgebra.conjFactor b (1 : GaugeAmbientAlgebra r s) = 1 :=
  Prod.ext rfl (funext fun c => by
    simp only [conjFactor_snd, Prod.snd_one, Pi.one_apply]; split_ifs <;> simp)

theorem conjFactor_mem_unitary (b : Fin s) {g : GaugeAmbientAlgebra r s} (hg : g ∈ unitary (GaugeAmbientAlgebra r s)) :
    GaugeAmbientAlgebra.conjFactor b g ∈ unitary (GaugeAmbientAlgebra r s) := by
  rw [mem_unitary_iff] at hg ⊢
  refine ⟨hg.1, fun c => ?_⟩
  rw [conjFactor_snd]; split_ifs
  · rw [norm_star]; exact hg.2 c
  · exact hg.2 c

theorem conjFactorDifferential_apply (b : Fin s) (ξ : InfinitesimalGaugeAlgebra r s) (α : GaugeAlgebraBasisIndex r s) :
    InfinitesimalGaugeAlgebra.conjFactorDifferential b ξ α = Sum.elim (fun _ => (1 : ℝ)) (fun c => if c = b then -1 else 1) α.factor * ξ α := rfl

theorem conjFactorDifferential_inl (b : Fin s) (ξ : InfinitesimalGaugeAlgebra r s) (p : Fin r × Fin 3) : InfinitesimalGaugeAlgebra.conjFactorDifferential b ξ (.inl p) = ξ (.inl p) := by
  rw [conjFactorDifferential_apply]; simp [GaugeAlgebraBasisIndex.factor]

theorem conjFactorDifferential_inr (b : Fin s) (ξ : InfinitesimalGaugeAlgebra r s) (c : Fin s) :
    InfinitesimalGaugeAlgebra.conjFactorDifferential b ξ (.inr c) = if c = b then -ξ (.inr c) else ξ (.inr c) := by
  rw [conjFactorDifferential_apply]; simp only [GaugeAlgebraBasisIndex.factor, Sum.map_inr, id, Sum.elim_inr]; split_ifs <;> ring

theorem toGaugeAlgebra_conjFactorDifferential (b : Fin s) (ξ : InfinitesimalGaugeAlgebra r s) : InfinitesimalGaugeAlgebra.toGaugeAlgebra (InfinitesimalGaugeAlgebra.conjFactorDifferential b ξ) = GaugeAmbientAlgebra.conjFactor b (InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ) := by
  refine Prod.ext (funext fun a => ?_) (funext fun c => ?_)
  · show (imaginaryQuaternion fun k => InfinitesimalGaugeAlgebra.conjFactorDifferential b ξ (.inl (a, k))) = imaginaryQuaternion fun k => ξ (.inl (a, k))
    simp only [conjFactorDifferential_inl]
  · show (⟨0, InfinitesimalGaugeAlgebra.conjFactorDifferential b ξ (.inr c)⟩ : ℂ) = if c = b then star (⟨0, ξ (.inr c)⟩ : ℂ) else ⟨0, ξ (.inr c)⟩
    rw [conjFactorDifferential_inr]; split_ifs <;> apply Complex.ext <;> simp

theorem ofGaugeAlgebra_conjFactor (b : Fin s) (g : GaugeAmbientAlgebra r s) : InfinitesimalGaugeAlgebra.ofGaugeAlgebra (GaugeAmbientAlgebra.conjFactor b g) = InfinitesimalGaugeAlgebra.conjFactorDifferential b (InfinitesimalGaugeAlgebra.ofGaugeAlgebra g) := by
  ext (⟨a, k⟩ | c)
  · rw [conjFactorDifferential_inl]; rfl
  · rw [conjFactorDifferential_inr]
    show ((GaugeAmbientAlgebra.conjFactor b g).2 c).im = _
    rw [conjFactor_snd]; split_ifs <;> simp [InfinitesimalGaugeAlgebra.ofGaugeAlgebra]

theorem conjFactorDifferential_conjFactorDifferential (b : Fin s) (ξ : InfinitesimalGaugeAlgebra r s) : InfinitesimalGaugeAlgebra.conjFactorDifferential b (InfinitesimalGaugeAlgebra.conjFactorDifferential b ξ) = ξ := by
  ext (p | c)
  · simp only [conjFactorDifferential_inl]
  · simp only [conjFactorDifferential_inr]; split_ifs <;> simp

theorem bracket_eq_ofGaugeAlgebra_commutator (ξ η : InfinitesimalGaugeAlgebra r s) :
    InfinitesimalGaugeAlgebra.bracket ξ η = InfinitesimalGaugeAlgebra.ofGaugeAlgebra (InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ * InfinitesimalGaugeAlgebra.toGaugeAlgebra η - InfinitesimalGaugeAlgebra.toGaugeAlgebra η * InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ) := by
  simp [InfinitesimalGaugeAlgebra.bracket]

theorem adjointAction_eq (g : GaugeAmbientAlgebra r s) (ξ : InfinitesimalGaugeAlgebra r s) : InfinitesimalGaugeAlgebra.adjointAction g ξ = InfinitesimalGaugeAlgebra.ofGaugeAlgebra (g * InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ * star g) := by
  simp [InfinitesimalGaugeAlgebra.adjointAction, InfinitesimalGaugeAlgebra.mulLeftRight]

theorem conjFactorDifferential_bracket (b : Fin s) (ξ η : InfinitesimalGaugeAlgebra r s) :
    InfinitesimalGaugeAlgebra.conjFactorDifferential b (InfinitesimalGaugeAlgebra.bracket ξ η) = InfinitesimalGaugeAlgebra.bracket (InfinitesimalGaugeAlgebra.conjFactorDifferential b ξ) (InfinitesimalGaugeAlgebra.conjFactorDifferential b η) := by
  rw [bracket_eq_ofGaugeAlgebra_commutator, bracket_eq_ofGaugeAlgebra_commutator, ← ofGaugeAlgebra_conjFactor, conjFactor_sub, conjFactor_mul, conjFactor_mul, toGaugeAlgebra_conjFactorDifferential, toGaugeAlgebra_conjFactorDifferential]

theorem inner_conjFactorDifferential (b : Fin s) (ξ η : InfinitesimalGaugeAlgebra r s) : ⟪InfinitesimalGaugeAlgebra.conjFactorDifferential b ξ, InfinitesimalGaugeAlgebra.conjFactorDifferential b η⟫ = ⟪ξ, η⟫ := by
  simp only [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun α _ => ?_
  rcases α with p | c
  · simp only [conjFactorDifferential_inl]
  · simp only [conjFactorDifferential_inr]; split_ifs <;> simp

theorem conjFactorDifferential_adjointAction (b : Fin s) (g : GaugeAmbientAlgebra r s) (ξ : InfinitesimalGaugeAlgebra r s) :
    InfinitesimalGaugeAlgebra.conjFactorDifferential b (InfinitesimalGaugeAlgebra.adjointAction g ξ) = InfinitesimalGaugeAlgebra.adjointAction (GaugeAmbientAlgebra.conjFactor b g) (InfinitesimalGaugeAlgebra.conjFactorDifferential b ξ) := by
  rw [adjointAction_eq, adjointAction_eq, ← ofGaugeAlgebra_conjFactor, conjFactor_mul, conjFactor_mul, conjFactor_star, toGaugeAlgebra_conjFactorDifferential]

theorem contDiff_conjFactor (b : Fin s) : ContDiff ℝ ∞ (GaugeAmbientAlgebra.conjFactor b : GaugeAmbientAlgebra r s → GaugeAmbientAlgebra r s) :=
  (conjFactorCLM b).contDiff

end MonopoleEquations.ConjugateFactorLift

namespace MonopoleEquations
open ConjugateFactorLift

theorem conjFactorIsAutomorphism : ConjFactorIsAutomorphism := fun _ _ b =>
  ⟨conjFactor_mul b, fun g => ⟨conjFactor_star b g, conjFactor_conjFactor b g, conjFactor_mem_unitary b⟩, conjFactor_one b,
    fun ξ => ⟨toGaugeAlgebra_conjFactorDifferential b ξ, conjFactorDifferential_conjFactorDifferential b ξ⟩, fun ξ η => ⟨conjFactorDifferential_bracket b ξ η, inner_conjFactorDifferential b ξ η⟩,
    conjFactorDifferential_adjointAction b, contDiff_conjFactor b⟩

instance instFactConjFactorIsAutomorphism : Fact ConjFactorIsAutomorphism := ⟨conjFactorIsAutomorphism⟩

end MonopoleEquations
