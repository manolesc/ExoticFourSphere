import MonopoleEquations.BubblingCompactness.FieldSpinorCompactnessStatements
import MonopoleEquations.BubblingCompactness.WeightedSectionJetInequalities
open scoped ContDiff Topology RealInnerProductSpace
open Set
noncomputable section
namespace MonopoleEquations
namespace FieldSpinorJetDensity

section
variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {e : Frame} {U : Set RealFourSpace} {x : RealFourSpace}

theorem differentiableAt_of_contDiffOn_of_isOpen (hU : IsOpen U) {f : RealFourSpace → A} (hf : ContDiffOn ℝ ∞ f U) (hx : x ∈ U) :
    DifferentiableAt ℝ f x :=
  (hf.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)

theorem contDiffOn_basisVector (he : e.IsSmoothOn U) (i : Fin 4) : ContDiffOn ℝ ∞ (e.basisVector i) U :=
  he.contDiffOn.clm_apply contDiffOn_const

theorem contDiffOn_directionalDeriv (he : e.IsSmoothOn U) (i : Fin 4) {f : RealFourSpace → A}
    (hf : ContDiffOn ℝ ∞ f U) : ContDiffOn ℝ ∞ (e.directionalDeriv i f) U :=
  (hf.fderiv_of_isOpen he.isOpen (by simp)).clm_apply (contDiffOn_basisVector he i)

theorem contDiffOn_coframe (he : e.IsSmoothOn U) : ContDiffOn ℝ ∞ e.coframe U := fun x hx =>
  ((he.isInvertible x hx).contDiffAt_map_inverse.comp x
    (he.contDiffOn.contDiffAt (he.isOpen.mem_nhds hx))).contDiffWithinAt

theorem contDiffOn_structureCoeff (he : e.IsSmoothOn U) (i j k : Fin 4) : ContDiffOn ℝ ∞ (e.structureCoeff i j k) U := by
  have hl : ContDiffOn ℝ ∞ (fun x => VectorField.lieBracket ℝ (e.basisVector i) (e.basisVector j) x) U := by
    have : (fun x => VectorField.lieBracket ℝ (e.basisVector i) (e.basisVector j) x) =
        fun x => e.directionalDeriv i (e.basisVector j) x - e.directionalDeriv j (e.basisVector i) x := by
      funext x; simp [VectorField.lieBracket, Frame.directionalDeriv]
    rw [this]
    exact (contDiffOn_directionalDeriv he i (contDiffOn_basisVector he j)).sub (contDiffOn_directionalDeriv he j (contDiffOn_basisVector he i))
  have h2 := (contDiffOn_coframe he).clm_apply hl
  exact (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.comp_contDiffOn h2

theorem directionalDeriv_continuousLinearMap_apply {B B' : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup B']
    [NormedSpace ℝ B'] (i : Fin 4) (L : B →L[ℝ] B') {f : RealFourSpace → B} (hf : DifferentiableAt ℝ f x) :
    e.directionalDeriv i (fun y => L (f y)) x = L (e.directionalDeriv i f x) := by
  have h := (L.hasFDerivAt.comp x hf.hasFDerivAt).fderiv
  simp only [Frame.directionalDeriv]
  rw [show (fun y => L (f y)) = L ∘ f from rfl, h]
  rfl
end

section
variable {r s : ℕ} {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {e : Frame}
  {U : Set RealFourSpace} {A : GaugePotential r s}

theorem contDiffOn_potential_apply (hA : ContDiffOn ℝ ∞ A U) (i : Fin 4) :
    ContDiffOn ℝ ∞ (fun y => A y i) U :=
  (contDiffOn_piLp 2).1 hA i

theorem contDiffOn_fieldStrength (he : e.IsSmoothOn U) (hA : ContDiffOn ℝ ∞ A U) (i j : Fin 4) :
    ContDiffOn ℝ ∞ (fun x => fieldStrength e A x i j) U := by
  show ContDiffOn ℝ ∞ (fun x => e.directionalDeriv i (fun y => A y j) x - e.directionalDeriv j (fun y => A y i) x +
    InfinitesimalGaugeAlgebra.bracket (A x i) (A x j) - ∑ k, e.structureCoeff i j k x • A x k) U
  exact (((contDiffOn_directionalDeriv he i (contDiffOn_potential_apply hA j)).sub
    (contDiffOn_directionalDeriv he j (contDiffOn_potential_apply hA i))).add
    ((InfinitesimalGaugeAlgebra.bracket.contDiff.comp_contDiffOn (contDiffOn_potential_apply hA i)).clm_apply
      (contDiffOn_potential_apply hA j))).sub
    (ContDiffOn.sum fun k _ => (contDiffOn_structureCoeff he i j k).smul (contDiffOn_potential_apply hA k))

theorem contDiffOn_associatedConnection (ρ : InfinitesimalGaugeAlgebra r s →L[ℝ] W →L[ℝ] W) (hA : ContDiffOn ℝ ∞ A U) :
    ContDiffOn ℝ ∞ (associatedConnection ρ A) U :=
  contDiffOn_pi' fun i => ρ.contDiff.comp_contDiffOn (contDiffOn_potential_apply hA i)

theorem curvature_associatedConnection (ρ : InfinitesimalGaugeAlgebra r s →L[ℝ] W →L[ℝ] W)
    (hρ : ∀ ξ η, ρ (InfinitesimalGaugeAlgebra.bracket ξ η) = ρ ξ * ρ η - ρ η * ρ ξ) (he : e.IsSmoothOn U)
    (hA : ContDiffOn ℝ ∞ A U) {x : RealFourSpace} (hx : x ∈ U) (i j : Fin 4) :
    curvature e (associatedConnection ρ A) x i j = ρ (fieldStrength e A x i j) := by
  have h1 : e.directionalDeriv i (fun y => associatedConnection ρ A y j) x = ρ (e.directionalDeriv i (fun y => A y j) x) :=
    directionalDeriv_continuousLinearMap_apply (f := fun y => A y j) i ρ (differentiableAt_of_contDiffOn_of_isOpen he.isOpen (contDiffOn_potential_apply hA j) hx)
  have h2 : e.directionalDeriv j (fun y => associatedConnection ρ A y i) x = ρ (e.directionalDeriv j (fun y => A y i) x) :=
    directionalDeriv_continuousLinearMap_apply (f := fun y => A y i) j ρ (differentiableAt_of_contDiffOn_of_isOpen he.isOpen (contDiffOn_potential_apply hA i) hx)
  show _ = ρ (e.directionalDeriv i (fun y => A y j) x - e.directionalDeriv j (fun y => A y i) x +
    InfinitesimalGaugeAlgebra.bracket (A x i) (A x j) - ∑ k, e.structureCoeff i j k x • A x k)
  simp only [curvature, h1, h2, map_sub, map_add, map_sum, map_smul, hρ]
  rfl
end

abbrev ZeroSpace : Type := EuclideanSpace ℝ (Fin 0)

theorem zeroSpace_eq_zero (v : ZeroSpace) : v = 0 := by
  ext i; exact i.elim0

theorem continuousLinearMap_zeroSpace_eq (f g : ZeroSpace →L[ℝ] ZeroSpace) : f = g := by
  ext v; rw [zeroSpace_eq_zero (f v), zeroSpace_eq_zero (g v)]

def trivialRep (r s : ℕ) : QuaternionicRepresentation r s ZeroSpace := ⟨0, fun _ => 0⟩

theorem trivialRep_isQuaternionicUnitary (r s : ℕ) : (trivialRep r s).IsQuaternionicUnitary where
  quaternionMul_one := continuousLinearMap_zeroSpace_eq _ _
  quaternionMul_mul := fun _ _ => continuousLinearMap_zeroSpace_eq _ _
  inner_quaternionMul_left := fun a v w => by rw [zeroSpace_eq_zero v, zeroSpace_eq_zero w]; simp
  contDiff_groupAction := contDiff_const
  groupAction_one := continuousLinearMap_zeroSpace_eq _ _
  groupAction_mul := fun _ _ => continuousLinearMap_zeroSpace_eq _ _
  inner_groupAction_left := fun g v w => by rw [zeroSpace_eq_zero v, zeroSpace_eq_zero w]; simp
  groupAction_commute_quaternionMul := fun _ _ => continuousLinearMap_zeroSpace_eq _ _

theorem trivialRep_bracketIdentities (hRL : RepresentationBracketIdentities) (r s : ℕ) : (trivialRep r s).BracketIdentities :=
  hRL r s ZeroSpace (trivialRep r s) (trivialRep_isQuaternionicUnitary r s)

end FieldSpinorJetDensity
end MonopoleEquations
