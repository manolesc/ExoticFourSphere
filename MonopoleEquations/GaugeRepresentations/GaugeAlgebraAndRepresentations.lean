import Mathlib
open scoped Quaternion RealInnerProductSpace ContDiff
noncomputable section
namespace MonopoleEquations

def quaternionMk (a b c d : ℝ) : ℍ := ⟨a, b, c, d⟩
@[simp] theorem quaternionMk_re (a b c d : ℝ) : (quaternionMk a b c d).re = a := rfl
@[simp] theorem quaternionMk_imI (a b c d : ℝ) : (quaternionMk a b c d).imI = b := rfl
@[simp] theorem quaternionMk_imJ (a b c d : ℝ) : (quaternionMk a b c d).imJ = c := rfl
@[simp] theorem quaternionMk_imK (a b c d : ℝ) : (quaternionMk a b c d).imK = d := rfl
def imaginaryUnits : Fin 3 → ℍ := ![quaternionMk 0 1 0 0, quaternionMk 0 0 1 0, quaternionMk 0 0 0 1]
def quaternionBasis : Fin 4 → ℍ := ![quaternionMk 1 0 0 0, quaternionMk 0 1 0 0, quaternionMk 0 0 1 0, quaternionMk 0 0 0 1]
def imaginaryQuaternion (x : Fin 3 → ℝ) : ℍ := quaternionMk 0 (x 0) (x 1) (x 2)
def imCoords (p : ℍ) : Fin 3 → ℝ := ![p.imI, p.imJ, p.imK]
def quaternionCoords (p : ℍ) : Fin 4 → ℝ := ![p.re, p.imI, p.imJ, p.imK]

theorem imaginaryQuaternion_map_add (x y : Fin 3 → ℝ) : imaginaryQuaternion (x + y) = imaginaryQuaternion x + imaginaryQuaternion y := by
  ext <;> simp [imaginaryQuaternion]
theorem imaginaryQuaternion_map_smul (c : ℝ) (x : Fin 3 → ℝ) : imaginaryQuaternion (c • x) = c • imaginaryQuaternion x := by
  ext <;> simp [imaginaryQuaternion]

abbrev GaugeAmbientAlgebra (r s : ℕ) : Type := (Fin r → ℍ) × (Fin s → ℂ)
abbrev GaugeAlgebraBasisIndex (r s : ℕ) : Type := (Fin r × Fin 3) ⊕ Fin s
abbrev GaugeFactor (r s : ℕ) : Type := Fin r ⊕ Fin s
abbrev InfinitesimalGaugeAlgebra (r s : ℕ) : Type := EuclideanSpace ℝ (GaugeAlgebraBasisIndex r s)

variable {r s : ℕ}

def GaugeAlgebraBasisIndex.factor : GaugeAlgebraBasisIndex r s → GaugeFactor r s := Sum.map Prod.fst id

def InfinitesimalGaugeAlgebra.basisVector (α : GaugeAlgebraBasisIndex r s) : InfinitesimalGaugeAlgebra r s := EuclideanSpace.single α 1

def InfinitesimalGaugeAlgebra.toGaugeAlgebra : InfinitesimalGaugeAlgebra r s →L[ℝ] GaugeAmbientAlgebra r s := LinearMap.toContinuousLinearMap
  { toFun := fun ξ => (fun a => imaginaryQuaternion fun k => ξ (Sum.inl (a, k)), fun b => ⟨0, ξ (Sum.inr b)⟩)
    map_add' := fun x y => by
      refine Prod.ext (funext fun a => ?_) (funext fun b => ?_)
      · exact imaginaryQuaternion_map_add (fun k => x (Sum.inl (a, k))) (fun k => y (Sum.inl (a, k)))
      · apply Complex.ext <;> simp
    map_smul' := fun c x => by
      refine Prod.ext (funext fun a => ?_) (funext fun b => ?_)
      · exact imaginaryQuaternion_map_smul c (fun k => x (Sum.inl (a, k)))
      · apply Complex.ext <;> simp }

def InfinitesimalGaugeAlgebra.ofGaugeAlgebra : GaugeAmbientAlgebra r s →L[ℝ] InfinitesimalGaugeAlgebra r s := LinearMap.toContinuousLinearMap
  { toFun := fun g => WithLp.toLp 2 (Sum.elim (fun p => imCoords (g.1 p.1) p.2) fun b => (g.2 b).im)
    map_add' := fun x y => by
      ext (⟨a, k⟩ | b)
      · fin_cases k <;> simp [imCoords]
      · simp
    map_smul' := fun c x => by
      ext (⟨a, k⟩ | b)
      · fin_cases k <;> simp [imCoords]
      · simp }

def InfinitesimalGaugeAlgebra.mulLeftRight (a b : GaugeAmbientAlgebra r s) : InfinitesimalGaugeAlgebra r s →L[ℝ] InfinitesimalGaugeAlgebra r s :=
  InfinitesimalGaugeAlgebra.ofGaugeAlgebra ∘L ContinuousLinearMap.mulLeftRight ℝ (GaugeAmbientAlgebra r s) a b ∘L InfinitesimalGaugeAlgebra.toGaugeAlgebra

def InfinitesimalGaugeAlgebra.adjointAction (g : GaugeAmbientAlgebra r s) : InfinitesimalGaugeAlgebra r s →L[ℝ] InfinitesimalGaugeAlgebra r s := InfinitesimalGaugeAlgebra.mulLeftRight g (star g)

def InfinitesimalGaugeAlgebra.bracket : InfinitesimalGaugeAlgebra r s →L[ℝ] InfinitesimalGaugeAlgebra r s →L[ℝ] InfinitesimalGaugeAlgebra r s :=
  let m : InfinitesimalGaugeAlgebra r s →L[ℝ] InfinitesimalGaugeAlgebra r s →L[ℝ] GaugeAmbientAlgebra r s :=
    (ContinuousLinearMap.mul ℝ (GaugeAmbientAlgebra r s)).bilinearComp InfinitesimalGaugeAlgebra.toGaugeAlgebra InfinitesimalGaugeAlgebra.toGaugeAlgebra
  (ContinuousLinearMap.compL ℝ (InfinitesimalGaugeAlgebra r s) (GaugeAmbientAlgebra r s) (InfinitesimalGaugeAlgebra r s) InfinitesimalGaugeAlgebra.ofGaugeAlgebra) ∘L (m - m.flip)

def InfinitesimalGaugeAlgebra.couplingScale (t : GaugeFactor r s → ℝ) : InfinitesimalGaugeAlgebra r s →L[ℝ] InfinitesimalGaugeAlgebra r s := LinearMap.toContinuousLinearMap
  { toFun := fun ξ => WithLp.toLp 2 fun α => t α.factor * ξ α
    map_add' := fun x y => by ext α; simp [mul_add]
    map_smul' := fun c x => by ext α; simp [mul_left_comm] }

structure QuaternionicRepresentation (r s : ℕ) (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] where
  quaternionMul : ℍ →L[ℝ] V →L[ℝ] V
  groupAction : GaugeAmbientAlgebra r s → V →L[ℝ] V

namespace QuaternionicRepresentation
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (P : QuaternionicRepresentation r s V)

structure IsQuaternionicUnitary : Prop where
  quaternionMul_one : P.quaternionMul 1 = 1
  quaternionMul_mul : ∀ a b, P.quaternionMul (a * b) = P.quaternionMul a * P.quaternionMul b
  inner_quaternionMul_left : ∀ a v w, ⟪P.quaternionMul a v, w⟫ = ⟪v, P.quaternionMul (star a) w⟫
  contDiff_groupAction : ContDiff ℝ ∞ P.groupAction
  groupAction_one : P.groupAction 1 = 1
  groupAction_mul : ∀ g h, P.groupAction (g * h) = P.groupAction g * P.groupAction h
  inner_groupAction_left : ∀ g v w, ⟪P.groupAction g v, w⟫ = ⟪v, P.groupAction (star g) w⟫
  groupAction_commute_quaternionMul : ∀ g a, P.groupAction g * P.quaternionMul a = P.quaternionMul a * P.groupAction g

def infinitesimalAction : InfinitesimalGaugeAlgebra r s →L[ℝ] V →L[ℝ] V := fderiv ℝ P.groupAction 1 ∘L InfinitesimalGaugeAlgebra.toGaugeAlgebra

def polarizedMomentMap (a : Fin 3) : V →L[ℝ] V →L[ℝ] InfinitesimalGaugeAlgebra r s :=
  ∑ α : GaugeAlgebraBasisIndex r s, ((ContinuousLinearMap.smulRightL ℝ V (InfinitesimalGaugeAlgebra r s)).flip (InfinitesimalGaugeAlgebra.basisVector α)) ∘L
    innerSL ℝ ∘L P.quaternionMul (imaginaryUnits a) ∘L P.infinitesimalAction (InfinitesimalGaugeAlgebra.basisVector α)

def momentMap (v : V) (a : Fin 3) : InfinitesimalGaugeAlgebra r s := P.polarizedMomentMap a v v

def weightedMomentMapNormSq (t : GaugeFactor r s → ℝ) (v : V) : ℝ := ∑ a : Fin 3, ∑ α : GaugeAlgebraBasisIndex r s, t α.factor * (P.momentMap v a α) ^ 2

def imQuaternionTensorAction (η : Fin 3 → InfinitesimalGaugeAlgebra r s) : V →L[ℝ] V := ∑ a : Fin 3, P.quaternionMul (imaginaryUnits a) * P.infinitesimalAction (η a)

def IsProper : Prop := ∀ v, (∀ a, P.momentMap v a = 0) → v = 0
end QuaternionicRepresentation

abbrev QuaternionInnerProductSpace (ι : Type) : Type := PiLp 2 fun _ : ι => ℍ

section
variable {ι κ : Type} [Fintype ι] [Fintype κ]

def QuaternionInnerProductSpace.leftMul : ℍ →L[ℝ] QuaternionInnerProductSpace ι →L[ℝ] QuaternionInnerProductSpace ι := LinearMap.toContinuousLinearMap
  { toFun := fun a => LinearMap.toContinuousLinearMap
      { toFun := fun v => WithLp.toLp 2 fun i => a * v i
        map_add' := fun x y => by ext1 i; simp [mul_add]
        map_smul' := fun c x => by ext1 i; simp }
    map_add' := fun x y => by ext1 v; ext1 i; simp [add_mul]
    map_smul' := fun c x => by ext1 v; ext1 i; simp }

def QuaternionInnerProductSpace.rightMatrixAction (M : ι → ι → ℍ) : QuaternionInnerProductSpace ι →L[ℝ] QuaternionInnerProductSpace ι := LinearMap.toContinuousLinearMap
  { toFun := fun v => WithLp.toLp 2 fun i => ∑ j, v j * M i j
    map_add' := fun x y => by ext1 i; simp [add_mul, Finset.sum_add_distrib]
    map_smul' := fun c x => by ext1 i; simp [Finset.smul_sum] }

def QuaternionicRepresentation.ofMatrix (M : GaugeAmbientAlgebra r s → ι → ι → ℍ) : QuaternionicRepresentation r s (QuaternionInnerProductSpace ι) := ⟨QuaternionInnerProductSpace.leftMul, fun g => QuaternionInnerProductSpace.rightMatrixAction (M g)⟩

def blockDiagonal (M : ι → ι → ℍ) (N : κ → κ → ℍ) : ι ⊕ κ → ι ⊕ κ → ℍ
  | .inl i, .inl j => M i j
  | .inr i, .inr j => N i j
  | _, _ => 0
end

def conjImMatrix (g : ℍ) (k l : Fin 3) : ℝ := imCoords (g * imaginaryUnits l * star g) k
def leftRightMulMatrix (g h : ℍ) (m n : Fin 4) : ℝ := quaternionCoords (g * quaternionBasis n * star h) m
def complexMulMatrix (z : ℂ) : Fin 2 → Fin 2 → ℝ := ![![z.re, -z.im], ![z.im, z.re]]

abbrev BifundamentalIndex : Type := Fin 2 × Fin 3
def bifundamentalMatrix (g₁ g₂ : ℍ) (z : ℂ) (i j : BifundamentalIndex) : ℍ := (complexMulMatrix z i.1 j.1 * conjImMatrix g₂ i.2 j.2) • star g₁
def doubletMatrix (g : ℍ) (z : ℂ) (a b : Fin 2) : ℍ := complexMulMatrix z a b • star g
def trifundamentalHalfMatrix (g₁ g₂ g₃ : ℍ) (m n : Fin 4) : ℍ := leftRightMulMatrix g₂ g₃ m n • star g₁

def bifundamentalRep : QuaternionicRepresentation 2 1 (QuaternionInnerProductSpace BifundamentalIndex) := .ofMatrix fun g => bifundamentalMatrix (g.1 0) (g.1 1) (g.2 0)
def bifundamentalDoubletFirstRep : QuaternionicRepresentation 2 2 (QuaternionInnerProductSpace (BifundamentalIndex ⊕ Fin 2)) :=
  .ofMatrix fun g => blockDiagonal (bifundamentalMatrix (g.1 0) (g.1 1) (g.2 0)) (doubletMatrix (g.1 0) (g.2 1))
def bifundamentalDoubletSecondRep : QuaternionicRepresentation 2 2 (QuaternionInnerProductSpace (BifundamentalIndex ⊕ Fin 2)) :=
  .ofMatrix fun g => blockDiagonal (bifundamentalMatrix (g.1 0) (g.1 1) (g.2 0)) (doubletMatrix (g.1 1) (g.2 1))
def bifundamentalTrifundamentalRep : QuaternionicRepresentation 3 1 (QuaternionInnerProductSpace (BifundamentalIndex ⊕ Fin 4)) :=
  .ofMatrix fun g => blockDiagonal (bifundamentalMatrix (g.1 0) (g.1 1) (g.2 0)) (trifundamentalHalfMatrix (g.1 0) (g.1 1) (g.1 2))
def circleQuaternionRep : QuaternionicRepresentation 0 1 (QuaternionInnerProductSpace (Fin 1)) := .ofMatrix fun g _ _ => quaternionMk (g.2 0).re (-(g.2 0).im) 0 0

end MonopoleEquations
