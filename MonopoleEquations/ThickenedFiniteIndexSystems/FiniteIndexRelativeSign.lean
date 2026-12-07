import Mathlib
open scoped Topology
noncomputable section
namespace MonopoleEquations

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

def IsFiniteRank (K : E →L[ℝ] F) : Prop := FiniteDimensional ℝ K.range

def IsFiniteRankLimit (K : E →L[ℝ] F) : Prop := K ∈ closure {S : E →L[ℝ] F | IsFiniteRank S}

structure IsFiniteIndex (T : E →L[ℝ] F) : Prop where
  finiteDimensional_ker : FiniteDimensional ℝ T.ker
  isClosed_range : IsClosed (T.range : Set F)
  finiteDimensional_cokernel : FiniteDimensional ℝ (F ⧸ T.range)

def index (T : E →L[ℝ] F) : ℤ := (Module.finrank ℝ T.ker : ℤ) - Module.finrank ℝ (F ⧸ T.range)

def invertibleCompactPerturbations (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] : Set (E →L[ℝ] E) :=
  {T | T.IsInvertible ∧ IsFiniteRankLimit (T - 1)}

open Classical in
def compactPerturbationSign (T : E →L[ℝ] E) : ℤ := if JoinedIn (invertibleCompactPerturbations E) 1 T then 1 else -1

def relativeSign (S T : E →L[ℝ] F) : ℤ := compactPerturbationSign (S.inverse ∘L T)

abbrev RealCoordinateSpace (n : ℕ) := EuclideanSpace ℝ (Fin n)

def stabilization (B : E →L[ℝ] F) (m n : ℕ) : (E × RealCoordinateSpace m) →L[ℝ] (F × RealCoordinateSpace n) := B.prodMap 0

def conjugate {E' F' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup F']
    [NormedSpace ℝ F'] (a : E ≃L[ℝ] E') (b : F ≃L[ℝ] F') (B : E →L[ℝ] F) : E' →L[ℝ] F' :=
  (b : F →L[ℝ] F') ∘L B ∘L (a.symm : E' →L[ℝ] E)

open Classical in
def orientationActionSign (B : E →L[ℝ] F) (a : E ≃L[ℝ] E) (b : F ≃L[ℝ] F) : ℤ :=
  if ∀ (m n : ℕ) (T : (E × RealCoordinateSpace m) →L[ℝ] (F × RealCoordinateSpace n)), T.IsInvertible → IsFiniteRankLimit (T - stabilization B m n) →
    relativeSign T (conjugate (a.prodCongr (.refl ℝ _)) (b.prodCongr (.refl ℝ _)) T) = 1 then 1 else -1
end

def ApproximableIsClosedIdeal : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E],
  ∀ (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F],
  ∀ (G : Type) [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G],
  (∀ K : E →L[ℝ] F, IsFiniteRank K → IsFiniteRankLimit K) ∧ (∀ K K' : E →L[ℝ] F, IsFiniteRankLimit K → IsFiniteRankLimit K' → IsFiniteRankLimit (K + K')) ∧
  (∀ (c : ℝ) (K : E →L[ℝ] F), IsFiniteRankLimit K → IsFiniteRankLimit (c • K)) ∧ IsClosed {K : E →L[ℝ] F | IsFiniteRankLimit K} ∧
  (∀ (K : E →L[ℝ] F) (S : F →L[ℝ] G), IsFiniteRankLimit K → IsFiniteRankLimit (S ∘L K)) ∧
  (∀ (K : F →L[ℝ] G) (S : E →L[ℝ] F), IsFiniteRankLimit K → IsFiniteRankLimit (K ∘L S)) ∧
  (∀ (K : E →L[ℝ] F) (K' : E →L[ℝ] G), IsFiniteRankLimit K → IsFiniteRankLimit K' → IsFiniteRankLimit (K.prod K')) ∧
  (∀ K : E →L[ℝ] F, IsFiniteRankLimit K → IsCompactOperator K) ∧
  (∀ K : E →L[ℝ] F, FiniteDimensional ℝ E ∨ FiniteDimensional ℝ F → IsFiniteRank K)

def CompactIsFiniteRankLimitOfComplete : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E],
  ∀ (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  (K : E →L[ℝ] F), IsCompactOperator K → IsFiniteRankLimit K

def KerFiniteRangeClosedOfEstimate : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E],
  ∀ (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F],
  ∀ (G : Type) [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G],
  ∀ (T : E →L[ℝ] F) (K : E →L[ℝ] G) (C : ℝ),
  IsCompactOperator K → (∀ x, ‖x‖ ≤ C * (‖T x‖ + ‖K x‖)) →
  FiniteDimensional ℝ T.ker ∧ IsClosed (T.range : Set F)

def FiniteIndexParametrixCriterion : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E],
  ∀ (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F],
  ∀ T : E →L[ℝ] F,
  (IsFiniteIndex T → ∃ S : F →L[ℝ] E, IsFiniteRank (S ∘L T - 1) ∧ IsFiniteRank (T ∘L S - 1) ∧ T ∘L S ∘L T = T) ∧
  (∀ S S' : F →L[ℝ] E, IsCompactOperator (S ∘L T - 1 : E →L[ℝ] E) →
    IsCompactOperator (T ∘L S' - 1 : F →L[ℝ] F) → IsFiniteIndex T)

def IndexCalculus : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E],
  ∀ (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F],
  ∀ T : E →L[ℝ] F,
  (T.IsInvertible → IsFiniteIndex T ∧ index T = 0) ∧
  (IsFiniteIndex T → index T = 0 → (T.ker = ⊥ ∨ T.range = ⊤) → T.IsInvertible) ∧
  (IsFiniteIndex T → index T = 0 → ∃ K : E →L[ℝ] F, IsFiniteRank K ∧ (T + K).IsInvertible) ∧
  (IsFiniteIndex T → ∀ m n : ℕ, IsFiniteIndex (stabilization T m n) ∧ index (stabilization T m n) = index T + m - n) ∧
  (∀ (G : Type) [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G],
    ∀ S : F →L[ℝ] G, IsFiniteIndex T → IsFiniteIndex S → IsFiniteIndex (S ∘L T) ∧ index (S ∘L T) = index S + index T) ∧
  (∀ (E' : Type) [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E'],
    ∀ (F' : Type) [NormedAddCommGroup F'] [NormedSpace ℝ F'] [CompleteSpace F'],
    ∀ S : E' →L[ℝ] F', IsFiniteIndex T → IsFiniteIndex S →
    IsFiniteIndex (T.prodMap S) ∧ index (T.prodMap S) = index T + index S)

def IndexStability : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E],
  ∀ (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F],
  ∀ T : E →L[ℝ] F, IsFiniteIndex T →
  (∀ᶠ S in 𝓝 T, IsFiniteIndex S ∧ index S = index T) ∧
  (∀ K : E →L[ℝ] F, IsCompactOperator K → IsFiniteIndex (T + K) ∧ index (T + K) = index T) ∧
  (∀ R : ℝ → E →L[ℝ] F, ContinuousOn R (Set.Icc 0 1) → (∀ t ∈ Set.Icc (0:ℝ) 1, IsFiniteIndex (R t)) →
    index (R 1) = index (R 0))

def SignFiniteRankEqDetSign : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E],
  ∀ (T : E →L[ℝ] E) (V : Submodule ℝ E) [FiniteDimensional ℝ V]
  (h : ∀ x ∈ V, (T : E →ₗ[ℝ] E) x ∈ V), T.IsInvertible → (∀ x, T x - x ∈ V) →
  (compactPerturbationSign T = 1 ↔ 0 < LinearMap.det ((T : E →ₗ[ℝ] E).restrict h))

def SignIsLocallyConstantHom : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E],
  (∀ S ∈ invertibleCompactPerturbations E, ∀ T ∈ invertibleCompactPerturbations E, S ∘L T ∈ invertibleCompactPerturbations E ∧ compactPerturbationSign (S ∘L T) = compactPerturbationSign S * compactPerturbationSign T) ∧
  (∀ T ∈ invertibleCompactPerturbations E, T.inverse ∈ invertibleCompactPerturbations E ∧ compactPerturbationSign T.inverse = compactPerturbationSign T) ∧
  (∀ T ∈ invertibleCompactPerturbations E, ∀ᶠ S in 𝓝[invertibleCompactPerturbations E] T, compactPerturbationSign S = compactPerturbationSign T) ∧
  (∀ (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F],
    ∀ (a : E ≃L[ℝ] F), ∀ T ∈ invertibleCompactPerturbations E, conjugate a a T ∈ invertibleCompactPerturbations F ∧ compactPerturbationSign (conjugate a a T) = compactPerturbationSign T) ∧
  (∀ (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F],
    ∀ T ∈ invertibleCompactPerturbations E, ∀ S ∈ invertibleCompactPerturbations F, T.prodMap S ∈ invertibleCompactPerturbations (E × F) ∧ compactPerturbationSign (T.prodMap S) = compactPerturbationSign T * compactPerturbationSign S)

def SignEqOneOfComplexLinear : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E],
  ∀ J : E →L[ℝ] E, J ∘L J = -1 → ∀ T ∈ invertibleCompactPerturbations E, T ∘L J = J ∘L T → compactPerturbationSign T = 1

def RelativeSignCalculus : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E],
  ∀ (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F],
  (∀ S : E →L[ℝ] F, S.IsInvertible → relativeSign S S = 1) ∧
  (∀ S T U : E →L[ℝ] F, S.IsInvertible → T.IsInvertible → U.IsInvertible → IsFiniteRankLimit (T - S) →
    IsFiniteRankLimit (U - S) → relativeSign S U = relativeSign S T * relativeSign T U ∧ relativeSign T S = relativeSign S T) ∧
  (∀ S T : E →L[ℝ] F, S.IsInvertible → T.IsInvertible → IsFiniteRankLimit (T - S) →
    (∀ᶠ p : (E →L[ℝ] F) × (E →L[ℝ] F) in 𝓝 (S, T), IsFiniteRankLimit (p.2 - p.1) → relativeSign p.1 p.2 = relativeSign S T) ∧
    (∀ (E' : Type) [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E'],
      ∀ (F' : Type) [NormedAddCommGroup F'] [NormedSpace ℝ F'] [CompleteSpace F'],
      ∀ (a : E ≃L[ℝ] E') (b : F ≃L[ℝ] F'), relativeSign (conjugate a b S) (conjugate a b T) = relativeSign S T) ∧
    (∀ (E' : Type) [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E'],
      ∀ (F' : Type) [NormedAddCommGroup F'] [NormedSpace ℝ F'] [CompleteSpace F'],
      ∀ S' T' : E' →L[ℝ] F', S'.IsInvertible → T'.IsInvertible → IsFiniteRankLimit (T' - S') →
      relativeSign (S.prodMap S') (T.prodMap T') = relativeSign S T * relativeSign S' T') ∧
    (∀ (n : ℕ) (A : RealCoordinateSpace n →L[ℝ] RealCoordinateSpace n) (U : (E × RealCoordinateSpace n) →L[ℝ] (F × RealCoordinateSpace n)), A.IsInvertible →
      U.IsInvertible → IsFiniteRankLimit (U - stabilization S n n) →
      relativeSign (S.prodMap (1 : RealCoordinateSpace n →L[ℝ] RealCoordinateSpace n)) (((1 : F →L[ℝ] F).prodMap A) ∘L U) =
        relativeSign (S.prodMap (1 : RealCoordinateSpace n →L[ℝ] RealCoordinateSpace n)) U * (if 0 < A.det then 1 else -1)))

def IndexZeroPathInvertibleLift : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E],
  ∀ (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F],
  ∀ R : ℝ → E →L[ℝ] F, ContinuousOn R (Set.Icc 0 1) →
  (∀ t ∈ Set.Icc (0:ℝ) 1, IsFiniteIndex (R t) ∧ index (R t) = 0) →
  ∃ S : ℝ → E →L[ℝ] F, ContinuousOn S (Set.Icc 0 1) ∧
    ∀ t ∈ Set.Icc (0:ℝ) 1, (S t).IsInvertible ∧ IsFiniteRankLimit (S t - R t)

def OrientationActionSignEqRelativeSign : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E],
  ∀ (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F],
  ∀ (B : E →L[ℝ] F), IsFiniteIndex B →
  (∃ (m n : ℕ) (T : (E × RealCoordinateSpace m) →L[ℝ] (F × RealCoordinateSpace n)), T.IsInvertible ∧ IsFiniteRankLimit (T - stabilization B m n)) ∧
  ∀ (a : E ≃L[ℝ] E) (b : F ≃L[ℝ] F), IsFiniteRankLimit (conjugate a b B - B) →
    (∀ (m n : ℕ) (T : (E × RealCoordinateSpace m) →L[ℝ] (F × RealCoordinateSpace n)), T.IsInvertible → IsFiniteRankLimit (T - stabilization B m n) →
      orientationActionSign B a b = relativeSign T (conjugate (a.prodCongr (.refl ℝ _)) (b.prodCongr (.refl ℝ _)) T)) ∧
    (∀ T : E →L[ℝ] F, T.IsInvertible → IsFiniteRankLimit (T - B) → orientationActionSign B a b = relativeSign T (conjugate a b T))

def OrientationActionSignCalculus : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E],
  ∀ (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F],
  ∀ (B : E →L[ℝ] F), IsFiniteIndex B →
  orientationActionSign B (.refl ℝ E) (.refl ℝ F) = 1 ∧
  ∀ (a : E ≃L[ℝ] E) (b : F ≃L[ℝ] F), IsFiniteRankLimit (conjugate a b B - B) →
    (∀ B' : E →L[ℝ] F, IsFiniteRankLimit (B' - B) → orientationActionSign B' a b = orientationActionSign B a b) ∧
    (∀ (a' : E ≃L[ℝ] E) (b' : F ≃L[ℝ] F), IsFiniteRankLimit (conjugate a' b' B - B) →
      IsFiniteRankLimit (conjugate (a.trans a') (b.trans b') B - B) ∧
      orientationActionSign B (a.trans a') (b.trans b') = orientationActionSign B a b * orientationActionSign B a' b') ∧
    (∀ (E' : Type) [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E'],
      ∀ (F' : Type) [NormedAddCommGroup F'] [NormedSpace ℝ F'] [CompleteSpace F'],
      ∀ (s : E ≃L[ℝ] E') (r : F ≃L[ℝ] F'),
      orientationActionSign (conjugate s r B) (s.symm.trans (a.trans s)) (r.symm.trans (b.trans r)) = orientationActionSign B a b) ∧
    (∀ (E' : Type) [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E'],
      ∀ (F' : Type) [NormedAddCommGroup F'] [NormedSpace ℝ F'] [CompleteSpace F'],
      ∀ (B' : E' →L[ℝ] F') (a' : E' ≃L[ℝ] E') (b' : F' ≃L[ℝ] F'), IsFiniteIndex B' →
      IsFiniteRankLimit (conjugate a' b' B' - B') →
      orientationActionSign (B.prodMap B') (a.prodCongr a') (b.prodCongr b') = orientationActionSign B a b * orientationActionSign B' a' b')

def OrientationActionSignComplexAndScalar : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E],
  ∀ (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F],
  ∀ (B : E →L[ℝ] F), IsFiniteIndex B → ∀ (a : E ≃L[ℝ] E) (b : F ≃L[ℝ] F),
  (IsFiniteRankLimit (conjugate a b B - B) → ∀ (J : E →L[ℝ] E) (J' : F →L[ℝ] F), J ∘L J = -1 → J' ∘L J' = -1 →
    B ∘L J = J' ∘L B → (a : E →L[ℝ] E) ∘L J = J ∘L a → (b : F →L[ℝ] F) ∘L J' = J' ∘L b →
    orientationActionSign B a b = 1) ∧
  (∀ c : ℝ, (c = 1 ∨ c = -1) → (∀ x, a x = c • x) → (∀ y, b y = c • y) →
    orientationActionSign B a b = if c = 1 ∨ Even (index B) then 1 else -1)

end MonopoleEquations
