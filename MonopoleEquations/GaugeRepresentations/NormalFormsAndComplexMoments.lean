import MonopoleEquations.GaugeRepresentations.ConjugationLiftsAndKernels
open scoped Quaternion RealInnerProductSpace ContDiff
noncomputable section
namespace MonopoleEquations

def SimultaneousRotationDiagonalizable : Prop := ∀ M N : Matrix (Fin 3) (Fin 3) ℝ, (M.transpose * N).IsSymm → (M * N.transpose).IsSymm →
  ∃ O O' : Matrix (Fin 3) (Fin 3) ℝ, O * O.transpose = 1 ∧ O.det = 1 ∧ O' * O'.transpose = 1 ∧ O'.det = 1 ∧
    (O * M * O'.transpose).IsDiag ∧ (O * N * O'.transpose).IsDiag

def firstRepNormalForm (c : ℝ) (d : Fin 2 → Fin 3 → ℝ) : QuaternionInnerProductSpace (BifundamentalIndex ⊕ Fin 2) :=
  WithLp.toLp 2 (Sum.elim (fun i => d i.1 i.2 • imaginaryUnits i.2) ![(c : ℍ), 0])

def DefectZeroSetNormalForm : Prop := ∀ (t₀ t' : ℝ) v, 1 ≤ t₀ → 2 < t' → doubletFirstDefect t₀ t' v = 0 →
  ∃ (p : ℍ) (g : GaugeAmbientAlgebra 2 2) (c : ℝ) (d : Fin 2 → Fin 3 → ℝ), ‖p‖ = 1 ∧ g ∈ unitary (GaugeAmbientAlgebra 2 2) ∧ 0 ≤ c ∧
    ∑ k, d 0 k ^ 2 = c ^ 2 ∧ ∑ k, d 1 k ^ 2 = c ^ 2 ∧ ∑ k, d 0 k * d 1 k = 0 ∧
    bifundamentalDoubletFirstRep.quaternionMul p (bifundamentalDoubletFirstRep.groupAction g v) = firstRepNormalForm c d

def ParallelNormalFormIsBasePoint : Prop := ∀ (t₀ t' c : ℝ) (d : Fin 2 → Fin 3 → ℝ) (w : Fin 3 → ℍ), 0 < c →
  ∑ k, d 0 k ^ 2 = c ^ 2 → ∑ k, d 1 k ^ 2 = c ^ 2 → ∑ k, d 0 k * d 1 k = 0 →
  (∀ k, bifundamentalDoubletFirstRep.quaternionMul (w k) (firstRepNormalForm c d) + bifundamentalDoubletFirstRep.infinitesimalAction (InfinitesimalGaugeAlgebra.couplingScale (doubletCouplings t₀ t') (bifundamentalDoubletFirstRep.momentMap (firstRepNormalForm c d) k)) (firstRepNormalForm c d) = 0) →
  ∃ (p : ℍ) (g : GaugeAmbientAlgebra 2 2), ‖p‖ = 1 ∧ g ∈ unitary (GaugeAmbientAlgebra 2 2) ∧
    bifundamentalDoubletFirstRep.quaternionMul p (bifundamentalDoubletFirstRep.groupAction g (firstRepNormalForm c d)) = c • firstRepBasePoint 1

def ParallelFirstRepIsBasePoint : Prop := ∀ (t₀ t' : ℝ) v (w : Fin 3 → ℍ), 1 ≤ t₀ → 2 < t' → v ≠ 0 → doubletFirstDefect t₀ t' v = 0 →
  (∀ k, bifundamentalDoubletFirstRep.quaternionMul (w k) v + bifundamentalDoubletFirstRep.infinitesimalAction (InfinitesimalGaugeAlgebra.couplingScale (doubletCouplings t₀ t') (bifundamentalDoubletFirstRep.momentMap v k)) v = 0) →
  ∃ (p : ℍ) (g : GaugeAmbientAlgebra 2 2) (c : ℝ), ‖p‖ = 1 ∧ g ∈ unitary (GaugeAmbientAlgebra 2 2) ∧ 0 < c ∧ ‖v‖ ^ 2 = 3 * c ^ 2 ∧
    bifundamentalDoubletFirstRep.quaternionMul p (bifundamentalDoubletFirstRep.groupAction g v) = c • firstRepBasePoint 1 ∧ ∀ k, w k = (c ^ 2 * conjImMatrix p 0 k) • (star p * imaginaryUnits 0 * p)

def BasePointSignFlip : Prop := ∀ σ, bifundamentalDoubletFirstRep.groupAction (![1, imaginaryUnits 0], 1) (firstRepBasePoint σ) = firstRepBasePoint (-σ)

def BasePointStabilizerIsLine : Prop := ∀ σ, IsSign σ → ∀ (w : ℍ) (η : InfinitesimalGaugeAlgebra 2 2), star w = -w →
  (bifundamentalDoubletFirstRep.quaternionMul w (firstRepBasePoint σ) + bifundamentalDoubletFirstRep.infinitesimalAction η (firstRepBasePoint σ) = 0 ↔
    ∃ θ : ℝ, w = θ • imaginaryUnits 0 ∧ η = θ • (InfinitesimalGaugeAlgebra.basisVector (.inl (0, 0)) + InfinitesimalGaugeAlgebra.basisVector (.inl (1, 0))))

def quaternionComplexCoords (c : ℍ) : Fin 2 → ℂ := ![⟨c.re, c.imI⟩, ⟨c.imJ, c.imK⟩]
def complexSymplecticForm (y y' : Fin 2 → ℂ) : ℂ := y 0 * y' 1 - y 1 * y' 0
def complexSymmetricMoment (y y' : Fin 2 → ℂ) : Fin 3 → ℂ :=
  ![-Complex.I * (y 0 * y' 1 + y 1 * y' 0), y 0 * y' 0 + y 1 * y' 1, Complex.I * (y 0 * y' 0 - y 1 * y' 1)]
def realMomentVector (y : Fin 2 → ℂ) : Fin 3 → ℝ :=
  ![‖y 0‖ ^ 2 - ‖y 1‖ ^ 2, 2 * (y 0 * star (y 1)).im, 2 * (y 0 * star (y 1)).re]

def positiveChargePart (x : Fin 2 → ℍ) : Fin 2 → ℂ := quaternionComplexCoords (x 0 + imaginaryUnits 0 * x 1)
def negativeChargePart (x : Fin 2 → ℍ) : Fin 2 → ℂ := quaternionComplexCoords (x 0 - imaginaryUnits 0 * x 1)
def bifundamentalPositiveCharge (R : BifundamentalIndex → ℍ) (a : Fin 2) (k : Fin 3) : ℂ := positiveChargePart (fun b => R (b, k)) a
def bifundamentalNegativeCharge (R : BifundamentalIndex → ℍ) (a : Fin 2) (k : Fin 3) : ℂ := negativeChargePart (fun b => R (b, k)) a

def complexMoment (w : Fin 3 → ℝ) : ℂ := ⟨w 1, w 2⟩
def ComplexMomentMapIdentities : Prop :=
  (∀ c c' : ℍ, (⟨⟪imaginaryUnits 1 * c, c'⟫, ⟪imaginaryUnits 2 * c, c'⟫⟩ : ℂ) = complexSymplecticForm (quaternionComplexCoords c) (quaternionComplexCoords c')) ∧
  (∀ (c : ℍ) j, complexMoment (fun k => quaternionMomentMatrix c k j) = complexSymmetricMoment (quaternionComplexCoords c) (quaternionComplexCoords c) j) ∧
  (∀ x j, complexMoment (fun k => doubletMomentSp x k j) = complexSymmetricMoment (positiveChargePart x) (negativeChargePart x) j) ∧
  (∀ x, complexMoment (doubletMomentCircle x) = Complex.I * complexSymplecticForm (positiveChargePart x) (negativeChargePart x)) ∧
  (∀ R j, complexMoment (fun k => bifundamentalMomentFirst R k j) = ∑ k, complexSymmetricMoment (fun a => bifundamentalPositiveCharge R a k) (fun a => bifundamentalNegativeCharge R a k) j) ∧
  (∀ R, complexMoment (bifundamentalMomentCircle R) = Complex.I * (bifundamentalPositiveCharge R 0 ⬝ᵥ bifundamentalNegativeCharge R 1 - bifundamentalPositiveCharge R 1 ⬝ᵥ bifundamentalNegativeCharge R 0)) ∧
  (∀ R m, complexMoment (fun k => bifundamentalMomentSecond R k m) =
    2 * (crossProduct (bifundamentalPositiveCharge R 0) (bifundamentalNegativeCharge R 1) - crossProduct (bifundamentalPositiveCharge R 1) (bifundamentalNegativeCharge R 0)) m)
def RealMomentMapIdentities : Prop :=
  (∀ (c : ℍ) j, quaternionMomentMatrix c 0 j = realMomentVector (quaternionComplexCoords c) j) ∧
  (∀ x j, doubletMomentSp x 0 j = (realMomentVector (positiveChargePart x) j + realMomentVector (negativeChargePart x) j) / 2) ∧
  (∀ x, doubletMomentCircle x 0 = (∑ a, (‖negativeChargePart x a‖ ^ 2 - ‖positiveChargePart x a‖ ^ 2)) / 2 ∧ normSqSum x = (∑ a, (‖negativeChargePart x a‖ ^ 2 + ‖positiveChargePart x a‖ ^ 2)) / 2) ∧
  (∀ R j, bifundamentalMomentFirst R 0 j = (∑ k, (realMomentVector (fun a => bifundamentalPositiveCharge R a k) j + realMomentVector (fun a => bifundamentalNegativeCharge R a k) j)) / 2) ∧
  (∀ R, bifundamentalMomentCircle R 0 = (∑ k, ∑ a, (‖bifundamentalNegativeCharge R a k‖ ^ 2 - ‖bifundamentalPositiveCharge R a k‖ ^ 2)) / 2) ∧
  (∀ R m, (bifundamentalMomentSecond R 0 m : ℂ) = Complex.I * ∑ a,
    (crossProduct (bifundamentalPositiveCharge R a) (star (bifundamentalPositiveCharge R a)) + crossProduct (bifundamentalNegativeCharge R a) (star (bifundamentalNegativeCharge R a))) m)

abbrev TwoByThreeComplexData : Type := (Fin 2 → Fin 3 → ℂ) × (Fin 2 → Fin 3 → ℂ) × (Fin 2 → ℂ) × (Fin 2 → ℂ)

def quaternionVectorOfCoords (a : Fin 4 → ℝ) (ρ : Fin 3 → ℂ) : QuaternionInnerProductSpace (BifundamentalIndex ⊕ Fin 4) := WithLp.toLp 2 (Sum.elim
  (fun i => (if i.1 = 0 then (ρ i.2).re else (ρ i.2).im) • imaginaryUnits i.2) fun m => a m • quaternionBasis m)

def obstructionMapEntry (a : Fin 4 → ℝ) (ρ : Fin 3 → ℂ) (i x : Fin 3) : ℝ :=
  ![a 0 ^ 2 + a x.succ ^ 2 - a (x + 1).succ ^ 2 - a (x + 2).succ ^ 2
      + ‖ρ x‖ ^ 2 - ‖ρ (x + 1)‖ ^ 2 - ‖ρ (x + 2)‖ ^ 2,
    2 * (a 0 * a x.succ + a (x + 1).succ * a (x + 2).succ) + 4 * (ρ (x + 1) * star (ρ (x + 2))).re,
    2 * (a (x + 1).succ * a (x + 2).succ - a 0 * a x.succ)] i

end MonopoleEquations
