import MonopoleEquations.ThickenedFiniteIndexSystems.LevelCompletion
import MonopoleEquations.ThickenedFiniteIndexSystems.Thickening
open scoped Topology ContDiff RealInnerProductSpace
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace InnerProductScale
variable {SX S S' S'' : Type} [AddCommGroup SX] [Module ℝ SX] [AddCommGroup S] [Module ℝ S]
  [AddCommGroup S'] [Module ℝ S'] [AddCommGroup S''] [Module ℝ S'']
def IsSmoothExtension (σ : InnerProductScale S) (σ' : InnerProductScale S') (m : ℕ) (F : ℝ → S → S') (f : ℝ → σ.CompletedLevel m → σ'.CompletedLevel m) : Prop :=
  (ContDiff ℝ ∞ fun z : ℝ × σ.CompletedLevel m => f z.1 z.2) ∧ ∀ t u, f t (σ.toCompletedLevel m u) = σ'.toCompletedLevel m (F t u)
def ExtendsSmoothly (σ : InnerProductScale S) (σ' : InnerProductScale S') (F : ℝ → S → S') : Prop := ∀ m, 8 ≤ m → ∃ f, IsSmoothExtension σ σ' m F f
open Classical in
def smoothExtension (σ : InnerProductScale S) (σ' : InnerProductScale S') (m : ℕ) (F : ℝ → S → S') : ℝ → σ.CompletedLevel m → σ'.CompletedLevel m :=
  if h : ∃ f, IsSmoothExtension σ σ' m F f then h.choose else 0
def IsSmoothZerothOrderPath (σ : InnerProductScale S) (σ' : InnerProductScale S') (K : ℝ → S →ₗ[ℝ] S') : Prop :=
  ∀ k, (∀ t, σ.IsBoundedLinear σ' k k (K t)) ∧ ContDiff ℝ ∞ fun t => σ.continuousExtension σ' k k (K t)
end InnerProductScale
structure AffineFirstOrderOperator (SX S S' : Type) [AddCommGroup SX] [Module ℝ SX] [AddCommGroup S] [Module ℝ S]
    [AddCommGroup S'] [Module ℝ S'] where
  baseOperator : ℝ → S →ₗ[ℝ] S'
  coupling : SX →ₗ[ℝ] S →ₗ[ℝ] S'
namespace AffineFirstOrderOperator
variable {SX S S' : Type} [AddCommGroup SX] [Module ℝ SX] [AddCommGroup S] [Module ℝ S]
  [AddCommGroup S'] [Module ℝ S'] (D : AffineFirstOrderOperator SX S S')
def eval (t : ℝ) (u : SX) : S →ₗ[ℝ] S' := D.baseOperator t + D.coupling u
def IsAdmissible (σX : InnerProductScale SX) (σ : InnerProductScale S) (σ' : InnerProductScale S') : Prop := σ.IsSmoothFirstOrderPath σ' D.baseOperator ∧ σX.IsTameBilinear σ σ' D.coupling
def completedOperator (σX : InnerProductScale SX) (σ : InnerProductScale S) (σ' : InnerProductScale S') (n m : ℕ) (t : ℝ) (x : σX.CompletedLevel n) : σ.CompletedLevel (m + 1) →L[ℝ] σ'.CompletedLevel m :=
  σ.continuousExtension σ' (m + 1) m (D.baseOperator t) + σX.bilinearExtension σ σ' n (m + 1) m D.coupling x
end AffineFirstOrderOperator

structure ThickeningData (SX SY SA SSect SP : Type) [AddCommGroup SX] [Module ℝ SX] [AddCommGroup SY] [Module ℝ SY]
    [AddCommGroup SA] [Module ℝ SA] [AddCommGroup SSect] [Module ℝ SSect] [AddCommGroup SP] [Module ℝ SP] (N : ℕ) where
  sectionScale : InnerProductScale SSect
  targetScale : InnerProductScale SP
  sectionRep : SA →ₗ[ℝ] SSect →ₗ[ℝ] SSect
  targetRep : SA →ₗ[ℝ] SP →ₗ[ℝ] SP
  operator : AffineFirstOrderOperator SX SSect SP
  thickeningSection : Fin N → ℝ → SX → SP
  thickeningEquationSection : Fin N → ℝ → SX → SY
  sectionInclusion : SSect →ₗ[ℝ] SY
  weight : ℝ → SSect →ₗ[ℝ] SSect
namespace ThickeningData
variable {SX SY SL SA ST SSect SP : Type} [AddCommGroup SX] [Module ℝ SX] [AddCommGroup SY] [Module ℝ SY]
  [AddCommGroup SL] [Module ℝ SL] [AddCommGroup SA] [Module ℝ SA] [AddCommGroup ST] [Module ℝ ST]
  [AddCommGroup SSect] [Module ℝ SSect] [AddCommGroup SP] [Module ℝ SP] {N : ℕ}
  (Θ : ThickeningData SX SY SA SSect SP N) (𝒮 : ScaledGaugeSystem SX SY SL SA ST)
def innerProduct (t : ℝ) (ξ ξ' : SSect × RealCoordinateSpace N × RealCoordinateSpace N) : ℝ := Θ.sectionScale.innerForm 0 (Θ.weight t ξ.1) ξ'.1 + ⟪ξ.2.1, ξ'.2.1⟫ + ⟪ξ.2.2, ξ'.2.2⟫
def kernelOperator (t : ℝ) (u : SX) (ξ : SSect × RealCoordinateSpace N × RealCoordinateSpace N) : SP := Θ.operator.eval t u ξ.1 - ∑ i, ξ.2.1 i • Θ.thickeningSection i t u
def perturbation (t : ℝ) (u : SX) (ξ : SSect × RealCoordinateSpace N × RealCoordinateSpace N) : SY := Θ.sectionInclusion ξ.1 + ∑ i, ξ.2.2 i • Θ.thickeningEquationSection i t u
structure IsAdmissible : Prop where
  domainScale_isAdmissible : Θ.sectionScale.IsAdmissible
  targetScale_isAdmissible : Θ.targetScale.IsAdmissible
  isTameBilinear_domainRep : 𝒮.algebraScale.IsTameBilinear Θ.sectionScale Θ.sectionScale Θ.sectionRep
  isTameBilinear_targetRep : 𝒮.algebraScale.IsTameBilinear Θ.targetScale Θ.targetScale Θ.targetRep
  rep_one : (∀ ψ, Θ.sectionRep 𝒮.one ψ = ψ) ∧ ∀ φ, Θ.targetRep 𝒮.one φ = φ
  rep_mul : ∀ g h, (∀ ψ, Θ.sectionRep (𝒮.mul g h) ψ = Θ.sectionRep g (Θ.sectionRep h ψ)) ∧ ∀ φ, Θ.targetRep (𝒮.mul g h) φ = Θ.targetRep g (Θ.targetRep h φ)
  exists_rep_eq_proj_comp : ∃ (pM : SY →ₗ[ℝ] SSect) (iP : SP →ₗ[ℝ] SX) (pP : SX →ₗ[ℝ] SP), (∀ k, 𝒮.equationScale.IsBoundedLinear Θ.sectionScale k k pM) ∧
    (∀ k, Θ.targetScale.IsBoundedLinear 𝒮.configScale k k iP) ∧ (∀ k, 𝒮.configScale.IsBoundedLinear Θ.targetScale k k pP) ∧
    (∀ g ψ, Θ.sectionRep g ψ = pM (𝒮.equationRep g (Θ.sectionInclusion ψ))) ∧ ∀ g φ, Θ.targetRep g φ = pP (𝒮.configRep g (iP φ))
  operator_isValid : Θ.operator.IsAdmissible 𝒮.configScale Θ.sectionScale Θ.targetScale
  hasEllipticRegularity : ∀ t, InnerProductScale.HasEllipticRegularity Θ.sectionScale Θ.targetScale 1 (Θ.operator.baseOperator t)
  correction_lifts : ∀ i, 𝒮.configScale.ExtendsSmoothly Θ.targetScale (Θ.thickeningSection i) ∧ 𝒮.configScale.ExtendsSmoothly 𝒮.equationScale (Θ.thickeningEquationSection i)
  isBoundedLinear_embedding : ∀ k, Θ.sectionScale.IsBoundedLinear 𝒮.equationScale k k Θ.sectionInclusion
  weight_smoothPath : Θ.sectionScale.IsSmoothZerothOrderPath Θ.sectionScale Θ.weight
  weight_symm : ∀ t ψ ψ', Θ.sectionScale.innerForm 0 (Θ.weight t ψ) ψ' = Θ.sectionScale.innerForm 0 (Θ.weight t ψ') ψ
  weight_coercive : ∀ t, ∃ c > 0, ∀ ψ, c * Θ.sectionScale.innerForm 0 ψ ψ ≤ Θ.sectionScale.innerForm 0 (Θ.weight t ψ) ψ
  weight_invariant : ∀ t, ∀ g ∈ 𝒮.gaugeGroup, ∀ ψ ψ', Θ.sectionScale.innerForm 0 (Θ.weight t (Θ.sectionRep g ψ)) (Θ.sectionRep g ψ') = Θ.sectionScale.innerForm 0 (Θ.weight t ψ) ψ'
  operator_equivariant : ∀ t, ∀ g ∈ 𝒮.gaugeGroup, ∀ u ψ, Θ.operator.eval t (𝒮.gaugeAction t g u) (Θ.sectionRep g ψ) = Θ.targetRep g (Θ.operator.eval t u ψ)
  correction_equivariant : ∀ i t, ∀ g ∈ 𝒮.gaugeGroup, ∀ u, Θ.thickeningSection i t (𝒮.gaugeAction t g u) = Θ.targetRep g (Θ.thickeningSection i t u) ∧
    Θ.thickeningEquationSection i t (𝒮.gaugeAction t g u) = 𝒮.equationRep g (Θ.thickeningEquationSection i t u)
  embedding_equivariant : ∀ g ψ, Θ.sectionInclusion (Θ.sectionRep g ψ) = 𝒮.equationRep g (Θ.sectionInclusion ψ)
abbrev ExtendedLevel (k : ℕ) : Type := Θ.sectionScale.CompletedLevel (k + 1) × RealCoordinateSpace N × RealCoordinateSpace N
def toExtendedLevel (k : ℕ) (ξ : SSect × RealCoordinateSpace N × RealCoordinateSpace N) : Θ.ExtendedLevel k := (Θ.sectionScale.toCompletedLevel (k + 1) ξ.1, ξ.2)
structure IsCompletion (k : ℕ) {G : Type} [Group G]
    (𝒢 : ParametrizedGaugeSystem (𝒮.configScale.CompletedLevel (k + 1)) (𝒮.equationScale.CompletedLevel k) (𝒮.infinitesimalScale.CompletedLevel (k + 2)) (𝒮.infinitesimalScale.CompletedLevel k) G) (val : G → 𝒮.algebraScale.CompletedLevel (k + 2))
    (O₀ : Set (ℝ × 𝒮.configScale.CompletedLevel (k + 1))) (ε : ℝ) (r : ℕ)
    (T : EquivariantKernelBundle (𝒮.configScale.CompletedLevel (k + 1)) (𝒮.equationScale.CompletedLevel k) G (Θ.ExtendedLevel k) (Θ.targetScale.CompletedLevel k)) : Prop where
  extensionAction_eq : ∀ g ξ, T.extensionAction g ξ = (𝒮.algebraScale.bilinearExtension Θ.sectionScale Θ.sectionScale (k + 2) (k + 1) (k + 1) Θ.sectionRep (val g) ξ.1, ξ.2)
  targetAction_eq : ∀ g φ, T.targetAction g φ = 𝒮.algebraScale.bilinearExtension Θ.targetScale Θ.targetScale (k + 2) k k Θ.targetRep (val g) φ
  kernelOperator_eq : ∀ t x ξ, T.kernelOperator t x ξ = Θ.operator.completedOperator 𝒮.configScale Θ.sectionScale Θ.targetScale (k + 1) k t x ξ.1 -
    ∑ i, ξ.2.1 i • Θ.targetScale.inclusion (k + 1) k (𝒮.configScale.smoothExtension Θ.targetScale (k + 1) (Θ.thickeningSection i) t x)
  perturbation_eq : ∀ t x ξ, T.perturbation t x ξ = Θ.sectionScale.continuousExtension 𝒮.equationScale (k + 1) k Θ.sectionInclusion ξ.1 +
    ∑ i, ξ.2.2 i • 𝒮.equationScale.inclusion (k + 1) k (𝒮.configScale.smoothExtension 𝒮.equationScale (k + 1) (Θ.thickeningEquationSection i) t x)
  innerProduct_eq : ∀ t ξ ξ', T.innerProduct t ξ ξ' = ⟪Θ.sectionScale.continuousExtension Θ.sectionScale (k + 1) 0 (Θ.weight t) ξ.1, Θ.sectionScale.inclusion (k + 1) 0 ξ'.1⟫ +
    ⟪ξ.2.1, ξ'.2.1⟫ + ⟪ξ.2.2, ξ'.2.2⟫
  domain_eq : T.domain = {z | z ∈ O₀ ∧ z ∈ 𝒢.domain ∧ Function.Surjective (T.kernelOperator z.1 z.2) ∧
    Module.finrank ℝ (T.kernelOperator z.1 z.2).ker = r}
  radius_eq : T.radius = ε
end ThickeningData

def SmoothLiftCalculus : Prop :=
  ∀ (SX : Type) [AddCommGroup SX] [Module ℝ SX] (σX : InnerProductScale SX),
  ∀ (S : Type) [AddCommGroup S] [Module ℝ S] (σ : InnerProductScale S),
  ∀ (S' : Type) [AddCommGroup S'] [Module ℝ S'] (σ' : InnerProductScale S'),
  ∀ (S'' : Type) [AddCommGroup S''] [Module ℝ S''] (σ'' : InnerProductScale S''),
  (∀ F : ℝ → SX → S, σX.ExtendsSmoothly σ F → ∀ m, 8 ≤ m → σX.IsSmoothExtension σ m F (σX.smoothExtension σ m F) ∧
    (∀ f, σX.IsSmoothExtension σ m F f → f = σX.smoothExtension σ m F) ∧
    ∀ t y, σ.inclusion (m + 1) m (σX.smoothExtension σ (m + 1) F t y) = σX.smoothExtension σ m F t (σX.inclusion (m + 1) m y)) ∧
  σX.ExtendsSmoothly σX (fun _ u => u) ∧
  (∀ f : ℝ → S, (∀ k, ContDiff ℝ ∞ fun t => σ.toCompletedLevel k (f t)) → σX.ExtendsSmoothly σ fun t _ => f t) ∧
  (∀ F F' : ℝ → SX → S, σX.ExtendsSmoothly σ F → σX.ExtendsSmoothly σ F' → σX.ExtendsSmoothly σ fun t u => F t u + F' t u) ∧
  (∀ (F : ℝ → SX → S) (K : ℝ → S →ₗ[ℝ] S'), σX.ExtendsSmoothly σ F → σ.IsSmoothZerothOrderPath σ' K → σX.ExtendsSmoothly σ' fun t u => K t (F t u)) ∧
  ∀ (F : ℝ → SX → S) (F' : ℝ → SX → S') (Q : S →ₗ[ℝ] S' →ₗ[ℝ] S''), σX.ExtendsSmoothly σ F → σX.ExtendsSmoothly σ' F' →
    σ.IsTameBilinear σ' σ'' Q → σX.ExtendsSmoothly σ'' fun t u => Q (F t u) (F' t u)
def ExistsSmoothResolvent : Prop :=
  ∀ (SX : Type) [AddCommGroup SX] [Module ℝ SX] (σX : InnerProductScale SX),
  ∀ (S : Type) [AddCommGroup S] [Module ℝ S] (σ : InnerProductScale S),
  ∀ (S' : Type) [AddCommGroup S'] [Module ℝ S'] (σ' : InnerProductScale S'),
  ∀ (Dp : AffineFirstOrderOperator SX S S') (Dm : AffineFirstOrderOperator SX S' S) (m₀ : ℝ),
  σX.IsAdmissible → σ.IsAdmissible → σ'.IsAdmissible → Dp.IsAdmissible σX σ σ' → Dm.IsAdmissible σX σ' σ → 0 < m₀ →
  (∀ t, InnerProductScale.HasEllipticRegularity σ σ' 1 (Dp.baseOperator t) ∧ InnerProductScale.HasEllipticRegularity σ' σ 1 (Dm.baseOperator t) ∧
    InnerProductScale.algebraicIndex (Dp.baseOperator t) + InnerProductScale.algebraicIndex (Dm.baseOperator t) = 0) →
  (∀ t, ∃ (w : S →ₗ[ℝ] S) (c : ℝ), 0 < c ∧ σ.IsBoundedLinear σ 0 0 w ∧ (∀ v, c * σ.innerForm 0 v v ≤ σ.innerForm 0 (w v) v) ∧
    ∀ u v, 0 ≤ σ.innerForm 0 (w v) (Dm.eval t u (Dp.eval t u v))) →
  (∀ t u f, ∃! v, m₀ • v + Dm.eval t u (Dp.eval t u v) = f) ∧
  ∀ F V : ℝ → SX → S, σX.ExtendsSmoothly σ F → (∀ t u, m₀ • V t u + Dm.eval t u (Dp.eval t u (V t u)) = F t u) →
    σX.ExtendsSmoothly σ V
end MonopoleEquations
