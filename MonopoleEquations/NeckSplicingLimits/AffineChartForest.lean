import MonopoleEquations.BubblingCompactness.TopologicalChargeIntegrality
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
variable {ι J : Type}

def affineRescale (z : RealFourSpace) (lam : ℝ) (L : RealFourSpace →L[ℝ] RealFourSpace) (y : RealFourSpace) : RealFourSpace := z + lam • L y

def neckWeight (θ a b t : ℝ) : ℝ := (a / t) ^ θ + (t / b) ^ θ

def NeckPointwiseDecay (l : Filter ι) (f : ι → RealFourSpace → ℝ) (z : ι → RealFourSpace) (lam ρ : ι → ℝ) : Prop :=
  ∃ θ > 0, ∀ η > 0, ∃ R > 0, ∃ δ > 0, ∀ᶠ n in l, ∀ x ∈ annulus (z n) (R * lam n) (δ * ρ n),
    f n x ≤ η * neckWeight θ (R * lam n) (δ * ρ n) ‖x - z n‖ / ‖x - z n‖ ^ 2

def NeckMassVanishes (l : Filter ι) (u : ι → RealFourSpace → ℝ) (z : ι → RealFourSpace) (lam ρ : ι → ℝ) : Prop :=
  ∀ η > 0, ∃ R > 0, ∃ δ > 0, ∀ᶠ n in l, IntegrableOn (u n) (annulus (z n) (R * lam n) (δ * ρ n)) ∧
    (∫ x in annulus (z n) (R * lam n) (δ * ρ n), |u n x|) ≤ η

def MassConcentratesAt (l : Filter ι) (u : ι → RealFourSpace → ℝ) (y : ι → RealFourSpace) (ρ : ι → ℝ) (M : ℝ) : Prop :=
  ∀ η > 0, ∃ δ₀ > 0, ∀ δ ∈ Ioc 0 δ₀, ∀ᶠ n in l, |(∫ x in ball (y n) (δ * ρ n), u n x) - M| ≤ η

def TendstoDensityAddAtoms (l : Filter ι) (u : ι → RealFourSpace → ℝ) (f : RealFourSpace → ℝ) (K : Finset RealFourSpace) (m : RealFourSpace → ℝ) : Prop :=
  ∀ φ : RealFourSpace → ℝ, Continuous φ → HasCompactSupport φ →
    Tendsto (fun n => ∫ y, φ y * u n y) l (𝓝 ((∫ y, φ y * f y) + ∑ w ∈ K, m w * φ w))

def EventuallyContinuousNonnegOn (l : Filter ι) (u : ι → RealFourSpace → ℝ) (O : Set RealFourSpace) : Prop :=
  ∀ᶠ n in l, ContinuousOn (u n) O ∧ ∀ x ∈ O, 0 ≤ u n x

structure ShrinkingAffineChart (l : Filter ι) (z : ι → RealFourSpace) (lam : ι → ℝ) (L : ι → RealFourSpace →L[ℝ] RealFourSpace) (z₀ : RealFourSpace)
    (L₀ : RealFourSpace →L[ℝ] RealFourSpace) : Prop where
  scale_pos : ∀ n, 0 < lam n
  tendsto_scale_zero : Tendsto lam l (𝓝 0)
  tendsto_center : Tendsto z l (𝓝 z₀)
  tendsto_linearPart : Tendsto L l (𝓝 L₀)
  isInvertible_limitLinearPart : L₀.IsInvertible

def childAttachmentPoints (par : J → Option J) (att : J → RealFourSpace) (v : J) : Set RealFourSpace := att '' {c | par c = some v}
def IsDescendant (par : J → Option J) (w v : J) : Prop := Relation.ReflTransGen (fun a b => par a = some b) w v
open Classical in
def subtreeMass [Fintype J] (par : J → Option J) (m : J → ℝ) (v : J) : ℝ := ∑ w, if IsDescendant par w v then m w else 0

def parentScale (par : J → Option J) (lam : J → ι → ℝ) (v : J) (n : ι) : ℝ := (par v).elim 1 fun u => lam u n

structure AffineChartForest (l : Filter ι) (par : J → Option J) (att base : J → RealFourSpace) (z : J → ι → RealFourSpace) (lam : J → ι → ℝ)
    (L : J → ι → RealFourSpace →L[ℝ] RealFourSpace) (L₀ : J → RealFourSpace →L[ℝ] RealFourSpace) : Prop where
  exists_depth_lt_of_parent : ∃ d : J → ℕ, ∀ v u, par v = some u → d u < d v
  shrinkingAffineChart : ∀ v, ShrinkingAffineChart l (z v) (lam v) (L v) (base v) (L₀ v)
  compatible_of_parent : ∀ v u, par v = some u → base v = base u ∧ |(L₀ v).det| = |(L₀ u).det| ∧
    Tendsto (fun n => lam v n / lam u n) l (𝓝 0) ∧
    ∃ y : ι → RealFourSpace, Tendsto y l (𝓝 (att v)) ∧ ∀ᶠ n in l, z v n = affineRescale (z u n) (lam u n) (L u n) (y n)
  attachment_ne_of_siblings : ∀ v w u, v ≠ w → par v = some u → par w = some u → att v ≠ att w

structure ForestDensityProfiles (l : Filter ι) (par : J → Option J) (att base : J → RealFourSpace) (z : J → ι → RealFourSpace) (lam : J → ι → ℝ)
    (L : J → ι → RealFourSpace →L[ℝ] RealFourSpace) (u : J → ι → RealFourSpace → ℝ) (u' : J → RealFourSpace → ℝ) : Prop where
  density_eq_of_parent : ∀ v w, par v = some w → u v = u w
  exists_continuousOn_ball : ∀ v, ∃ ρ > 0, ∀ᶠ n in l, ContinuousOn (u v n) (ball (base v) ρ)
  tendstoUniformlyOn_rescaledDensity : ∀ v, ∀ K ⊆ (childAttachmentPoints par att v)ᶜ, IsCompact K → TendstoUniformlyOn
    (fun n y => lam v n ^ 4 * u v n (affineRescale (z v n) (lam v n) (L v n) y)) (u' v) l K
  integrable_profile : ∀ v, Integrable (u' v)
  no_mass_on_neck : ∀ v, NeckMassVanishes l (u v) (z v) (lam v) (parentScale par lam v)

def NeckEstimates : Prop := ∀ (ι : Type) (l : Filter ι) (f : ι → RealFourSpace → ℝ) (z : ι → RealFourSpace) (lam ρ : ι → ℝ),
  (∀ᶠ n in l, 0 < lam n ∧ 0 < ρ n) → NeckPointwiseDecay l f z lam ρ →
  (∃ θ₀ > 0, ∀ θ ∈ Ioc 0 θ₀, ∀ η > 0, ∃ R₀ > 0, ∃ δ₀ > 0, ∀ R ≥ R₀, ∀ δ ∈ Ioc 0 δ₀, ∀ᶠ n in l,
    ∀ x ∈ annulus (z n) (R * lam n) (δ * ρ n),
      f n x ≤ η * neckWeight θ (R * lam n) (δ * ρ n) ‖x - z n‖ / ‖x - z n‖ ^ 2) ∧
  (∀ (f' u : ι → RealFourSpace → ℝ) (z₀ : RealFourSpace) (c τ : ℝ), 0 < τ → NeckPointwiseDecay l f' z lam ρ → Tendsto z l (𝓝 z₀) →
    (∀ᶠ n in l, ρ n ≤ 1 ∧ ContinuousOn (u n) (ball z₀ τ) ∧ ∀ x ∈ ball z₀ τ,
      0 ≤ f n x ∧ 0 ≤ f' n x ∧ |u n x| ≤ c * f n x * f' n x) → NeckMassVanishes l u z lam ρ) ∧
  ∀ (f' : ι → RealFourSpace → ℝ) (z' : ι → RealFourSpace) (lam' ρ' : ι → ℝ) (χ : RealFourSpace → RealFourSpace) (x₀ : RealFourSpace) (τ c C : ℝ), 0 < τ → 0 < c →
    0 ≤ C → (∀ x ∈ ball x₀ τ, ∀ y ∈ ball x₀ τ, c * ‖x - y‖ ≤ ‖χ x - χ y‖ ∧ ‖χ x - χ y‖ ≤ C * ‖x - y‖) →
    Tendsto z' l (𝓝 x₀) → (∀ᶠ n in l, 0 < lam' n ∧ 0 < ρ' n ∧ lam n ≤ C * lam' n ∧ ρ' n ≤ C * ρ n ∧
      ρ' n ≤ C ∧ ‖χ (z' n) - z n‖ ≤ C * lam n ∧ ∀ x ∈ ball x₀ τ, f' n x ≤ C * f n (χ x)) →
    NeckPointwiseDecay l f' z' lam' ρ'

def ExistsConcentrationScale : Prop := ∀ (ι : Type) (l : Filter ι) (u : ι → RealFourSpace → ℝ) (z₀ : RealFourSpace) (τ : ℝ) (y : ι → RealFourSpace)
  (ρ : ι → ℝ) (M ε δ₁ : ℝ), 0 < τ → EventuallyContinuousNonnegOn l u (ball z₀ τ) → Tendsto y l (𝓝 z₀) →
  (∀ᶠ n in l, 0 < ρ n ∧ ρ n ≤ 1) → MassConcentratesAt l u y ρ M → 0 < ε → 4 * ε ≤ M → 0 < δ₁ →
  ∃ δ ∈ Ioc 0 δ₁, ∃ (z : ι → RealFourSpace) (lam : ι → ℝ), (∀ n, 0 < lam n) ∧
    Tendsto (fun n => lam n / ρ n) l (𝓝 0) ∧ Tendsto (fun n => ‖z n - y n‖ / ρ n) l (𝓝 0) ∧
    ∀ᶠ n in l, |(∫ x in ball (y n) (δ * ρ n), u n x) - M| ≤ ε / 2 ∧
      (∫ x in ball (y n) (δ * ρ n) \ ball (z n) (lam n), u n x) ≤ ε ∧
      ∀ z', ε < ∫ x in ball (y n) (δ * ρ n) \ ball z' (lam n / 2), u n x

def WeakLimitUnique : Prop := ∀ (ι : Type) (l : Filter ι) [l.NeBot] (u : ι → RealFourSpace → ℝ) (f f' : RealFourSpace → ℝ)
  (K K' : Finset RealFourSpace) (m m' : RealFourSpace → ℝ), Continuous f → Continuous f' → (∀ w ∈ K, m w ≠ 0) →
  (∀ w ∈ K', m' w ≠ 0) → TendstoDensityAddAtoms l u f K m → TendstoDensityAddAtoms l u f' K' m' → f = f' ∧ K = K' ∧ ∀ w ∈ K, m w = m' w

def WeakLimitAffineReparametrization : Prop := ∀ (ι : Type) (l : Filter ι) (u a : ι → RealFourSpace → ℝ) (f : RealFourSpace → ℝ) (K K' : Finset RealFourSpace)
  (m : RealFourSpace → ℝ) (c : ι → RealFourSpace) (c₀ : RealFourSpace) (M : ι → RealFourSpace →L[ℝ] RealFourSpace) (M₀ : RealFourSpace →L[ℝ] RealFourSpace),
  (∀ R, EventuallyContinuousNonnegOn l u (ball 0 R)) → Continuous f → TendstoDensityAddAtoms l u f K m → Tendsto c l (𝓝 c₀) →
  Tendsto M l (𝓝 M₀) → M₀.IsInvertible → (∀ R, ∀ᶠ n in l, ContinuousOn (a n) (ball 0 R)) →
  (∀ R, TendstoUniformlyOn a (fun _ => |M₀.det|) l (ball 0 R)) → (∀ y, y ∈ K' ↔ c₀ + M₀ y ∈ K) →
  TendstoDensityAddAtoms l (fun n y => a n y * u n (c n + M n y)) (fun y => |M₀.det| * f (c₀ + M₀ y)) K'
    fun y => m (c₀ + M₀ y)

def ChartLimitMassIdentity : Prop := ∀ (ι : Type) (l : Filter ι) [l.NeBot] (u : ι → RealFourSpace → ℝ) (z : ι → RealFourSpace) (lam : ι → ℝ)
  (L : ι → RealFourSpace →L[ℝ] RealFourSpace) (z₀ : RealFourSpace) (L₀ : RealFourSpace →L[ℝ] RealFourSpace) (τ : ℝ) (f : RealFourSpace → ℝ) (K : Finset RealFourSpace) (m : RealFourSpace → ℝ),
  0 < τ → EventuallyContinuousNonnegOn l u (ball z₀ τ) → ShrinkingAffineChart l z lam L z₀ L₀ → Continuous f → Integrable f →
  TendstoDensityAddAtoms l (fun n y => lam n ^ 4 * |(L n).det| * u n (affineRescale (z n) (lam n) (L n) y)) f K m →
  (∀ w ∈ K, 0 ≤ m w ∧ MassConcentratesAt l u (fun n => affineRescale (z n) (lam n) (L n) w) lam (m w)) ∧
  ∀ (y : ι → RealFourSpace) (ρ : ι → ℝ) (M : ℝ), (∀ᶠ n in l, 0 < ρ n ∧ ρ n ≤ 1) →
    Tendsto (fun n => lam n / ρ n) l (𝓝 0) → Tendsto (fun n => ‖z n - y n‖ / ρ n) l (𝓝 0) →
    (MassConcentratesAt l u y ρ M → NeckMassVanishes l u z lam ρ → M = (∫ x, f x) + ∑ w ∈ K, m w) ∧
    ∀ δ ε : ℝ, 0 < δ → δ ≤ τ / 2 → 0 < ε →
      (∀ᶠ n in l, |(∫ x in ball (y n) (δ * ρ n), u n x) - M| ≤ ε / 2 ∧
        ∀ z', ε < ∫ x in ball (y n) (δ * ρ n) \ ball z' (lam n / 2), u n x) → ∀ w ∈ K, m w < M

def SubtreeMassConcentration : Prop := ∀ (ι J : Type) [Fintype J] [DecidableEq J] (l : Ultrafilter ι) (par : J → Option J)
  (att base : J → RealFourSpace) (z : J → ι → RealFourSpace) (lam : J → ι → ℝ) (L : J → ι → RealFourSpace →L[ℝ] RealFourSpace) (L₀ : J → RealFourSpace →L[ℝ] RealFourSpace),
  AffineChartForest (l : Filter ι) par att base z lam L L₀ →
  ∀ u u', ForestDensityProfiles (l : Filter ι) par att base z lam L u u' → ∀ v,
  MassConcentratesAt (l : Filter ι) (u v) (z v) (parentScale par lam v) (|(L₀ v).det| * subtreeMass par (fun w => ∫ y, u' w y) v) ∧
  (par v = none → MassConcentratesAt (l : Filter ι) (u v) (fun _ => base v) (fun _ => 1)
    (|(L₀ v).det| * subtreeMass par (fun w => ∫ y, u' w y) v))

def VertexScaleWeakLimit : Prop := ∀ (ι J : Type) [Fintype J] [DecidableEq J] (l : Ultrafilter ι) (par : J → Option J)
  (att base : J → RealFourSpace) (z : J → ι → RealFourSpace) (lam : J → ι → ℝ) (L : J → ι → RealFourSpace →L[ℝ] RealFourSpace) (L₀ : J → RealFourSpace →L[ℝ] RealFourSpace),
  AffineChartForest (l : Filter ι) par att base z lam L L₀ →
  ∀ u u', ForestDensityProfiles (l : Filter ι) par att base z lam L u u' → ∀ v (φ : RealFourSpace → ℝ),
  Continuous φ → HasCompactSupport φ →
  Tendsto (fun n => ∫ y, φ y * (lam v n ^ 4 * u v n (affineRescale (z v n) (lam v n) (L v n) y))) l
    (𝓝 ((∫ y, φ y * u' v y) +
      ∑ c, if par c = some v then subtreeMass par (fun w => ∫ y, u' w y) c * φ (att c) else 0))

def FarChartSingleAtom : Prop := ∀ (ι J : Type) [Fintype J] [DecidableEq J] (l : Ultrafilter ι) (par : J → Option J)
  (att base : J → RealFourSpace) (z : J → ι → RealFourSpace) (lam : J → ι → ℝ) (L : J → ι → RealFourSpace →L[ℝ] RealFourSpace) (L₀ : J → RealFourSpace →L[ℝ] RealFourSpace),
  AffineChartForest (l : Filter ι) par att base z lam L L₀ →
  ∀ u u', ForestDensityProfiles (l : Filter ι) par att base z lam L u u' → ∀ v₀, par v₀ = none →
  ∀ (y : ι → RealFourSpace) (μ : ι → ℝ) (M : ι → RealFourSpace →L[ℝ] RealFourSpace) (M₀ : RealFourSpace →L[ℝ] RealFourSpace),
  ShrinkingAffineChart (l : Filter ι) y μ M (base v₀) M₀ →
  (∀ v, IsDescendant par v v₀ →
    Tendsto (fun n => |Real.log (μ n / lam v n)| + ‖y n - z v n‖ / lam v n) l atTop) →
  ∃ (c : ℝ) (w : RealFourSpace), ∀ φ : RealFourSpace → ℝ, Continuous φ → HasCompactSupport φ →
    Tendsto (fun n => ∫ x, φ x * (μ n ^ 4 * u v₀ n (affineRescale (y n) (μ n) (M n) x))) l (𝓝 (c * φ w))

def VertexBodiesDisjoint : Prop := ∀ (ι J : Type) [Fintype J] [DecidableEq J] (l : Ultrafilter ι) (par : J → Option J)
  (att base : J → RealFourSpace) (z : J → ι → RealFourSpace) (lam : J → ι → ℝ) (L : J → ι → RealFourSpace →L[ℝ] RealFourSpace) (L₀ : J → RealFourSpace →L[ℝ] RealFourSpace),
  AffineChartForest (l : Filter ι) par att base z lam L L₀ →
  (∀ v, ∃ v₀, par v₀ = none ∧ IsDescendant par v v₀) ∧
  (∀ v w, IsDescendant par v w → base v = base w) ∧
  ∀ v w v₀, v ≠ w → IsDescendant par v v₀ → IsDescendant par w v₀ → ∀ K K' : Set RealFourSpace, IsCompact K → IsCompact K' →
    K ⊆ (childAttachmentPoints par att v)ᶜ → K' ⊆ (childAttachmentPoints par att w)ᶜ → ∀ᶠ n in (l : Filter ι),
      Disjoint (affineRescale (z v n) (lam v n) (L v n) '' K) (affineRescale (z w n) (lam w n) (L w n) '' K')

def ExistsFiniteForestResolution : Prop := ∀ (At Nd : Type) (N : At → ℕ) (Good : At → Prop) (K : Nd → Finset RealFourSpace)
  (nx : Nd → RealFourSpace → At) (Res : At → Nd → Prop),
  (∀ a, Good a → ∃ v, Res a v ∧ ∀ y ∈ K v, Good (nx v y) ∧ N (nx v y) < N a) →
  ∀ (S : Type) [Fintype S] (a₀ : S → At), (∀ p, Good (a₀ p)) →
  ∃ (n : ℕ) (par : Fin n → Option (Fin n)) (rt : Fin n → S) (att : Fin n → RealFourSpace) (nd : Fin n → Nd),
    (∀ v u, par v = some u → u < v ∧ rt v = rt u ∧ att v ∈ K (nd u) ∧ Res (nx (nd u) (att v)) (nd v)) ∧
    (∀ v, par v = none → Res (a₀ (rt v)) (nd v)) ∧ (∀ p, ∃! v, par v = none ∧ rt v = p) ∧
    ∀ u, ∀ y ∈ K (nd u), ∃! v, par v = some u ∧ att v = y

end MonopoleEquations
