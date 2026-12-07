import ClassicalDifferentialTopology.ClassicalTopology.HomotopyTheory.CubeHomotopyExtension
import Mathlib.Topology.Homotopy.Equiv
import Mathlib.Topology.Homotopy.Path
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Topology.Connected.PathConnected
set_option backward.isDefEq.respectTransparency false

open scoped unitInterval Topology Topology.Homotopy

noncomputable section

universe u v w

namespace GenLoop

variable {N : Type*} {X : Type u} {Y : Type v} {Z : Type w}
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] {x : X}

def map (f : C(X, Y)) (p : Ω^ N X x) : Ω^ N Y (f x) :=
  ⟨f.comp p, fun y hy => by simp [GenLoop.boundary p y hy]⟩

@[simp] lemma map_apply (f : C(X, Y)) (p : Ω^ N X x) (y : I^N) : map f p y = f (p y) := rfl

lemma coe_map (f : C(X, Y)) (p : Ω^ N X x) : ((map f p : Ω^ N Y (f x)) : C(I^N, Y)) = f.comp p :=
  rfl

lemma map_id (p : Ω^ N X x) : map (ContinuousMap.id X) p = p := by ext; rfl

lemma map_comp (g : C(Y, Z)) (f : C(X, Y)) (p : Ω^ N X x) :
    map (g.comp f) p = map g (map f p) := by ext; rfl

lemma map_const (f : C(X, Y)) : map f (const : Ω^ N X x) = const := by ext; simp

theorem Homotopic.map {p q : Ω^ N X x} (h : Homotopic p q) (f : C(X, Y)) :
    Homotopic (map f p) (map f q) :=
  ContinuousMap.HomotopicRel.comp_continuousMap h f

section

variable [DecidableEq N]

lemma transAt_apply (i : N) (p q : Ω^ N X x) (y : I^N) :
    transAt i p q y =
      if (y i : ℝ) ≤ 1 / 2 then p (Function.update y i (Set.projIcc 0 1 zero_le_one (2 * y i)))
      else q (Function.update y i (Set.projIcc 0 1 zero_le_one (2 * y i - 1))) :=
  rfl

lemma map_transAt (i : N) (f : C(X, Y)) (p q : Ω^ N X x) :
    map f (transAt i p q) = transAt i (map f p) (map f q) := by
  ext y; simp only [map_apply, transAt_apply]; split_ifs <;> rfl

end

variable {x₀ x₁ x₂ : X}

structure HomotopyAlongPath (γ : Path x₀ x₁) (p : Ω^ N X x₀) (q : Ω^ N X x₁) where
  homotopy : (p : C(I^N, X)).Homotopy (q : C(I^N, X))
  apply_boundary : ∀ (t : I), ∀ y ∈ Cube.boundary N, homotopy (t, y) = γ t

namespace HomotopyAlongPath

variable {γ : Path x₀ x₁} {δ : Path x₁ x₂} {p p' : Ω^ N X x₀} {q q' : Ω^ N X x₁} {r : Ω^ N X x₂}

def refl (p : Ω^ N X x₀) : HomotopyAlongPath (Path.refl x₀) p p where
  homotopy := ContinuousMap.Homotopy.refl _
  apply_boundary t y hy := by simpa using GenLoop.boundary p y hy

def trans (A : HomotopyAlongPath γ p q) (B : HomotopyAlongPath δ q r) : HomotopyAlongPath (γ.trans δ) p r where
  homotopy := A.homotopy.trans B.homotopy
  apply_boundary t y hy := by
    rw [ContinuousMap.Homotopy.trans_apply, Path.trans_apply]
    split_ifs <;> simp [A.apply_boundary _ y hy, B.apply_boundary _ y hy]

def ofHomotopy {f g : C(X, Y)} (F : f.Homotopy g) (p : Ω^ N X x₀) :
    HomotopyAlongPath (F.evalAt x₀) (GenLoop.map f p) (GenLoop.map g p) where
  homotopy := F.compContinuousMap (p : C(I^N, X))
  apply_boundary t y hy := by
    show F (t, p y) = F (t, x₀)
    rw [GenLoop.boundary p y hy]

section

variable [DecidableEq N]

def transAt (i : N) (A : HomotopyAlongPath γ p q) (B : HomotopyAlongPath γ p' q') :
    HomotopyAlongPath γ (GenLoop.transAt i p p') (GenLoop.transAt i q q') where
  homotopy :=
    { toFun z :=
        if (z.2 i : ℝ) ≤ 1 / 2 then
          A.homotopy (z.1, Function.update z.2 i (Set.projIcc 0 1 zero_le_one (2 * z.2 i)))
        else
          B.homotopy (z.1, Function.update z.2 i (Set.projIcc 0 1 zero_le_one (2 * z.2 i - 1)))
      continuous_toFun := by
        refine Continuous.if_le ?_ ?_ (by fun_prop) continuous_const ?_
        · exact A.homotopy.continuous.comp (continuous_fst.prodMk
            (continuous_snd.update i (continuous_projIcc.comp (by fun_prop))))
        · exact B.homotopy.continuous.comp (continuous_fst.prodMk
            (continuous_snd.update i (continuous_projIcc.comp (by fun_prop))))
        · rintro ⟨t, y⟩ (hy : (y i : ℝ) = 1 / 2)
          have h1 : Function.update y i (Set.projIcc 0 1 zero_le_one (2 * y i)) ∈
              Cube.boundary N := ⟨i, Or.inr (by
                rw [Function.update_self, hy]; norm_num [Set.projIcc_of_right_le])⟩
          have h0 : Function.update y i (Set.projIcc 0 1 zero_le_one (2 * y i - 1)) ∈
              Cube.boundary N := ⟨i, Or.inl (by
                rw [Function.update_self, hy]; norm_num [Set.projIcc_of_le_left])⟩
          simp only
          rw [A.apply_boundary t _ h1, B.apply_boundary t _ h0]
      map_zero_left y := by simp [GenLoop.transAt_apply]
      map_one_left y := by simp [GenLoop.transAt_apply] }
  apply_boundary t y hy := by
    obtain ⟨j, hj⟩ := hy
    change (if (y i : ℝ) ≤ 1 / 2 then _ else _) = γ t
    split_ifs with h
    · refine A.apply_boundary t _ ?_
      by_cases hji : j = i
      · subst hji
        refine ⟨j, Or.inl ?_⟩
        rw [Function.update_self]
        rcases hj with hj | hj
        · simp only [hj]; norm_num [Set.projIcc_of_le_left]
        · rw [hj] at h; norm_num at h
      · exact ⟨j, by rwa [Function.update_of_ne hji]⟩
    · refine B.apply_boundary t _ ?_
      by_cases hji : j = i
      · subst hji
        refine ⟨j, Or.inr ?_⟩
        rw [Function.update_self]
        rcases hj with hj | hj
        · rw [hj] at h; norm_num at h
        · simp only [hj]; norm_num [Set.projIcc_of_right_le]
      · exact ⟨j, by rwa [Function.update_of_ne hji]⟩

end

end HomotopyAlongPath

section

variable [Fintype N]

open ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy

def dragHomotopy (γ : Path x₀ x₁) (p : Ω^ N X x₀) : C(I × I^N, X) :=
  (Cube.homotopyExtensionRetraction N).homotopyExtension Cube.isClosed_boundary (p : C(I^N, X)) (fun z => γ z.1)
    (by fun_prop : Continuous fun z : I × (I^N) => γ z.1).continuousOn
    (fun b hb => by simp [GenLoop.boundary p b hb])

lemma dragHomotopy_apply_zero (γ : Path x₀ x₁) (p : Ω^ N X x₀) (y : I^N) :
    dragHomotopy γ p (0, y) = p y :=
  HomotopyExtensionRetraction.homotopyExtension_apply_zero _ _ _ _ _ _ y

lemma dragHomotopy_apply_of_mem_boundary (γ : Path x₀ x₁) (p : Ω^ N X x₀) (t : I) {y : I^N}
    (hy : y ∈ Cube.boundary N) : dragHomotopy γ p (t, y) = γ t :=
  HomotopyExtensionRetraction.homotopyExtension_apply_of_mem _ _ _ _ _ _ t hy

def drag (γ : Path x₀ x₁) (p : Ω^ N X x₀) : Ω^ N X x₁ :=
  ⟨⟨fun y => dragHomotopy γ p (1, y), by fun_prop⟩, fun y hy => by
    simp [dragHomotopy_apply_of_mem_boundary γ p 1 hy]⟩

@[simp] lemma drag_apply (γ : Path x₀ x₁) (p : Ω^ N X x₀) (y : I^N) :
    drag γ p y = dragHomotopy γ p (1, y) := rfl

def dragAlongPath (γ : Path x₀ x₁) (p : Ω^ N X x₀) : HomotopyAlongPath γ p (drag γ p) where
  homotopy :=
    { toContinuousMap := dragHomotopy γ p
      map_zero_left := dragHomotopy_apply_zero γ p
      map_one_left := fun _ => rfl }
  apply_boundary t _ hy := dragHomotopy_apply_of_mem_boundary γ p t hy

theorem HomotopyAlongPath.homotopic_of_homotopic {γ γ' : Path x₀ x₁} {p p' : Ω^ N X x₀} {q q' : Ω^ N X x₁}
    (A : HomotopyAlongPath γ p q) (A' : HomotopyAlongPath γ' p' q') (hp : Homotopic p p')
    (hγ : γ.Homotopic γ') : Homotopic q q' := by
  obtain ⟨K⟩ := hp
  obtain ⟨G⟩ := hγ
  classical
  let φ : I × (I × (I^N)) → X := fun z =>
    if z.2.1 = 0 then A.homotopy (z.1, z.2.2)
    else if z.2.1 = 1 then A'.homotopy (z.1, z.2.2)
    else if z.2.2 ∈ Cube.boundary N then G (z.2.1, z.1)
    else K (z.2.1, z.2.2)
  have hφ0 : ∀ s y, φ (0, (s, y)) = K (s, y) := by
    intro s y
    simp only [φ]
    split_ifs with h0 h1 hb
    · subst h0; simp
    · subst h1; simp
    · rw [K.eq_fst s hb, GenLoop.coe_coe, GenLoop.boundary p y hb]; simp
    · rfl
  have hφs0 : ∀ t y, φ (t, (0, y)) = A.homotopy (t, y) := fun t y => by simp [φ]
  have hφs1 : ∀ t y, φ (t, (1, y)) = A'.homotopy (t, y) := fun t y => by simp [φ]
  have hφb : ∀ t s y, y ∈ Cube.boundary N → φ (t, (s, y)) = G (s, t) := by
    intro t s y hy
    simp only [φ]
    split_ifs with h0 h1
    · subst h0; rw [A.apply_boundary t y hy]; simp
    · subst h1; rw [A'.apply_boundary t y hy]; simp
    · rfl
  have hcont : ContinuousOn φ (HomotopyExtensionRetraction.cylinderBase (Cube.prodBoundary N)) := by
    have c0 : ContinuousOn φ {z | z.1 = 0} :=
      (K.continuous.comp continuous_snd).continuousOn.congr fun z hz => by
        obtain ⟨t, s, y⟩ := z
        simp only [Set.mem_setOf_eq] at hz
        subst hz; exact hφ0 s y
    have c1 : ContinuousOn φ {z | z.2.1 = 0} :=
      (A.homotopy.continuous.comp (continuous_fst.prodMk continuous_snd.snd)).continuousOn.congr
        fun z hz => by
          obtain ⟨t, s, y⟩ := z
          simp only [Set.mem_setOf_eq] at hz
          subst hz; exact hφs0 t y
    have c2 : ContinuousOn φ {z | z.2.1 = 1} :=
      (A'.homotopy.continuous.comp (continuous_fst.prodMk continuous_snd.snd)).continuousOn.congr
        fun z hz => by
          obtain ⟨t, s, y⟩ := z
          simp only [Set.mem_setOf_eq] at hz
          subst hz; exact hφs1 t y
    have c3 : ContinuousOn φ {z | z.2.2 ∈ Cube.boundary N} :=
      (G.continuous.comp (continuous_snd.fst.prodMk continuous_fst)).continuousOn.congr
        fun z hz => by
          obtain ⟨t, s, y⟩ := z
          exact hφb t s y hz
    have := c0.union_of_isClosed ((c1.union_of_isClosed c2
      (isClosed_eq (continuous_fst.comp continuous_snd) continuous_const)
      (isClosed_eq (continuous_fst.comp continuous_snd) continuous_const)).union_of_isClosed c3
      ((isClosed_eq (continuous_fst.comp continuous_snd) continuous_const).union
        (isClosed_eq (continuous_fst.comp continuous_snd) continuous_const))
      (Cube.isClosed_boundary.preimage (continuous_snd.comp continuous_snd)))
      (isClosed_eq continuous_fst continuous_const)
      (((isClosed_eq (continuous_fst.comp continuous_snd) continuous_const).union
        (isClosed_eq (continuous_fst.comp continuous_snd) continuous_const)).union
        (Cube.isClosed_boundary.preimage (continuous_snd.comp continuous_snd)))
    convert this using 1
    rfl
  let ρ := Cube.homotopyExtensionRetractionProd N
  have hΦc : Continuous (ρ.extend φ) := ρ.continuous_extend hcont
  have hΦeq : ∀ t s y, (s = 0 ∨ s = 1) ∨ y ∈ Cube.boundary N →
      ρ.extend φ (t, (s, y)) = φ (t, (s, y)) := fun t s y h => ρ.extend_apply_of_mem_cylinderBase φ (Or.inr h)
  refine ⟨{ toFun := fun z => ρ.extend φ (1, z),
             continuous_toFun := hΦc.comp (continuous_const.prodMk continuous_id),
             map_zero_left := ?_, map_one_left := ?_, prop' := ?_ }⟩
  · intro y
    rw [hΦeq 1 0 y (Or.inl (Or.inl rfl)), hφs0]; exact A.homotopy.apply_one y
  · intro y
    rw [hΦeq 1 1 y (Or.inl (Or.inr rfl)), hφs1]; exact A'.homotopy.apply_one y
  · intro s y hy
    change ρ.extend φ (1, (s, y)) = q y
    rw [hΦeq 1 s y (Or.inr hy), hφb 1 s y hy, GenLoop.boundary q y hy]
    simp

end

end GenLoop

namespace HomotopyGroup

variable {N : Type*} {X : Type u} {Y : Type v} {Z : Type w}
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] {x : X}

def map (f : C(X, Y)) : HomotopyGroup N X x → HomotopyGroup N Y (f x) :=
  Quotient.map (GenLoop.map f) fun _ _ h => GenLoop.Homotopic.map h f

@[simp] lemma map_mk (f : C(X, Y)) (p : Ω^ N X x) :
    map f (⟦p⟧ : HomotopyGroup N X x) = ⟦GenLoop.map f p⟧ := rfl

@[simp] lemma map_id (a : HomotopyGroup N X x) : map (ContinuousMap.id X) a = a := by
  induction a using Quotient.inductionOn with
  | h p => exact congrArg (Quotient.mk _) (GenLoop.map_id p)

lemma map_comp (g : C(Y, Z)) (f : C(X, Y)) (a : HomotopyGroup N X x) :
    map (g.comp f) a = map g (map f a) := by
  induction a using Quotient.inductionOn with
  | h p => exact congrArg (Quotient.mk _) (GenLoop.map_comp g f p)

section

variable [DecidableEq N] [Nonempty N]

lemma homotopyGroupMap_one (f : C(X, Y)) : map f (1 : HomotopyGroup N X x) = 1 := by
  simp only [one_def, map_mk, GenLoop.map_const]

lemma homotopyGroupMap_mul (f : C(X, Y)) (a b : HomotopyGroup N X x) : map f (a * b) = map f a * map f b := by
  obtain i := Classical.arbitrary N
  induction a, b using Quotient.inductionOn₂ with
  | h p q =>
    have h1 := mul_spec (x := x) (i := i) (p := p) (q := q)
    have h2 := mul_spec (x := f x) (i := i) (p := GenLoop.map f p) (q := GenLoop.map f q)
    dsimp only at h1 h2
    rw [h1]
    simp only [map_mk]
    rw [GenLoop.map_transAt]
    exact h2.symm

def mapHom (f : C(X, Y)) : HomotopyGroup N X x →* HomotopyGroup N Y (f x) where
  toFun := map f
  map_one' := homotopyGroupMap_one f
  map_mul' := homotopyGroupMap_mul f

@[simp] lemma mapHom_apply (f : C(X, Y)) (a : HomotopyGroup N X x) : mapHom f a = map f a := rfl

end

section

variable [Fintype N] {x₀ x₁ x₂ : X}

def transport (γ : Path x₀ x₁) : HomotopyGroup N X x₀ → HomotopyGroup N X x₁ :=
  Quotient.map (GenLoop.drag γ) fun p p' h =>
    (GenLoop.dragAlongPath γ p).homotopic_of_homotopic (GenLoop.dragAlongPath γ p') h (.refl γ)

lemma transport_mk (γ : Path x₀ x₁) (p : Ω^ N X x₀) :
    transport γ (⟦p⟧ : HomotopyGroup N X x₀) = ⟦GenLoop.drag γ p⟧ := rfl

theorem transport_mk_eq_of_homotopyAlongPath {γ : Path x₀ x₁} {p : Ω^ N X x₀} {q : Ω^ N X x₁}
    (A : GenLoop.HomotopyAlongPath γ p q) : transport γ (⟦p⟧ : HomotopyGroup N X x₀) = ⟦q⟧ :=
  Quotient.sound ((GenLoop.dragAlongPath γ p).homotopic_of_homotopic A (.refl p) (.refl γ))

theorem transport_eq_of_homotopic {γ γ' : Path x₀ x₁} (h : γ.Homotopic γ') (a : HomotopyGroup N X x₀) :
    transport γ a = transport γ' a := by
  induction a using Quotient.inductionOn with
  | h p =>
    exact Quotient.sound
      ((GenLoop.dragAlongPath γ p).homotopic_of_homotopic (GenLoop.dragAlongPath γ' p) (.refl p) h)

@[simp] theorem transport_refl (a : HomotopyGroup N X x₀) : transport (Path.refl x₀) a = a := by
  induction a using Quotient.inductionOn with
  | h p => exact transport_mk_eq_of_homotopyAlongPath (GenLoop.HomotopyAlongPath.refl p)

theorem transport_trans (γ : Path x₀ x₁) (δ : Path x₁ x₂) (a : HomotopyGroup N X x₀) :
    transport (γ.trans δ) a = transport δ (transport γ a) := by
  induction a using Quotient.inductionOn with
  | h p => exact transport_mk_eq_of_homotopyAlongPath ((GenLoop.dragAlongPath γ p).trans (GenLoop.dragAlongPath δ _))

@[simp] theorem transport_symm_transport (γ : Path x₀ x₁) (a : HomotopyGroup N X x₀) :
    transport γ.symm (transport γ a) = a := by
  rw [← transport_trans, transport_eq_of_homotopic (Path.Homotopic.trans_symm γ), transport_refl]

@[simp] theorem transport_transport_symm (γ : Path x₀ x₁) (b : HomotopyGroup N X x₁) :
    transport γ (transport γ.symm b) = b := by
  simpa using transport_symm_transport γ.symm b

def transportEquiv (γ : Path x₀ x₁) : HomotopyGroup N X x₀ ≃ HomotopyGroup N X x₁ where
  toFun := transport γ
  invFun := transport γ.symm
  left_inv := transport_symm_transport γ
  right_inv := transport_transport_symm γ

@[simp] lemma transportEquiv_apply (γ : Path x₀ x₁) (a : HomotopyGroup N X x₀) :
    transportEquiv γ a = transport γ a := rfl

theorem transport_mul [DecidableEq N] [Nonempty N] (γ : Path x₀ x₁) (a b : HomotopyGroup N X x₀) :
    transport γ (a * b) = transport γ a * transport γ b := by
  obtain i := Classical.arbitrary N
  induction a, b using Quotient.inductionOn₂ with
  | h p q =>
    have h1 := mul_spec (x := x₀) (i := i) (p := p) (q := q)
    have h2 := mul_spec (x := x₁) (i := i) (p := GenLoop.drag γ p) (q := GenLoop.drag γ q)
    dsimp only at h1 h2
    rw [h1]
    simp only [transport_mk]
    rw [h2]
    exact transport_mk_eq_of_homotopyAlongPath ((GenLoop.dragAlongPath γ q).transAt i (GenLoop.dragAlongPath γ p))

def transportMulEquiv [DecidableEq N] [Nonempty N] (γ : Path x₀ x₁) :
    HomotopyGroup N X x₀ ≃* HomotopyGroup N X x₁ :=
  { transportEquiv γ with map_mul' := transport_mul γ }

@[simp] lemma transportMulEquiv_apply [DecidableEq N] [Nonempty N] (γ : Path x₀ x₁)
    (a : HomotopyGroup N X x₀) : transportMulEquiv γ a = transport γ a := rfl

theorem map_eq_transport_map_of_homotopy {f g : C(X, Y)} (F : f.Homotopy g)
    (a : HomotopyGroup N X x₀) : map g a = transport (F.evalAt x₀) (map f a) := by
  induction a using Quotient.inductionOn with
  | h p => exact (transport_mk_eq_of_homotopyAlongPath (GenLoop.HomotopyAlongPath.ofHomotopy F p)).symm

theorem transport_map_map_of_homotopy_id (f : C(X, Y)) (g : C(Y, X))
    (F : (g.comp f).Homotopy (ContinuousMap.id X)) (a : HomotopyGroup N X x₀) :
    transport (F.evalAt x₀) (map g (map f a)) = a :=
  ((congrArg (transport (F.evalAt x₀)) (map_comp g f a)).symm.trans
      (map_eq_transport_map_of_homotopy F a).symm).trans
    (map_id a)

theorem bijective_map_of_homotopyEquiv (e : ContinuousMap.HomotopyEquiv X Y) (x : X) :
    Function.Bijective (map (N := N) (x := x) e.toFun) := by
  obtain ⟨F⟩ := e.left_inv
  obtain ⟨G⟩ := e.right_inv
  have h1 : ∀ a : HomotopyGroup N X x,
      transport (F.evalAt x) (map e.invFun (map e.toFun a)) = a :=
    transport_map_map_of_homotopy_id _ _ F
  have h2 : ∀ b : HomotopyGroup N Y (e.toFun x),
      transport (G.evalAt (e.toFun x)) (map e.toFun (map e.invFun b)) = b :=
    transport_map_map_of_homotopy_id _ _ G
  have T_inj : Function.Injective (transport (N := N) (F.evalAt x)) :=
    (transportEquiv (F.evalAt x)).injective
  have g_inj : Function.Injective (map (N := N) (x := e.toFun x) e.invFun) := fun b b' h => by
    rw [← h2 b, ← h2 b', h]
  constructor
  · intro a a' h
    rw [← h1 a, ← h1 a', h]
  · intro b
    exact ⟨transport (F.evalAt x) (map e.invFun b), g_inj (T_inj (h1 _))⟩

end

end HomotopyGroup

namespace ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy

open ContinuousMap

variable {X : Type u} {Y : Type v} {Z : Type w}
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

def zerothHomotopyMap (f : C(X, Y)) : ZerothHomotopy X → ZerothHomotopy Y :=
  Quotient.map f fun _ _ h => h.elim fun p => ⟨p.map f.continuous⟩

@[simp] lemma zerothHomotopyMap_mk (f : C(X, Y)) (x : X) :
    zerothHomotopyMap f (Quotient.mk (pathSetoid X) x) = Quotient.mk (pathSetoid Y) (f x) := rfl

@[simp] lemma zerothHomotopyMap_id : zerothHomotopyMap (ContinuousMap.id X) = id := by
  funext c; induction c using Quotient.inductionOn; rfl

lemma zerothHomotopyMap_comp (f : C(X, Y)) (g : C(Y, Z)) : zerothHomotopyMap (g.comp f) = zerothHomotopyMap g ∘ zerothHomotopyMap f := by
  funext c; induction c using Quotient.inductionOn; rfl

lemma zerothHomotopyMap_eq_of_homotopic {f g : C(X, Y)} (h : f.Homotopic g) : zerothHomotopyMap f = zerothHomotopyMap g := by
  funext c
  induction c using Quotient.inductionOn with
  | h x => obtain ⟨F⟩ := h; exact Quotient.sound ⟨F.evalAt x⟩

lemma bijective_zerothHomotopyMap_of_homotopyEquiv (e : X ≃ₕ Y) : Function.Bijective (zerothHomotopyMap e.toFun) := by
  have h1 : zerothHomotopyMap e.invFun ∘ zerothHomotopyMap e.toFun = id := by
    rw [← zerothHomotopyMap_comp, zerothHomotopyMap_eq_of_homotopic e.left_inv, zerothHomotopyMap_id]
  have h2 : zerothHomotopyMap e.toFun ∘ zerothHomotopyMap e.invFun = id := by
    rw [← zerothHomotopyMap_comp, zerothHomotopyMap_eq_of_homotopic e.right_inv, zerothHomotopyMap_id]
  exact ⟨Function.LeftInverse.injective (g := zerothHomotopyMap e.invFun) (congrFun h1),
    Function.RightInverse.surjective (g := zerothHomotopyMap e.invFun) (congrFun h2)⟩

def homotopyGroupMap (n : ℕ) (f : C(X, Y)) (x : X) : π_ (n + 1) X x →* π_ (n + 1) Y (f x) :=
  HomotopyGroup.mapHom f

@[simp] lemma homotopyGroupMap_mk (n : ℕ) (f : C(X, Y)) (x : X) (p : Ω^ (Fin (n + 1)) X x) :
    homotopyGroupMap n f x ⟦p⟧ = ⟦GenLoop.map f p⟧ := rfl

lemma homotopyGroupMap_apply (n : ℕ) (f : C(X, Y)) (x : X) (a : π_ (n + 1) X x) :
    homotopyGroupMap n f x a = HomotopyGroup.map f a := rfl

theorem homotopyGroupMap_comp (n : ℕ) (f : C(X, Y)) (g : C(Y, Z)) (x : X) :
    homotopyGroupMap n (g.comp f) x = (homotopyGroupMap n g (f x)).comp (homotopyGroupMap n f x) :=
  MonoidHom.ext fun a => HomotopyGroup.map_comp g f a

def homotopyGroupTransport (n : ℕ) {x x' : X} (γ : Path x x') : π_ (n + 1) X x ≃* π_ (n + 1) X x' :=
  HomotopyGroup.transportMulEquiv γ

lemma homotopyGroupTransport_apply (n : ℕ) {x x' : X} (γ : Path x x') (a : π_ (n + 1) X x) :
    homotopyGroupTransport n γ a = HomotopyGroup.transport γ a := rfl

theorem homotopyGroupMap_eq_of_homotopy (n : ℕ) {f g : C(X, Y)} (H : f.Homotopy g) (x : X) :
    homotopyGroupMap n g x = (homotopyGroupTransport n (H.evalAt x)).toMonoidHom.comp (homotopyGroupMap n f x) :=
  MonoidHom.ext fun a => HomotopyGroup.map_eq_transport_map_of_homotopy H a

def homotopyGroupMulEquivOfHomotopyEquiv (n : ℕ) (e : X ≃ₕ Y) (x : X) :
    π_ (n + 1) X x ≃* π_ (n + 1) Y (e x) :=
  MulEquiv.ofBijective (homotopyGroupMap n e.toFun x) (HomotopyGroup.bijective_map_of_homotopyEquiv e x)

@[simp] lemma homotopyGroupMulEquivOfHomotopyEquiv_apply (n : ℕ) (e : X ≃ₕ Y) (x : X) (a : π_ (n + 1) X x) :
    homotopyGroupMulEquivOfHomotopyEquiv n e x a = homotopyGroupMap n e.toFun x a := rfl

def IsWeakHomotopyEquiv (f : C(X, Y)) : Prop :=
  Function.Bijective (zerothHomotopyMap f) ∧ ∀ (n : ℕ) (x : X), Function.Bijective (homotopyGroupMap n f x)

theorem _root_.ContinuousMap.HomotopyEquiv.isWeakHomotopyEquiv (e : X ≃ₕ Y) : IsWeakHomotopyEquiv e.toFun :=
  ⟨bijective_zerothHomotopyMap_of_homotopyEquiv e,
    fun _ x => HomotopyGroup.bijective_map_of_homotopyEquiv e x⟩

theorem isWeakHomotopyEquiv_id : IsWeakHomotopyEquiv (ContinuousMap.id X) :=
  (HomotopyEquiv.refl X).isWeakHomotopyEquiv

theorem IsWeakHomotopyEquiv.comp {f : C(X, Y)} {g : C(Y, Z)} (hg : IsWeakHomotopyEquiv g) (hf : IsWeakHomotopyEquiv f) :
    IsWeakHomotopyEquiv (g.comp f) :=
  ⟨by rw [zerothHomotopyMap_comp]; exact hg.1.comp hf.1,
    fun n x => by rw [homotopyGroupMap_comp]; exact (hg.2 n (f x)).comp (hf.2 n x)⟩

theorem IsWeakHomotopyEquiv.of_homotopy {f g : C(X, Y)} (H : f.Homotopy g) (hf : IsWeakHomotopyEquiv f) :
    IsWeakHomotopyEquiv g :=
  ⟨zerothHomotopyMap_eq_of_homotopic ⟨H⟩ ▸ hf.1,
    fun n x => by
      rw [homotopyGroupMap_eq_of_homotopy n H x]
      exact (homotopyGroupTransport n (H.evalAt x)).bijective.comp (hf.2 n x)⟩

theorem IsWeakHomotopyEquiv.pathConnectedSpace_congr {f : C(X, Y)} (hf : IsWeakHomotopyEquiv f) :
    PathConnectedSpace X ↔ PathConnectedSpace Y := by
  rw [pathConnectedSpace_iff_zerothHomotopy, pathConnectedSpace_iff_zerothHomotopy]
  have e := Equiv.ofBijective _ hf.1
  exact ⟨fun ⟨h1, h2⟩ => ⟨h1.map e, e.symm.subsingleton⟩,
    fun ⟨h1, h2⟩ => ⟨h1.map e.symm, e.subsingleton⟩⟩

def IsNConnected (X : Type u) [TopologicalSpace X] (k : ℕ) : Prop :=
  PathConnectedSpace X ∧ ∀ n, n < k → ∀ x : X, Subsingleton (π_ (n + 1) X x)

theorem IsNConnected.pathConnectedSpace {k : ℕ} (h : IsNConnected X k) : PathConnectedSpace X := h.1

theorem IsNConnected.subsingleton_homotopyGroup_of_lt {k : ℕ} (h : IsNConnected X k) {n : ℕ} (hn : n < k) (x : X) :
    Subsingleton (π_ (n + 1) X x) := h.2 n hn x

theorem isNConnected_zero_iff : IsNConnected X 0 ↔ PathConnectedSpace X :=
  ⟨fun h => h.1, fun h => ⟨h, fun _ hn => absurd hn (Nat.not_lt_zero _)⟩⟩

def fundamentalGroupEquivQuotient (x : X) : FundamentalGroup X x ≃ Path.Homotopic.Quotient x x where
  toFun := FundamentalGroup.toPath
  invFun := FundamentalGroup.fromPath
  left_inv _ := rfl
  right_inv _ := rfl

theorem subsingleton_homotopyGroup_one_iff (x : X) :
    Subsingleton (π_ 1 X x) ↔ ∀ γ : Path x x, γ.Homotopic (Path.refl x) := by
  rw [(HomotopyGroup.pi1EquivFundamentalGroup.trans (fundamentalGroupEquivQuotient x)).subsingleton_congr]
  constructor
  · intro h γ
    exact Path.Homotopic.Quotient.eq.1 (Subsingleton.elim _ _)
  · intro h
    refine ⟨fun a b => ?_⟩
    induction a using Quotient.inductionOn with
    | h p =>
      induction b using Quotient.inductionOn with
      | h q => exact Quotient.sound ((h p).trans (h q).symm)

theorem isNConnected_one_iff : IsNConnected X 1 ↔ PathConnectedSpace X ∧ SimplyConnectedSpace X := by
  constructor
  · rintro ⟨h0, h1⟩
    refine ⟨h0, simply_connected_iff_loops_nullhomotopic.2 ⟨h0, fun x γ => ?_⟩⟩
    exact (subsingleton_homotopyGroup_one_iff x).1 (h1 0 Nat.zero_lt_one x) γ
  · rintro ⟨h0, h1⟩
    refine ⟨h0, fun n hn x => ?_⟩
    obtain rfl : n = 0 := by omega
    exact (subsingleton_homotopyGroup_one_iff x).2
      fun γ => (simply_connected_iff_loops_nullhomotopic.1 h1).2 x γ

theorem IsWeakHomotopyEquiv.isNConnected_iff {f : C(X, Y)} (hf : IsWeakHomotopyEquiv f) (k : ℕ) :
    IsNConnected X k ↔ IsNConnected Y k := by
  constructor
  · rintro ⟨h0, h1⟩
    have hY := hf.pathConnectedSpace_congr.1 h0
    refine ⟨hY, fun n hn y => ?_⟩
    obtain ⟨x⟩ := h0.nonempty
    have e1 := (homotopyGroupTransport n (PathConnectedSpace.somePath (f x) y)).toEquiv
    have e2 := Equiv.ofBijective _ (hf.2 n x)
    haveI := h1 n hn x
    exact (e2.trans e1).symm.subsingleton
  · rintro ⟨h0, h1⟩
    have hX := hf.pathConnectedSpace_congr.2 h0
    refine ⟨hX, fun n hn x => ?_⟩
    haveI := h1 n hn (f x)
    exact (Equiv.ofBijective _ (hf.2 n x)).subsingleton

end ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy
