import ClassicalDifferentialTopology.ClassicalTopology.HomotopyTheory.HomotopyGroupMap
import Mathlib.Topology.CompactOpen
set_option backward.isDefEq.respectTransparency false

open scoped unitInterval Topology Topology.Homotopy

noncomputable section

universe u v

namespace ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy

open ContinuousMap

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

def RelativePathSpace (X : Type u) [TopologicalSpace X] (A : Set X) (x : X) : Set C(I, X) :=
  {ω | ω 0 ∈ A ∧ ω 1 = x}

namespace RelativePathSpace

variable {A : Set X} {x : X}

@[simp] lemma apply_one (ω : RelativePathSpace X A x) : (ω : C(I, X)) 1 = x := ω.2.2

@[ext] lemma ext {ω ω' : RelativePathSpace X A x} (h : ∀ t, (ω : C(I, X)) t = (ω' : C(I, X)) t) : ω = ω' :=
  Subtype.ext (ContinuousMap.ext h)

def basepoint (hx : x ∈ A) : RelativePathSpace X A x := ⟨ContinuousMap.const I x, hx, rfl⟩

@[simp] lemma basepoint_apply (hx : x ∈ A) (t : I) : ((basepoint hx : RelativePathSpace X A x) : C(I, X)) t = x :=
  rfl

def evalZero : C(RelativePathSpace X A x, A) where
  toFun ω := ⟨(ω : C(I, X)) 0, ω.2.1⟩
  continuous_toFun :=
    ((continuous_eval_const (0 : I)).comp continuous_subtype_val).subtype_mk _

@[simp] lemma evalZero_apply_coe (ω : RelativePathSpace X A x) : (evalZero ω : X) = (ω : C(I, X)) 0 := rfl

lemma continuous_eval_uncurry :
    Continuous (fun p : RelativePathSpace X A x × I => (p.1 : C(I, X)) p.2) :=
  continuous_eval.comp (continuous_subtype_val.prodMap continuous_id)

variable {Z : Type*} [TopologicalSpace Z]

def ofJointlyContinuous (F : C(Z × I, X)) (h0 : ∀ z, F (z, 0) ∈ A) (h1 : ∀ z, F (z, 1) = x) :
    C(Z, RelativePathSpace X A x) where
  toFun z := ⟨F.curry z, h0 z, h1 z⟩
  continuous_toFun := F.curry.continuous.subtype_mk _

@[simp] lemma ofJointlyContinuous_apply_coe (F : C(Z × I, X)) (h0 : ∀ z, F (z, 0) ∈ A) (h1 : ∀ z, F (z, 1) = x)
    (z : Z) (t : I) : ((ofJointlyContinuous F h0 h1 z : RelativePathSpace X A x) : C(I, X)) t = F (z, t) := rfl

def map {B : Set Y} (f : C(X, Y)) (hf : Set.MapsTo f A B) :
    C(RelativePathSpace X A x, RelativePathSpace Y B (f x)) where
  toFun ω := ⟨f.comp ω, hf ω.2.1, by simp⟩
  continuous_toFun := (f.continuous_postcomp.comp continuous_subtype_val).subtype_mk _

@[simp] lemma map_apply_coe {B : Set Y} (f : C(X, Y)) (hf : Set.MapsTo f A B)
    (ω : RelativePathSpace X A x) (t : I) : ((map f hf ω : RelativePathSpace Y B (f x)) : C(I, Y)) t = f (ω.1 t) :=
  rfl

end RelativePathSpace

namespace Cube

variable {n : ℕ}

abbrev init (y : I^(Fin (n + 1))) : I^(Fin n) := Fin.init (α := fun _ => I) y

abbrev snoc (u : I^(Fin n)) (t : I) : I^(Fin (n + 1)) := Fin.snoc (α := fun _ => I) u t

@[simp] lemma init_apply (y : I^(Fin (n + 1))) (i : Fin n) : init y i = y i.castSucc := rfl
@[simp] lemma init_snoc (u : I^(Fin n)) (t : I) : init (snoc u t) = u := Fin.init_snoc _ _
@[simp] lemma snoc_last (u : I^(Fin n)) (t : I) : snoc u t (Fin.last n) = t := Fin.snoc_last _ _
@[simp] lemma snoc_castSucc (u : I^(Fin n)) (t : I) (i : Fin n) : snoc u t i.castSucc = u i :=
  Fin.snoc_castSucc (α := fun _ => I) _ _ _
@[simp] lemma snoc_init_self (y : I^(Fin (n + 1))) : snoc (init y) (y (Fin.last n)) = y :=
  Fin.snoc_init_self _
lemma snoc_update (u : I^(Fin n)) (i : Fin n) (v t : I) :
    snoc (Function.update u i v) t = Function.update (snoc u t) i.castSucc v :=
  Fin.snoc_update (α := fun _ => I) _ _ _ _

lemma continuous_snoc : Continuous fun p : (I^(Fin n)) × I => snoc p.1 p.2 :=
  Continuous.finSnoc (A := fun _ => I) continuous_fst continuous_snd

lemma continuous_init : Continuous fun y : I^(Fin (n + 1)) => init y :=
  continuous_pi fun _ => continuous_apply _

def splitLast (n : ℕ) : (I^(Fin (n + 1))) ≃ₜ (I^(Fin n)) × I where
  toFun y := (init y, y (Fin.last n))
  invFun p := snoc p.1 p.2
  left_inv y := snoc_init_self y
  right_inv _ := Prod.ext (init_snoc _ _) (snoc_last _ _)
  continuous_toFun := continuous_init.prodMk (continuous_apply _)
  continuous_invFun := continuous_snoc

lemma snoc_mem_boundary_of_mem {u : I^(Fin n)} (hu : u ∈ Cube.boundary (Fin n)) (t : I) :
    snoc u t ∈ Cube.boundary (Fin (n + 1)) := by
  obtain ⟨i, hi⟩ := hu
  exact ⟨i.castSucc, by simpa using hi⟩

lemma snoc_zero_mem_boundary (u : I^(Fin n)) : snoc u 0 ∈ Cube.boundary (Fin (n + 1)) :=
  ⟨Fin.last n, Or.inl (by simp)⟩

lemma snoc_one_mem_boundary (u : I^(Fin n)) : snoc u 1 ∈ Cube.boundary (Fin (n + 1)) :=
  ⟨Fin.last n, Or.inr (by simp)⟩

lemma mem_boundary_succ_iff (y : I^(Fin (n + 1))) :
    y ∈ Cube.boundary (Fin (n + 1)) ↔
      (y (Fin.last n) = 0 ∨ y (Fin.last n) = 1) ∨ init y ∈ Cube.boundary (Fin n) := by
  constructor
  · rintro ⟨i, hi⟩
    rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
    · exact Or.inr ⟨j, hi⟩
    · exact Or.inl hi
  · rintro (h | ⟨j, hj⟩)
    · exact ⟨_, h⟩
    · exact ⟨j.castSucc, hj⟩

end Cube

def RelativeGenLoop (n : ℕ) (X : Type u) [TopologicalSpace X] (A : Set X) (x : X) :
    Set C(I^(Fin (n + 1)), X) :=
  {f | (∀ y, y (Fin.last n) = 0 → f y ∈ A) ∧
    (∀ y, (y (Fin.last n) = 1 ∨ Cube.init y ∈ Cube.boundary (Fin n)) → f y = x)}

namespace RelativeGenLoop

variable {n : ℕ} {A : Set X} {x : X}

instance instFunLike : FunLike (RelativeGenLoop n X A x) (I^(Fin (n + 1))) X where
  coe f := f.1
  coe_injective := fun ⟨⟨f, _⟩, _⟩ ⟨⟨g, _⟩, _⟩ _ => by congr

@[ext] lemma ext (f g : RelativeGenLoop n X A x) (H : ∀ y, f y = g y) : f = g :=
  DFunLike.coe_injective (funext H)

@[simp] lemma mk_apply (f : C(I^(Fin (n + 1)), X)) (H) (y : I^(Fin (n + 1))) :
    (⟨f, H⟩ : RelativeGenLoop n X A x) y = f y := rfl

@[simp] lemma coe_coe (f : RelativeGenLoop n X A x) : ⇑(f : C(I^(Fin (n + 1)), X)) = f := rfl

lemma apply_mem_of_eq_zero (f : RelativeGenLoop n X A x) {y : I^(Fin (n + 1))} (hy : y (Fin.last n) = 0) :
    f y ∈ A := f.2.1 y hy

lemma apply_eq_of_eq_one (f : RelativeGenLoop n X A x) {y : I^(Fin (n + 1))} (hy : y (Fin.last n) = 1) :
    f y = x := f.2.2 y (Or.inl hy)

lemma apply_eq_of_init_mem (f : RelativeGenLoop n X A x) {y : I^(Fin (n + 1))}
    (hy : Cube.init y ∈ Cube.boundary (Fin n)) : f y = x := f.2.2 y (Or.inr hy)

@[simp] lemma apply_snoc_one (f : RelativeGenLoop n X A x) (u : I^(Fin n)) : f (Fin.snoc u 1) = x :=
  apply_eq_of_eq_one f (by simp)

lemma apply_snoc_zero_mem (f : RelativeGenLoop n X A x) (u : I^(Fin n)) : f (Fin.snoc u 0) ∈ A :=
  apply_mem_of_eq_zero f (by simp)

lemma apply_snoc_of_mem (f : RelativeGenLoop n X A x) {u : I^(Fin n)} (hu : u ∈ Cube.boundary (Fin n))
    (t : I) : f (Fin.snoc u t) = x :=
  apply_eq_of_init_mem f (by simpa using hu)

lemma apply_mem_of_mem_boundary (hx : x ∈ A) (f : RelativeGenLoop n X A x) {y : I^(Fin (n + 1))}
    (hy : y ∈ Cube.boundary (Fin (n + 1))) : f y ∈ A := by
  rcases (Cube.mem_boundary_succ_iff y).1 hy with (h | h) | h
  · exact apply_mem_of_eq_zero f h
  · rw [apply_eq_of_eq_one f h]; exact hx
  · rw [apply_eq_of_init_mem f h]; exact hx

def const (hx : x ∈ A) : RelativeGenLoop n X A x :=
  ⟨ContinuousMap.const _ x, fun _ _ => hx, fun _ _ => rfl⟩

@[simp] lemma const_apply (hx : x ∈ A) (y : I^(Fin (n + 1))) : (const hx : RelativeGenLoop n X A x) y = x := rfl

def ofGenLoop (hx : x ∈ A) (p : Ω^ (Fin (n + 1)) X x) : RelativeGenLoop n X A x :=
  ⟨p, fun y hy => by change p y ∈ A; rw [GenLoop.boundary p y ⟨_, Or.inl hy⟩]; exact hx,
    fun y hy => GenLoop.boundary p y ((Cube.mem_boundary_succ_iff y).2 (hy.imp Or.inr id))⟩

@[simp] lemma ofGenLoop_apply (hx : x ∈ A) (p : Ω^ (Fin (n + 1)) X x) (y : I^(Fin (n + 1))) :
    ofGenLoop hx p y = p y := rfl

def Homotopic (f g : RelativeGenLoop n X A x) : Prop :=
  (f : C(I^(Fin (n + 1)), X)).HomotopicWith g (· ∈ RelativeGenLoop n X A x)

def map {B : Set Y} (f : RelativeGenLoop n X A x) (g : C(X, Y)) (hg : Set.MapsTo g A B) :
    RelativeGenLoop n Y B (g x) :=
  ⟨g.comp f, fun y hy => hg (apply_mem_of_eq_zero f hy), fun y hy => by
    change g (f y) = g x; rw [show f y = x from f.2.2 y hy]⟩

@[simp] lemma map_apply {B : Set Y} (f : RelativeGenLoop n X A x) (g : C(X, Y))
    (hg : Set.MapsTo g A B) (y : I^(Fin (n + 1))) : map f g hg y = g (f y) := rfl

def curry (hx : x ∈ A) (f : RelativeGenLoop n X A x) :
    Ω^ (Fin n) (RelativePathSpace X A x) (RelativePathSpace.basepoint hx) :=
  ⟨RelativePathSpace.ofJointlyContinuous ((f : C(I^(Fin (n + 1)), X)).comp ⟨_, Cube.continuous_snoc⟩)
      (fun u => apply_snoc_zero_mem f u) (fun u => apply_snoc_one f u),
    fun u hu => RelativePathSpace.ext fun t => by simpa using apply_snoc_of_mem f hu t⟩

@[simp] lemma curry_apply_coe (hx : x ∈ A) (f : RelativeGenLoop n X A x) (u : I^(Fin n)) (t : I) :
    ((curry hx f u : RelativePathSpace X A x) : C(I, X)) t = f (Cube.snoc u t) := rfl

def uncurry {hx : x ∈ A} (g : Ω^ (Fin n) (RelativePathSpace X A x) (RelativePathSpace.basepoint hx)) :
    RelativeGenLoop n X A x :=
  ⟨⟨fun y => ((g (Cube.init y) : RelativePathSpace X A x) : C(I, X)) (y (Fin.last n)),
      RelativePathSpace.continuous_eval_uncurry.comp
        ((g.1.continuous.comp (Cube.splitLast n).continuous.fst).prodMk
          (Cube.splitLast n).continuous.snd)⟩,
    fun y hy => by simp only [ContinuousMap.coe_mk, hy]; exact (g (Cube.init y)).2.1,
    fun y hy => by
      rcases hy with hy | hy
      · simp only [ContinuousMap.coe_mk, hy]; exact (g (Cube.init y)).2.2
      · simp only [ContinuousMap.coe_mk, GenLoop.boundary g _ hy, RelativePathSpace.basepoint_apply]⟩

@[simp] lemma uncurry_apply {hx : x ∈ A} (g : Ω^ (Fin n) (RelativePathSpace X A x) (RelativePathSpace.basepoint hx))
    (y : I^(Fin (n + 1))) :
    uncurry g y = ((g (Cube.init y) : RelativePathSpace X A x) : C(I, X)) (y (Fin.last n)) := rfl

@[simp] lemma uncurry_curry (hx : x ∈ A) (f : RelativeGenLoop n X A x) : uncurry (curry hx f) = f := by
  ext y; simp

@[simp] lemma curry_uncurry {hx : x ∈ A}
    (g : Ω^ (Fin n) (RelativePathSpace X A x) (RelativePathSpace.basepoint hx)) : curry hx (uncurry g) = g := by
  ext u : 1
  exact RelativePathSpace.ext fun t => by simp

theorem homotopic_curry (hx : x ∈ A) {f g : RelativeGenLoop n X A x} (h : Homotopic f g) :
    GenLoop.Homotopic (curry hx f) (curry hx g) := by
  obtain ⟨H⟩ := h
  have hH : ∀ s, (⟨fun y => H (s, y), H.continuous.comp (by fun_prop)⟩ :
      C(I^(Fin (n + 1)), X)) ∈ RelativeGenLoop n X A x := H.prop
  let T : C(I × (I^(Fin n)), RelativePathSpace X A x) := RelativePathSpace.ofJointlyContinuous
      ⟨fun p : (I × (I^(Fin n))) × I => H (p.1.1, Cube.snoc p.1.2 p.2),
        H.continuous.comp (continuous_fst.fst.prodMk
          (Cube.continuous_snoc.comp (continuous_fst.snd.prodMk continuous_snd)))⟩
      (fun z => (hH z.1).1 _ (by simp))
      (fun z => (hH z.1).2 _ (Or.inl (by simp)))
  refine ⟨{ toContinuousMap := T,
            map_zero_left := fun u => RelativePathSpace.ext fun t => by simp [T],
            map_one_left := fun u => RelativePathSpace.ext fun t => by simp [T],
            prop' := fun s u hu => ?_ }⟩
  change T (s, u) = curry hx f u
  refine RelativePathSpace.ext fun t => ?_
  simp only [ContinuousMap.coe_mk, curry_apply_coe, apply_snoc_of_mem f hu]
  exact (hH s).2 _ (Or.inr (by simpa using hu))

theorem homotopic_of_curry (hx : x ∈ A) {f g : RelativeGenLoop n X A x}
    (h : GenLoop.Homotopic (curry hx f) (curry hx g)) : Homotopic f g := by
  obtain ⟨K⟩ := h
  refine ⟨{ toFun := fun z => ((K (z.1, Cube.init z.2) : RelativePathSpace X A x) : C(I, X)) (z.2 (Fin.last n)),
            continuous_toFun := RelativePathSpace.continuous_eval_uncurry.comp
              ((K.continuous.comp (continuous_fst.prodMk
                ((Cube.splitLast n).continuous.fst.comp continuous_snd))).prodMk
                ((Cube.splitLast n).continuous.snd.comp continuous_snd)),
            map_zero_left := fun y => by simp,
            map_one_left := fun y => by simp,
            prop' := fun s => ⟨fun y hy => ?_, fun y hy => ?_⟩ }⟩
  · simp only [ContinuousMap.coe_mk, hy]
    exact (K (s, Cube.init y)).2.1
  · rcases hy with hy | hy
    · simp only [ContinuousMap.coe_mk, hy]
      exact (K (s, Cube.init y)).2.2
    · simp only [ContinuousMap.coe_mk]
      have : K (s, Cube.init y) = curry hx f (Cube.init y) := K.eq_fst s hy
      rw [this, curry_apply_coe, apply_snoc_of_mem f hy]

theorem homotopic_iff_curry (hx : x ∈ A) {f g : RelativeGenLoop n X A x} :
    Homotopic f g ↔ GenLoop.Homotopic (curry hx f) (curry hx g) :=
  ⟨homotopic_curry hx, homotopic_of_curry hx⟩

namespace Homotopic

@[trans] theorem homotopic_trans {f g h : RelativeGenLoop n X A x} (h₁ : Homotopic f g) (h₂ : Homotopic g h) :
    Homotopic f h :=
  ContinuousMap.HomotopicWith.trans h₁ h₂

end Homotopic

def transAt (hx : x ∈ A) (i : Fin n) (g f : RelativeGenLoop n X A x) : RelativeGenLoop n X A x :=
  uncurry (GenLoop.transAt i (curry hx g) (curry hx f))

lemma transAt_apply (hx : x ∈ A) (i : Fin n) (g f : RelativeGenLoop n X A x) (y : I^(Fin (n + 1))) :
    transAt hx i g f y =
      if (y i.castSucc : ℝ) ≤ 1 / 2 then
        g (Function.update y i.castSucc (Set.projIcc 0 1 zero_le_one (2 * y i.castSucc)))
      else f (Function.update y i.castSucc (Set.projIcc 0 1 zero_le_one (2 * y i.castSucc - 1))) := by
  simp only [transAt, uncurry_apply, GenLoop.transAt_apply]
  simp only [Cube.init_apply]
  split_ifs <;> simp only [curry_apply_coe, Cube.snoc_update, Cube.snoc_init_self]

end RelativeGenLoop

abbrev RelativeHomotopyGroup (n : ℕ) (X : Type u) [TopologicalSpace X] (A : Set X) (x : X) (hx : x ∈ A) :
    Type u :=
  HomotopyGroup (Fin n) (RelativePathSpace X A x) (RelativePathSpace.basepoint hx)

namespace RelativeHomotopyGroup

variable {n : ℕ} {A : Set X} {x : X} {hx : x ∈ A}

def mk (f : RelativeGenLoop n X A x) : RelativeHomotopyGroup n X A x hx := ⟦RelativeGenLoop.curry hx f⟧

lemma mk_surjective : Function.Surjective (mk : RelativeGenLoop n X A x → RelativeHomotopyGroup n X A x hx) := by
  intro a
  induction a using Quotient.inductionOn with
  | h g => exact ⟨RelativeGenLoop.uncurry g, congrArg _ (RelativeGenLoop.curry_uncurry g)⟩

theorem mk_eq_mk_iff {f g : RelativeGenLoop n X A x} :
    (mk f : RelativeHomotopyGroup n X A x hx) = mk g ↔ RelativeGenLoop.Homotopic f g := by
  rw [RelativeGenLoop.homotopic_iff_curry hx]
  exact Quotient.eq

theorem sound {f g : RelativeGenLoop n X A x} (h : RelativeGenLoop.Homotopic f g) :
    (mk f : RelativeHomotopyGroup n X A x hx) = mk g :=
  mk_eq_mk_iff.2 h

@[elab_as_elim]
theorem induction_on {motive : RelativeHomotopyGroup n X A x hx → Prop} (a : RelativeHomotopyGroup n X A x hx)
    (h : ∀ f : RelativeGenLoop n X A x, motive (mk f)) : motive a := by
  obtain ⟨f, rfl⟩ := mk_surjective a; exact h f

lemma mk_uncurry (g : Ω^ (Fin n) (RelativePathSpace X A x) (RelativePathSpace.basepoint hx)) :
    (mk (RelativeGenLoop.uncurry g) : RelativeHomotopyGroup n X A x hx) = ⟦g⟧ :=
  congrArg _ (RelativeGenLoop.curry_uncurry g)

lemma _root_.ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy.RelativeGenLoop.curry_const :
    RelativeGenLoop.curry hx (RelativeGenLoop.const hx) = (GenLoop.const : Ω^ (Fin n) _ _) :=
  GenLoop.ext _ _ fun u => RelativePathSpace.ext fun t => rfl

lemma mk_const : (mk (RelativeGenLoop.const hx) : RelativeHomotopyGroup n X A x hx) = ⟦GenLoop.const⟧ :=
  congrArg _ RelativeGenLoop.curry_const

lemma one_def : (1 : RelativeHomotopyGroup (n + 1) X A x hx) = mk (RelativeGenLoop.const hx) := by
  rw [mk_const]; exact HomotopyGroup.one_def

theorem mk_mul (i : Fin (n + 1)) (f g : RelativeGenLoop (n + 1) X A x) :
    (mk f * mk g : RelativeHomotopyGroup (n + 1) X A x hx) = mk (RelativeGenLoop.transAt hx i g f) := by
  have h := HomotopyGroup.mul_spec (x := RelativePathSpace.basepoint hx) (i := i)
    (p := RelativeGenLoop.curry hx f) (q := RelativeGenLoop.curry hx g)
  dsimp only at h
  rw [mk, mk, h, RelativeGenLoop.transAt, mk_uncurry]

end RelativeHomotopyGroup

def subsetInclusion (A : Set X) : C(A, X) := ⟨Subtype.val, continuous_subtype_val⟩

@[simp] lemma subsetInclusion_apply (A : Set X) (a : A) : subsetInclusion A a = (a : X) := rfl

namespace RelativeGenLoop

variable {n : ℕ} {A : Set X} {x : X}

def restrictBottom (hx : x ∈ A) (f : RelativeGenLoop n X A x) : Ω^ (Fin n) A ⟨x, hx⟩ :=
  ⟨⟨fun u => ⟨f (Cube.snoc u 0), apply_snoc_zero_mem f u⟩,
      ((f : C(I^(Fin (n + 1)), X)).continuous.comp
        (Cube.continuous_snoc.comp (continuous_id.prodMk continuous_const))).subtype_mk _⟩,
    fun _ hu => Subtype.ext (apply_snoc_of_mem f hu 0)⟩

@[simp] lemma restrictBottom_apply_coe (hx : x ∈ A) (f : RelativeGenLoop n X A x) (u : I^(Fin n)) :
    (restrictBottom hx f u : X) = f (Cube.snoc u 0) := rfl

lemma map_evalZero_curry (hx : x ∈ A) (f : RelativeGenLoop n X A x) :
    GenLoop.map RelativePathSpace.evalZero (curry hx f) = restrictBottom hx f :=
  GenLoop.ext _ _ fun _ => Subtype.ext rfl

theorem homotopic_ofGenLoop (hx : x ∈ A) {p q : Ω^ (Fin (n + 1)) X x} (h : GenLoop.Homotopic p q) :
    Homotopic (ofGenLoop hx p) (ofGenLoop hx q) := by
  obtain ⟨H⟩ := h
  refine ⟨{ toHomotopy := H.toHomotopy, prop' := fun s => ⟨fun y hy => ?_, fun y hy => ?_⟩ }⟩
  · change H (s, y) ∈ A
    rw [H.eq_fst s (show y ∈ Cube.boundary (Fin (n + 1)) from ⟨_, Or.inl hy⟩), GenLoop.coe_coe,
      GenLoop.boundary p y ⟨_, Or.inl hy⟩]
    exact hx
  · change H (s, y) = x
    have hy' : y ∈ Cube.boundary (Fin (n + 1)) := (Cube.mem_boundary_succ_iff y).2 (hy.imp Or.inr id)
    rw [H.eq_fst s hy', GenLoop.coe_coe, GenLoop.boundary p y hy']

lemma ofGenLoop_transAt (hx : x ∈ A) (i : Fin n) (q p : Ω^ (Fin (n + 1)) X x) :
    ofGenLoop hx (GenLoop.transAt i.castSucc q p) = transAt hx i (ofGenLoop hx q) (ofGenLoop hx p) := by
  ext y
  rw [ofGenLoop_apply, GenLoop.transAt_apply, transAt_apply]
  rfl

end RelativeGenLoop

namespace RelativeHomotopyGroup

variable {n : ℕ} {A : Set X} {x : X} {hx : x ∈ A}

def boundaryMap : RelativeHomotopyGroup n X A x hx → HomotopyGroup (Fin n) A ⟨x, hx⟩ :=
  HomotopyGroup.map RelativePathSpace.evalZero

lemma boundaryMap_mk (f : RelativeGenLoop n X A x) :
    boundaryMap (mk f : RelativeHomotopyGroup n X A x hx) = ⟦RelativeGenLoop.restrictBottom hx f⟧ := by
  change HomotopyGroup.map RelativePathSpace.evalZero ⟦_⟧ = _
  rw [HomotopyGroup.map_mk, RelativeGenLoop.map_evalZero_curry]
  rfl

def boundaryHom : RelativeHomotopyGroup (n + 1) X A x hx →* HomotopyGroup (Fin (n + 1)) A ⟨x, hx⟩ :=
  HomotopyGroup.mapHom RelativePathSpace.evalZero

@[simp] lemma boundaryHom_apply (a : RelativeHomotopyGroup (n + 1) X A x hx) : boundaryHom a = boundaryMap a := rfl

def absoluteToRelative (hx : x ∈ A) : HomotopyGroup (Fin (n + 1)) X x → RelativeHomotopyGroup n X A x hx :=
  Quotient.lift (fun p => mk (RelativeGenLoop.ofGenLoop hx p)) fun _ _ h =>
    sound (RelativeGenLoop.homotopic_ofGenLoop hx h)

@[simp] lemma absoluteToRelative_mk (p : Ω^ (Fin (n + 1)) X x) :
    absoluteToRelative hx (⟦p⟧ : HomotopyGroup (Fin (n + 1)) X x) = mk (RelativeGenLoop.ofGenLoop hx p) := rfl

def absoluteToRelativeHom (hx : x ∈ A) : HomotopyGroup (Fin (n + 2)) X x →* RelativeHomotopyGroup (n + 1) X A x hx where
  toFun := absoluteToRelative hx
  map_one' := by
    rw [HomotopyGroup.one_def, absoluteToRelative_mk, one_def]
    exact congrArg mk (RelativeGenLoop.ext _ _ fun _ => rfl)
  map_mul' a b := by
    induction a, b using Quotient.inductionOn₂ with
    | h p q =>
      have h := HomotopyGroup.mul_spec (x := x) (i := (0 : Fin (n + 1)).castSucc) (p := p) (q := q)
      dsimp only at h
      rw [h, absoluteToRelative_mk, absoluteToRelative_mk, absoluteToRelative_mk, mk_mul 0, RelativeGenLoop.ofGenLoop_transAt]

@[simp] lemma absoluteToRelativeHom_apply (a : HomotopyGroup (Fin (n + 2)) X x) : absoluteToRelativeHom hx a = absoluteToRelative hx a := rfl

abbrev inclusionMap (hx : x ∈ A) : HomotopyGroup (Fin n) A ⟨x, hx⟩ → HomotopyGroup (Fin n) X x :=
  HomotopyGroup.map (subsetInclusion A)

abbrev inclusionHom (hx : x ∈ A) : HomotopyGroup (Fin (n + 1)) A ⟨x, hx⟩ →* HomotopyGroup (Fin (n + 1)) X x :=
  HomotopyGroup.mapHom (subsetInclusion A)

variable {B : Set Y}

def map (f : C(X, Y)) (hf : Set.MapsTo f A B) :
    RelativeHomotopyGroup n X A x hx → RelativeHomotopyGroup n Y B (f x) (hf hx) :=
  HomotopyGroup.map (RelativePathSpace.map f hf)

lemma map_mk (f : C(X, Y)) (hf : Set.MapsTo f A B) (g : RelativeGenLoop n X A x) :
    map f hf (mk g : RelativeHomotopyGroup n X A x hx) = mk (RelativeGenLoop.map g f hf) := by
  change HomotopyGroup.map _ ⟦_⟧ = ⟦_⟧
  rw [HomotopyGroup.map_mk]
  exact congrArg _ (GenLoop.ext _ _ fun u => RelativePathSpace.ext fun t => rfl)

def mapHom (f : C(X, Y)) (hf : Set.MapsTo f A B) :
    RelativeHomotopyGroup (n + 1) X A x hx →* RelativeHomotopyGroup (n + 1) Y B (f x) (hf hx) :=
  HomotopyGroup.mapHom (RelativePathSpace.map f hf)

@[simp] lemma mapHom_apply (f : C(X, Y)) (hf : Set.MapsTo f A B) (a : RelativeHomotopyGroup (n + 1) X A x hx) :
    mapHom f hf a = map f hf a := rfl

lemma map_id (a : RelativeHomotopyGroup n X A x hx) :
    map (ContinuousMap.id X) (Set.mapsTo_id A) a = a := by
  induction a using induction_on with
  | h g => erw [map_mk]; exact congrArg mk (RelativeGenLoop.ext _ _ fun _ => rfl)

lemma map_comp {Z : Type*} [TopologicalSpace Z] {C : Set Z} (g : C(Y, Z)) (hg : Set.MapsTo g B C)
    (f : C(X, Y)) (hf : Set.MapsTo f A B) (a : RelativeHomotopyGroup n X A x hx) :
    map (g.comp f) (hg.comp hf) a = map g hg (map f hf a) := by
  induction a using induction_on with
  | h φ => simp only [map_mk]; exact congrArg mk (RelativeGenLoop.ext _ _ fun _ => rfl)

def restrictPair (f : C(X, Y)) (hf : Set.MapsTo f A B) : C(A, B) :=
  ⟨hf.restrict f A B, (f.continuous.comp continuous_subtype_val).subtype_mk _⟩

@[simp] lemma restrictPair_apply_coe (f : C(X, Y)) (hf : Set.MapsTo f A B) (a : A) :
    (restrictPair f hf a : Y) = f a := rfl

lemma boundaryMap_map (f : C(X, Y)) (hf : Set.MapsTo f A B) (a : RelativeHomotopyGroup n X A x hx) :
    boundaryMap (map f hf a) = HomotopyGroup.map (restrictPair f hf) (boundaryMap a) := by
  induction a using induction_on with
  | h φ =>
    rw [map_mk, boundaryMap_mk, boundaryMap_mk, HomotopyGroup.map_mk]
    exact congrArg _ (GenLoop.ext _ _ fun u => Subtype.ext rfl)

lemma absoluteToRelative_map (f : C(X, Y)) (hf : Set.MapsTo f A B) (a : HomotopyGroup (Fin (n + 1)) X x) :
    absoluteToRelative (hf hx) (HomotopyGroup.map f a) = map f hf (absoluteToRelative hx a) := by
  induction a using Quotient.inductionOn with
  | h p => rw [HomotopyGroup.map_mk, absoluteToRelative_mk, absoluteToRelative_mk, map_mk]; exact congrArg mk (RelativeGenLoop.ext _ _ fun _ => rfl)

lemma inclusionMap_map (f : C(X, Y)) (hf : Set.MapsTo f A B) (c : HomotopyGroup (Fin n) A ⟨x, hx⟩) :
    inclusionMap (hf hx) (HomotopyGroup.map (restrictPair f hf) c) = HomotopyGroup.map f (inclusionMap hx c) := by
  induction c using Quotient.inductionOn with
  | h p => simp only [inclusionMap, HomotopyGroup.map_mk]; exact congrArg _ (GenLoop.ext _ _ fun _ => rfl)

lemma mk_heq_mk {y y' : X} (e : y = y') {hy : y ∈ A} {hy' : y' ∈ A} (φ : RelativeGenLoop n X A y)
    (ψ : RelativeGenLoop n X A y')
    (h : (φ : C(I^(Fin (n + 1)), X)).HomotopicWith ψ (· ∈ RelativeGenLoop n X A y)) :
    HEq (mk φ : RelativeHomotopyGroup n X A y hy) (mk ψ : RelativeHomotopyGroup n X A y' hy') := by
  subst e
  exact heq_of_eq (sound h)

theorem map_heq_map_of_homotopy {f g : C(X, Y)} (hf : Set.MapsTo f A B) (hg : Set.MapsTo g A B)
    (F : f.Homotopy g) (hF : ∀ s, Set.MapsTo (fun x' => F (s, x')) A B) (hFx : ∀ s, F (s, x) = f x)
    (a : RelativeHomotopyGroup n X A x hx) : HEq (map f hf a) (map g hg a) := by
  induction a using induction_on with
  | h φ =>
    rw [map_mk, map_mk]
    have K : (RelativeGenLoop.map φ f hf : C(I^(Fin (n + 1)), Y)).HomotopyWith (RelativeGenLoop.map φ g hg)
        (· ∈ RelativeGenLoop n Y B (f x)) :=
      { toHomotopy := F.compContinuousMap _
        prop' := fun s => ⟨fun y hy => hF s (RelativeGenLoop.apply_mem_of_eq_zero φ hy), fun y hy => by
          change F (s, φ y) = f x
          rw [show φ y = x from φ.2.2 y hy, hFx]⟩ }
    exact mk_heq_mk (by simpa using (hFx 1).symm) _ _ ⟨K⟩

end RelativeHomotopyGroup

section

variable {n : ℕ} {A : Set X} {x : X}

def _root_.GenLoop.homotopyRelOfFun {N : Type*} {Y : Type v} [TopologicalSpace Y] {y : Y}
    {p q : Ω^ N Y y} (H : C(I × (I^N), Y)) (hp : ∀ u, H (0, u) = p u) (hq : ∀ u, H (1, u) = q u)
    (hb : ∀ s, ∀ u ∈ Cube.boundary N, H (s, u) = y) :
    (p : C(I^N, Y)).HomotopyRel q (Cube.boundary N) where
  toContinuousMap := H
  map_zero_left := hp
  map_one_left := hq
  prop' s u hu := by change H (s, u) = p u; rw [hb s u hu, GenLoop.boundary p u hu]

namespace RelativePathSpace

def genLoopOfFun (hx : x ∈ A) (g : C((I^(Fin n)) × I, X)) (h0 : ∀ u, g (u, 0) ∈ A)
    (h1 : ∀ u, g (u, 1) = x) (hb : ∀ u ∈ Cube.boundary (Fin n), ∀ t, g (u, t) = x) :
    Ω^ (Fin n) (RelativePathSpace X A x) (basepoint hx) :=
  ⟨ofJointlyContinuous g h0 h1, fun u hu => RelativePathSpace.ext fun t => by simpa using hb u hu t⟩

@[simp] lemma genLoopOfFun_apply_coe (hx : x ∈ A) (g : C((I^(Fin n)) × I, X)) (h0 : ∀ u, g (u, 0) ∈ A)
    (h1 : ∀ u, g (u, 1) = x) (hb : ∀ u ∈ Cube.boundary (Fin n), ∀ t, g (u, t) = x) (u : I^(Fin n))
    (t : I) : ((genLoopOfFun hx g h0 h1 hb u : RelativePathSpace X A x) : C(I, X)) t = g (u, t) := rfl

def homotopyOfFun {hx : x ∈ A} {p q : Ω^ (Fin n) (RelativePathSpace X A x) (basepoint hx)}
    (H : C((I × (I^(Fin n))) × I, X)) (h0 : ∀ z, H (z, 0) ∈ A) (h1 : ∀ z, H (z, 1) = x)
    (hp : ∀ u t, H ((0, u), t) = (p u : C(I, X)) t) (hq : ∀ u t, H ((1, u), t) = (q u : C(I, X)) t)
    (hb : ∀ s, ∀ u ∈ Cube.boundary (Fin n), ∀ t, H ((s, u), t) = x) :
    (p : C(I^(Fin n), RelativePathSpace X A x)).HomotopyRel q (Cube.boundary (Fin n)) where
  toContinuousMap := ofJointlyContinuous H h0 h1
  map_zero_left u := RelativePathSpace.ext fun t => hp u t
  map_one_left u := RelativePathSpace.ext fun t => hq u t
  prop' s u hu := by
    change ofJointlyContinuous H h0 h1 (s, u) = p u
    exact RelativePathSpace.ext fun t => by
      rw [ofJointlyContinuous_apply_coe, hb s u hu t, GenLoop.boundary p u hu, basepoint_apply]

theorem homotopic_of_continuousMap {hx : x ∈ A} {p q : Ω^ (Fin n) (RelativePathSpace X A x) (basepoint hx)}
    (H : C((I × (I^(Fin n))) × I, X)) (h0 : ∀ z, H (z, 0) ∈ A) (h1 : ∀ z, H (z, 1) = x)
    (hp : ∀ u t, H ((0, u), t) = (p u : C(I, X)) t) (hq : ∀ u t, H ((1, u), t) = (q u : C(I, X)) t)
    (hb : ∀ s, ∀ u ∈ Cube.boundary (Fin n), ∀ t, H ((s, u), t) = x) : GenLoop.Homotopic p q :=
  ⟨homotopyOfFun H h0 h1 hp hq hb⟩

end RelativePathSpace

def mulUnitInterval (a b : I) : I := ⟨a * b, unitInterval.mul_mem a.2 b.2⟩

@[simp] lemma coe_mulUnitInterval (a b : I) : ((mulUnitInterval a b : I) : ℝ) = a * b := rfl
@[simp] lemma mulUnitInterval_zero (a : I) : mulUnitInterval a 0 = 0 := Subtype.ext (mul_zero _)
@[simp] lemma zero_mulUnitInterval (a : I) : mulUnitInterval 0 a = 0 := Subtype.ext (zero_mul _)
@[simp] lemma mulUnitInterval_one (a : I) : mulUnitInterval a 1 = a := Subtype.ext (mul_one _)
@[simp] lemma one_mulUnitInterval (a : I) : mulUnitInterval 1 a = a := Subtype.ext (one_mul _)
lemma continuous_mulUnitInterval : Continuous fun p : I × I => mulUnitInterval p.1 p.2 :=
  (continuous_subtype_val.fst'.mul continuous_subtype_val.snd').subtype_mk _

abbrev projUnitInterval (r : ℝ) : I := Set.projIcc 0 1 zero_le_one r

@[simp] lemma projUnitInterval_coe (t : I) : projUnitInterval (t : ℝ) = t := Set.projIcc_val zero_le_one t
@[simp] lemma projUnitInterval_zero : projUnitInterval 0 = 0 := Set.projIcc_left zero_le_one
@[simp] lemma projUnitInterval_one : projUnitInterval 1 = 1 := Set.projIcc_right zero_le_one
lemma projUnitInterval_of_le_zero {r : ℝ} (h : r ≤ 0) : projUnitInterval r = 0 := Set.projIcc_of_le_left zero_le_one h
lemma projUnitInterval_of_one_le {r : ℝ} (h : 1 ≤ r) : projUnitInterval r = 1 := Set.projIcc_of_right_le zero_le_one h
lemma continuous_projUnitInterval : Continuous projUnitInterval := continuous_projIcc

end

namespace RelativeHomotopyGroup

variable {n : ℕ} {A : Set X} {x : X} {hx : x ∈ A}

theorem mk_eq_of_forall_mem (g : RelativeGenLoop n X A x) (hg : ∀ y, g y ∈ A) :
    (mk g : RelativeHomotopyGroup n X A x hx) = ⟦GenLoop.const⟧ := by
  apply Quotient.sound
  refine RelativePathSpace.homotopic_of_continuousMap
    ⟨fun z => g (Cube.snoc z.1.2 (projUnitInterval ((z.1.1 : ℝ) + z.2 - z.1.1 * z.2))),
      (g : C(I^(Fin (n + 1)), X)).continuous.comp (Cube.continuous_snoc.comp
        (continuous_fst.snd.prodMk (continuous_projUnitInterval.comp (by fun_prop))))⟩
    (fun z => hg _) (fun z => ?_) (fun u t => ?_) (fun u t => ?_) (fun s u hu t => ?_)
  · simp only [ContinuousMap.coe_mk, Set.Icc.coe_one]
    rw [show (z.1.1 : ℝ) + 1 - z.1.1 * 1 = 1 by ring, projUnitInterval_one]; exact RelativeGenLoop.apply_snoc_one g _
  · simp only [ContinuousMap.coe_mk, Set.Icc.coe_zero, zero_add, zero_mul, sub_zero, projUnitInterval_coe]; rfl
  · simp only [ContinuousMap.coe_mk, Set.Icc.coe_one, one_mul, add_sub_cancel_right, projUnitInterval_one,
      RelativeGenLoop.apply_snoc_one, GenLoop.const_apply, RelativePathSpace.basepoint_apply]
  · exact RelativeGenLoop.apply_snoc_of_mem g hu _

theorem mk_eq_of_homotopic_of_forall_mem (f g : RelativeGenLoop n X A x) (h : RelativeGenLoop.Homotopic f g)
    (hg : ∀ y, g y ∈ A) : (mk f : RelativeHomotopyGroup n X A x hx) = ⟦GenLoop.const⟧ :=
  (sound h).trans (mk_eq_of_forall_mem g hg)

theorem mk_eq_of_homotopicRel_of_forall_mem (f : RelativeGenLoop n X A x) (g : C(I^(Fin (n + 1)), X))
    (hg : ∀ y, g y ∈ A)
    (h : (f : C(I^(Fin (n + 1)), X)).HomotopicRel g (Cube.boundary (Fin (n + 1)))) :
    (mk f : RelativeHomotopyGroup n X A x hx) = ⟦GenLoop.const⟧ := by
  obtain ⟨H⟩ := h
  have hgJ : ∀ y, (y (Fin.last n) = 1 ∨ Cube.init y ∈ Cube.boundary (Fin n)) → g y = x := by
    intro y hy
    have hy' : y ∈ Cube.boundary (Fin (n + 1)) := (Cube.mem_boundary_succ_iff y).2 (hy.imp Or.inr id)
    rw [← H.eq_snd 0 hy', H.eq_fst 0 hy']; exact f.2.2 y hy
  let g' : RelativeGenLoop n X A x := ⟨g, fun y _ => hg y, hgJ⟩
  have hfg : RelativeGenLoop.Homotopic f g' :=
    ⟨{ toHomotopy := H.toHomotopy
       prop' := fun s => ⟨fun y hy => by
          change H (s, y) ∈ A
          rw [H.eq_fst s ⟨_, Or.inl hy⟩]; exact RelativeGenLoop.apply_mem_of_eq_zero f hy,
        fun y hy => by
          change H (s, y) = x
          rw [H.eq_fst s ((Cube.mem_boundary_succ_iff y).2 (hy.imp Or.inr id))]
          exact f.2.2 y hy⟩ }⟩
  exact mk_eq_of_homotopic_of_forall_mem f g' hfg hg

theorem boundaryMap_absoluteToRelative (a : HomotopyGroup (Fin (n + 1)) X x) :
    boundaryMap (absoluteToRelative hx a) = (⟦GenLoop.const⟧ : HomotopyGroup (Fin n) A ⟨x, hx⟩) := by
  induction a using Quotient.inductionOn with
  | h p =>
    rw [absoluteToRelative_mk, boundaryMap_mk]
    exact congrArg _ (GenLoop.ext _ _ fun u =>
      Subtype.ext (GenLoop.boundary p _ (Cube.snoc_zero_mem_boundary u)))

theorem absoluteToRelative_inclusionMap (c : HomotopyGroup (Fin (n + 1)) A ⟨x, hx⟩) :
    absoluteToRelative hx (inclusionMap hx c) = (⟦GenLoop.const⟧ : RelativeHomotopyGroup n X A x hx) := by
  induction c using Quotient.inductionOn with
  | h p => exact mk_eq_of_forall_mem _ fun y => (p y).2

theorem inclusionMap_boundaryMap (b : RelativeHomotopyGroup n X A x hx) :
    inclusionMap hx (boundaryMap b) = (⟦GenLoop.const⟧ : HomotopyGroup (Fin n) X x) := by
  induction b using induction_on with
  | h g =>
    rw [boundaryMap_mk]
    change (⟦GenLoop.map (subsetInclusion A) (RelativeGenLoop.restrictBottom hx g)⟧ : HomotopyGroup (Fin n) X x) = _
    refine Quotient.sound ⟨GenLoop.homotopyRelOfFun
      ⟨fun z => g (Cube.snoc z.2 z.1), (g : C(I^(Fin (n + 1)), X)).continuous.comp
        (Cube.continuous_snoc.comp (continuous_snd.prodMk continuous_fst))⟩
      (fun u => rfl) (fun u => RelativeGenLoop.apply_snoc_one g u)
      (fun s u hu => RelativeGenLoop.apply_snoc_of_mem g hu s)⟩

theorem exists_boundaryMap_eq (c : HomotopyGroup (Fin n) A ⟨x, hx⟩)
    (hc : inclusionMap hx c = (⟦GenLoop.const⟧ : HomotopyGroup (Fin n) X x)) :
    ∃ b : RelativeHomotopyGroup n X A x hx, boundaryMap b = c := by
  induction c using Quotient.inductionOn with
  | h p =>
    have hc' : (⟦GenLoop.map (subsetInclusion A) p⟧ : HomotopyGroup (Fin n) X x) = ⟦GenLoop.const⟧ := hc
    obtain ⟨H⟩ := Quotient.exact hc'
    refine ⟨⟦RelativePathSpace.genLoopOfFun hx ⟨fun z => H (z.2, z.1), H.continuous.comp
        (continuous_snd.prodMk continuous_fst)⟩ (fun u => ?_) (fun u => ?_) (fun u hu t => ?_)⟧, ?_⟩
    · simp only [ContinuousMap.coe_mk, H.apply_zero]; exact (p u).2
    · simp only [ContinuousMap.coe_mk, H.apply_one]; rfl
    · simp only [ContinuousMap.coe_mk]
      rw [H.eq_fst t hu, GenLoop.coe_coe, GenLoop.boundary _ u hu]; rfl
    · change HomotopyGroup.map _ ⟦_⟧ = _
      rw [HomotopyGroup.map_mk]
      exact congrArg _ (GenLoop.ext _ _ fun u => Subtype.ext ((H.apply_zero u).trans rfl))

end RelativeHomotopyGroup

namespace RelativeHomotopyGroup

variable {n : ℕ} {A : Set X} {x : X} {hx : x ∈ A}

theorem exists_absoluteToRelative_eq (b : RelativeHomotopyGroup n X A x hx)
    (hb : boundaryMap b = (⟦GenLoop.const⟧ : HomotopyGroup (Fin n) A ⟨x, hx⟩)) :
    ∃ a : HomotopyGroup (Fin (n + 1)) X x, absoluteToRelative hx a = b := by
  induction b using Quotient.inductionOn with
  | h g =>
    have hb' : (⟦GenLoop.map RelativePathSpace.evalZero g⟧ : HomotopyGroup (Fin n) A ⟨x, hx⟩) =
        ⟦GenLoop.const⟧ := hb
    obtain ⟨K⟩ := Quotient.exact hb'
    have hK0 : ∀ u, (K (0, u) : X) = (g u : C(I, X)) 0 := fun u => by rw [K.apply_zero]; rfl
    have hK1 : ∀ u, (K (1, u) : X) = x := fun u => by rw [K.apply_one]; rfl
    have hKb : ∀ s, ∀ u ∈ Cube.boundary (Fin n), (K (s, u) : X) = x := fun s u hu => by
      rw [K.eq_fst s hu, GenLoop.coe_coe, GenLoop.boundary _ u hu]; rfl
    let Φf : (I × (I^(Fin n))) × I → X := fun z =>
      if (z.2 : ℝ) ≤ 1 / 2 then (K (projUnitInterval ((z.1.1 : ℝ) * (1 - 2 * z.2)), z.1.2) : X)
      else (g z.1.2 : C(I, X)) (projUnitInterval (2 * z.2 - 1))
    have hΦc : Continuous Φf := by
      refine Continuous.if_le ?_ ?_ (by fun_prop) continuous_const ?_
      · exact continuous_subtype_val.comp (K.continuous.comp
          ((continuous_projUnitInterval.comp (by fun_prop)).prodMk continuous_fst.snd))
      · exact RelativePathSpace.continuous_eval_uncurry.comp
          ((g.1.continuous.comp continuous_fst.snd).prodMk (continuous_projUnitInterval.comp (by fun_prop)))
      · rintro ⟨⟨s, u⟩, t⟩ (ht : (t : ℝ) = 1 / 2)
        simp only [ht]
        norm_num [hK0]
    let Φ : C((I × (I^(Fin n))) × I, X) := ⟨Φf, hΦc⟩
    have hΦ_le : ∀ s u (t : I), (t : ℝ) ≤ 1 / 2 →
        Φ ((s, u), t) = (K (projUnitInterval ((s : ℝ) * (1 - 2 * t)), u) : X) := fun s u t ht => if_pos ht
    have hΦ_gt : ∀ s u (t : I), ¬ (t : ℝ) ≤ 1 / 2 →
        Φ ((s, u), t) = (g u : C(I, X)) (projUnitInterval (2 * t - 1)) := fun s u t ht => if_neg ht
    have h0 : ∀ z, Φ (z, 0) ∈ A := fun z => by
      rw [show Φ (z, 0) = _ from if_pos (by norm_num)]; exact (K _).2
    have h1 : ∀ z, Φ (z, 1) = x := fun z => by
      rw [show Φ (z, 1) = _ from if_neg (by norm_num)]; norm_num
    have hbΦ : ∀ s, ∀ u ∈ Cube.boundary (Fin n), ∀ t, Φ ((s, u), t) = x := fun s u hu t => by
      by_cases ht : (t : ℝ) ≤ 1 / 2
      · rw [hΦ_le s u t ht]; exact hKb _ u hu
      · rw [hΦ_gt s u t ht, GenLoop.boundary g u hu]; rfl
    let g₀ := RelativePathSpace.genLoopOfFun hx
      (Φ.comp ⟨fun q : (I^(Fin n)) × I => (((0 : I), q.1), q.2), by fun_prop⟩)
      (fun u => h0 _) (fun u => h1 _) (fun u hu t => hbΦ 0 u hu t)
    let g₁ := RelativePathSpace.genLoopOfFun hx
      (Φ.comp ⟨fun q : (I^(Fin n)) × I => (((1 : I), q.1), q.2), by fun_prop⟩)
      (fun u => h0 _) (fun u => h1 _) (fun u hu t => hbΦ 1 u hu t)
    let p : Ω^ (Fin (n + 1)) X x := ⟨⟨fun y => Φ ((1, Cube.init y), y (Fin.last n)),
      Φ.continuous.comp ((continuous_const.prodMk Cube.continuous_init).prodMk
        (continuous_apply (Fin.last n)))⟩,
      fun y hy => by
        rcases (Cube.mem_boundary_succ_iff y).1 hy with (h | h) | h
        · simp only [ContinuousMap.coe_mk, h]
          rw [hΦ_le 1 _ 0 (by norm_num)]; norm_num [hK1]
        · simp only [ContinuousMap.coe_mk, h]; exact h1 _
        · exact hbΦ 1 _ h _⟩
    refine ⟨⟦p⟧, ?_⟩
    rw [absoluteToRelative_mk]
    change (⟦RelativeGenLoop.curry hx (RelativeGenLoop.ofGenLoop hx p)⟧ : RelativeHomotopyGroup n X A x hx) = ⟦g⟧
    have e1 : RelativeGenLoop.curry hx (RelativeGenLoop.ofGenLoop hx p) = g₁ :=
      GenLoop.ext _ _ fun u => RelativePathSpace.ext fun t => by
        simp [g₁, p, RelativeGenLoop.curry_apply_coe]
    rw [e1]
    have hΨ : GenLoop.Homotopic g g₀ := by
      refine RelativePathSpace.homotopic_of_continuousMap
        ⟨fun z => (g z.1.2 : C(I, X)) (projUnitInterval ((1 - (z.1.1 : ℝ)) * z.2 + z.1.1 * (2 * z.2 - 1))),
          RelativePathSpace.continuous_eval_uncurry.comp
            ((g.1.continuous.comp continuous_fst.snd).prodMk (continuous_projUnitInterval.comp (by fun_prop)))⟩
        (fun z => ?_) (fun z => ?_) (fun u t => ?_) (fun u t => ?_) (fun s u hu t => ?_)
      · simp only [ContinuousMap.coe_mk, Set.Icc.coe_zero, mul_zero, zero_add, zero_sub, mul_neg, mul_one]
        rw [projUnitInterval_of_le_zero (by linarith [unitInterval.nonneg z.1])]; exact (g _).2.1
      · simp only [ContinuousMap.coe_mk, Set.Icc.coe_one]
        rw [show (1 - (z.1.1 : ℝ)) * 1 + z.1.1 * (2 * 1 - 1) = 1 by ring, projUnitInterval_one]; exact (g _).2.2
      · simp
      · simp only [ContinuousMap.coe_mk, Set.Icc.coe_one, sub_self, zero_mul, one_mul, zero_add]
        change _ = Φ ((0, u), t)
        by_cases ht : (t : ℝ) ≤ 1 / 2
        · rw [hΦ_le 0 u t ht, projUnitInterval_of_le_zero (by linarith)]
          simp
        · rw [hΦ_gt 0 u t ht]
      · simp only [ContinuousMap.coe_mk, GenLoop.boundary g u hu]; rfl
    have hΦ' : GenLoop.Homotopic g₀ g₁ :=
      RelativePathSpace.homotopic_of_continuousMap Φ h0 h1 (fun u t => rfl) (fun u t => rfl) hbΦ
    exact Quotient.sound (hΨ.trans hΦ').symm

theorem exists_inclusionMap_eq (a : HomotopyGroup (Fin (n + 1)) X x)
    (ha : absoluteToRelative hx a = (⟦GenLoop.const⟧ : RelativeHomotopyGroup n X A x hx)) :
    ∃ c : HomotopyGroup (Fin (n + 1)) A ⟨x, hx⟩, inclusionMap hx c = a := by
  induction a using Quotient.inductionOn with
  | h p =>
    rw [absoluteToRelative_mk, ← mk_const, mk_eq_mk_iff, RelativeGenLoop.homotopic_iff_curry hx,
      RelativeGenLoop.curry_const] at ha
    obtain ⟨G⟩ := ha
    have hG0 : ∀ u t, ((G (0, u) : RelativePathSpace X A x) : C(I, X)) t = p (Cube.snoc u t) :=
      fun u t => by rw [G.apply_zero]; rfl
    have hG1 : ∀ u t, ((G (1, u) : RelativePathSpace X A x) : C(I, X)) t = x :=
      fun u t => by rw [G.apply_one]; rfl
    have hGb : ∀ s, ∀ u ∈ Cube.boundary (Fin n), ∀ t,
        ((G (s, u) : RelativePathSpace X A x) : C(I, X)) t = x := fun s u hu t => by
      rw [G.eq_fst s hu]
      exact GenLoop.boundary p _ (Cube.snoc_mem_boundary_of_mem hu t)
    have hGend : ∀ s u, ((G (s, u) : RelativePathSpace X A x) : C(I, X)) 1 = x := fun s u => (G (s, u)).2.2
    have hGstart : ∀ s u, ((G (s, u) : RelativePathSpace X A x) : C(I, X)) 0 ∈ A :=
      fun s u => (G (s, u)).2.1
    let q : Ω^ (Fin (n + 1)) A ⟨x, hx⟩ :=
      ⟨⟨fun y => ⟨((G (y (Fin.last n), Cube.init y) : RelativePathSpace X A x) : C(I, X)) 0, hGstart _ _⟩,
        (RelativePathSpace.continuous_eval_uncurry.comp ((G.continuous.comp
          ((continuous_apply (Fin.last n)).prodMk Cube.continuous_init)).prodMk
            continuous_const)).subtype_mk _⟩,
        fun y hy => Subtype.ext (by
          rcases (Cube.mem_boundary_succ_iff y).1 hy with (h | h) | h
          · simp only [ContinuousMap.coe_mk, h, hG0]
            exact GenLoop.boundary p _ (Cube.snoc_zero_mem_boundary _)
          · simp only [ContinuousMap.coe_mk, h, hG1]
          · exact hGb _ _ h _)⟩
    let Hf : I × (I^(Fin (n + 1))) → X := fun z =>
      ((G (mulUnitInterval (z.2 (Fin.last n)) (projUnitInterval (2 * z.1)), Cube.init z.2) : RelativePathSpace X A x) : C(I, X))
        (mulUnitInterval (z.2 (Fin.last n)) (projUnitInterval (2 - 2 * z.1)))
    have hHc : Continuous Hf :=
      RelativePathSpace.continuous_eval_uncurry.comp
        ((G.continuous.comp ((continuous_mulUnitInterval.comp (((continuous_apply (Fin.last n)).comp
          continuous_snd).prodMk (continuous_projUnitInterval.comp (by fun_prop)))).prodMk
            (Cube.continuous_init.comp continuous_snd))).prodMk
          (continuous_mulUnitInterval.comp (((continuous_apply (Fin.last n)).comp continuous_snd).prodMk
            (continuous_projUnitInterval.comp (by fun_prop)))))
    refine ⟨⟦q⟧, ?_⟩
    change (⟦GenLoop.map (subsetInclusion A) q⟧ : HomotopyGroup (Fin (n + 1)) X x) = ⟦p⟧
    suffices hpq : GenLoop.Homotopic p (GenLoop.map (subsetInclusion A) q) from (Quotient.sound hpq).symm
    refine ⟨GenLoop.homotopyRelOfFun ⟨Hf, hHc⟩ ?_ ?_ ?_⟩
    · intro y
      simp only [Hf, ContinuousMap.coe_mk, Set.Icc.coe_zero, mul_zero, sub_zero, projUnitInterval_zero, mulUnitInterval_zero,
        projUnitInterval_of_one_le (by norm_num : (1 : ℝ) ≤ 2), mulUnitInterval_one, hG0, Cube.snoc_init_self]
    · intro y
      simp only [Hf, ContinuousMap.coe_mk, Set.Icc.coe_one, mul_one, sub_self, projUnitInterval_zero, mulUnitInterval_zero,
        projUnitInterval_of_one_le (by norm_num : (1 : ℝ) ≤ 2), mulUnitInterval_one]
      rfl
    · intro s y hy
      change Hf (s, y) = x
      rcases (Cube.mem_boundary_succ_iff y).1 hy with (h | h) | h
      · simp only [Hf, h, zero_mulUnitInterval, hG0]
        exact GenLoop.boundary p _ (Cube.snoc_zero_mem_boundary _)
      · simp only [Hf, h, one_mulUnitInterval]
        by_cases hs : (s : ℝ) ≤ 1 / 2
        · rw [projUnitInterval_of_one_le (by linarith : (1 : ℝ) ≤ 2 - 2 * s)]; exact hGend _ _
        · rw [projUnitInterval_of_one_le (by linarith : (1 : ℝ) ≤ 2 * s)]; exact hG1 _ _
      · exact hGb _ _ h _

theorem exists_homotopicRel_of_mk_eq (f : RelativeGenLoop n X A x)
    (h : (mk f : RelativeHomotopyGroup n X A x hx) = ⟦GenLoop.const⟧) :
    ∃ g : C(I^(Fin (n + 1)), X), (∀ y, g y ∈ A) ∧
      (f : C(I^(Fin (n + 1)), X)).HomotopicRel g (Cube.boundary (Fin (n + 1))) := by
  rw [← mk_const, mk_eq_mk_iff, RelativeGenLoop.homotopic_iff_curry hx, RelativeGenLoop.curry_const] at h
  obtain ⟨G⟩ := h
  have hG0 : ∀ u t, ((G (0, u) : RelativePathSpace X A x) : C(I, X)) t = f (Cube.snoc u t) :=
    fun u t => by rw [G.apply_zero]; rfl
  have hG1 : ∀ u t, ((G (1, u) : RelativePathSpace X A x) : C(I, X)) t = x :=
    fun u t => by rw [G.apply_one]; rfl
  have hGb : ∀ s, ∀ u ∈ Cube.boundary (Fin n), ∀ t,
      ((G (s, u) : RelativePathSpace X A x) : C(I, X)) t = x := fun s u hu t => by
    rw [G.eq_fst s hu]; exact RelativeGenLoop.apply_snoc_of_mem f hu t
  have hGend : ∀ s u, ((G (s, u) : RelativePathSpace X A x) : C(I, X)) 1 = x := fun s u => (G (s, u)).2.2
  have hGstart : ∀ s u, ((G (s, u) : RelativePathSpace X A x) : C(I, X)) 0 ∈ A :=
    fun s u => (G (s, u)).2.1
  let f₀ : C(I^(Fin (n + 1)), X) :=
    ⟨fun y => f (Cube.snoc (Cube.init y) (projUnitInterval (2 * y (Fin.last n) - 1))),
      (f : C(I^(Fin (n + 1)), X)).continuous.comp (Cube.continuous_snoc.comp
        (Cube.continuous_init.prodMk (continuous_projUnitInterval.comp (by fun_prop))))⟩
  let Hcf : I × (I^(Fin (n + 1))) → X := fun z =>
    if (z.2 (Fin.last n) : ℝ) ≤ 1 / 2 then
      ((G (mulUnitInterval (projUnitInterval (2 * z.2 (Fin.last n))) z.1, Cube.init z.2) : RelativePathSpace X A x) : C(I, X)) 0
    else ((G (z.1, Cube.init z.2) : RelativePathSpace X A x) : C(I, X)) (projUnitInterval (2 * z.2 (Fin.last n) - 1))
  have hHc : Continuous Hcf := by
    refine Continuous.if_le ?_ ?_ (by fun_prop) continuous_const ?_
    · exact RelativePathSpace.continuous_eval_uncurry.comp ((G.continuous.comp
        ((continuous_mulUnitInterval.comp ((continuous_projUnitInterval.comp (by fun_prop)).prodMk continuous_fst)).prodMk
          (Cube.continuous_init.comp continuous_snd))).prodMk continuous_const)
    · exact RelativePathSpace.continuous_eval_uncurry.comp ((G.continuous.comp
        (continuous_fst.prodMk (Cube.continuous_init.comp continuous_snd))).prodMk
          (continuous_projUnitInterval.comp (by fun_prop)))
    · rintro ⟨s, y⟩ (hy : (y (Fin.last n) : ℝ) = 1 / 2)
      simp only [hy]
      norm_num
  refine ⟨⟨fun y => Hcf (1, y), hHc.comp (by fun_prop)⟩, fun y => ?_, ?_⟩
  · change Hcf (1, y) ∈ A
    simp only [Hcf]
    split_ifs
    · exact hGstart _ _
    · rw [hG1]; exact hx
  have step1 : (f : C(I^(Fin (n + 1)), X)).HomotopicRel f₀ (Cube.boundary (Fin (n + 1))) := by
    refine ⟨{ toFun := fun z => f (Cube.snoc (Cube.init z.2)
                (projUnitInterval ((1 - (z.1 : ℝ)) * z.2 (Fin.last n) + z.1 * (2 * z.2 (Fin.last n) - 1)))),
              continuous_toFun := (f : C(I^(Fin (n + 1)), X)).continuous.comp
                (Cube.continuous_snoc.comp ((Cube.continuous_init.comp continuous_snd).prodMk
                  (continuous_projUnitInterval.comp (by fun_prop)))),
              map_zero_left := fun y => ?_, map_one_left := fun y => ?_, prop' := fun s y hy => ?_ }⟩
    · simp
    · simp [f₀]
    · change f (Cube.snoc (Cube.init y)
        (projUnitInterval ((1 - (s : ℝ)) * y (Fin.last n) + s * (2 * y (Fin.last n) - 1)))) = f y
      rcases (Cube.mem_boundary_succ_iff y).1 hy with (h | h) | h
      · rw [h, Set.Icc.coe_zero, projUnitInterval_of_le_zero (by nlinarith [s.2.1, s.2.2]), ← h, Cube.snoc_init_self]
      · rw [h, Set.Icc.coe_one, show (1 - (s : ℝ)) * 1 + s * (2 * 1 - 1) = 1 by ring, projUnitInterval_one, ← h,
          Cube.snoc_init_self]
      · rw [RelativeGenLoop.apply_snoc_of_mem f h, RelativeGenLoop.apply_eq_of_init_mem f h]
  have step2 : f₀.HomotopicRel ⟨fun y => Hcf (1, y), hHc.comp (by fun_prop)⟩
      (Cube.boundary (Fin (n + 1))) := by
    refine ⟨{ toFun := Hcf, continuous_toFun := hHc,
              map_zero_left := fun y => ?_, map_one_left := fun y => rfl, prop' := fun s y hy => ?_ }⟩
    · change Hcf (0, y) = f₀ y
      simp only [Hcf, f₀, ContinuousMap.coe_mk, mulUnitInterval_zero]
      split_ifs with ht
      · rw [hG0, projUnitInterval_of_le_zero (by linarith)]
      · rw [hG0]
    · change Hcf (s, y) = f₀ y
      simp only [Hcf, f₀, ContinuousMap.coe_mk]
      rcases (Cube.mem_boundary_succ_iff y).1 hy with (h | h) | h
      · simp only [h, Set.Icc.coe_zero, mul_zero, projUnitInterval_zero, zero_mulUnitInterval, zero_sub]
        norm_num [hG0, projUnitInterval_of_le_zero]
      · simp only [h, Set.Icc.coe_one, mul_one]
        norm_num [hGend, projUnitInterval_one]
      · split_ifs
        · rw [hGb _ _ h, RelativeGenLoop.apply_snoc_of_mem f h]
        · rw [hGb _ _ h, RelativeGenLoop.apply_snoc_of_mem f h]
  exact step1.trans step2

theorem mk_eq_const_iff_exists_homotopicRel (f : RelativeGenLoop n X A x) :
    (mk f : RelativeHomotopyGroup n X A x hx) = ⟦GenLoop.const⟧ ↔
      ∃ g : C(I^(Fin (n + 1)), X), (∀ y, g y ∈ A) ∧
        (f : C(I^(Fin (n + 1)), X)).HomotopicRel g (Cube.boundary (Fin (n + 1))) :=
  ⟨exists_homotopicRel_of_mk_eq f, fun ⟨g, hg, h⟩ => mk_eq_of_homotopicRel_of_forall_mem f g hg h⟩

theorem boundaryMap_eq_const_iff_exists_absoluteToRelative_eq (b : RelativeHomotopyGroup n X A x hx) :
    boundaryMap b = (⟦GenLoop.const⟧ : HomotopyGroup (Fin n) A ⟨x, hx⟩) ↔
      ∃ a : HomotopyGroup (Fin (n + 1)) X x, absoluteToRelative hx a = b :=
  ⟨exists_absoluteToRelative_eq b, fun ⟨a, ha⟩ => ha ▸ boundaryMap_absoluteToRelative a⟩

theorem absoluteToRelative_eq_const_iff_exists_inclusionMap_eq (a : HomotopyGroup (Fin (n + 1)) X x) :
    absoluteToRelative hx a = (⟦GenLoop.const⟧ : RelativeHomotopyGroup n X A x hx) ↔
      ∃ c : HomotopyGroup (Fin (n + 1)) A ⟨x, hx⟩, inclusionMap hx c = a :=
  ⟨exists_inclusionMap_eq a, fun ⟨c, hc⟩ => hc ▸ absoluteToRelative_inclusionMap c⟩

theorem inclusionMap_eq_const_iff_exists_boundaryMap_eq (c : HomotopyGroup (Fin n) A ⟨x, hx⟩) :
    inclusionMap hx c = (⟦GenLoop.const⟧ : HomotopyGroup (Fin n) X x) ↔
      ∃ b : RelativeHomotopyGroup n X A x hx, boundaryMap b = c :=
  ⟨exists_boundaryMap_eq c, fun ⟨b, hb⟩ => hb ▸ inclusionMap_boundaryMap b⟩

theorem ker_boundaryHom_eq_range_absoluteToRelativeHom :
    (boundaryHom : RelativeHomotopyGroup (n + 1) X A x hx →* _).ker = (absoluteToRelativeHom hx).range := by
  ext b
  rw [MonoidHom.mem_ker, MonoidHom.mem_range, boundaryHom_apply, HomotopyGroup.one_def]
  exact boundaryMap_eq_const_iff_exists_absoluteToRelative_eq b

theorem ker_absoluteToRelativeHom_eq_range_inclusionHom :
    (absoluteToRelativeHom hx : HomotopyGroup (Fin (n + 2)) X x →* RelativeHomotopyGroup (n + 1) X A x hx).ker =
      (inclusionHom hx).range := by
  ext a
  rw [MonoidHom.mem_ker, MonoidHom.mem_range, absoluteToRelativeHom_apply, HomotopyGroup.one_def]
  exact absoluteToRelative_eq_const_iff_exists_inclusionMap_eq a

theorem ker_inclusionHom_eq_range_boundaryHom :
    (inclusionHom hx : HomotopyGroup (Fin (n + 1)) A ⟨x, hx⟩ →* HomotopyGroup (Fin (n + 1)) X x).ker =
      (boundaryHom : RelativeHomotopyGroup (n + 1) X A x hx →* _).range := by
  ext c
  rw [MonoidHom.mem_ker, MonoidHom.mem_range, HomotopyGroup.one_def]
  exact inclusionMap_eq_const_iff_exists_boundaryMap_eq c

end RelativeHomotopyGroup

end ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy
