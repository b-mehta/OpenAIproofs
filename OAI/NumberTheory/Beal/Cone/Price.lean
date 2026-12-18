module

public import OAI.NumberTheory.Beal.Cone.AtSite
public import OAI.NumberTheory.Beal.Cone.PriceModel
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.View.Defs
public import OAI.NumberTheory.Transcendence.Tensor.Price
public import OAI.NumberTheory.Beal.Cone.Environment
public import OAI.NumberTheory.Beal.Cone.Leg
public import OAI.NumberTheory.Beal.Cone.Sector
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Defs
public import OAI.NumberTheory.Transcendence.Tensor.Flat.Defs

section
-- merged from OAI.NumberTheory.Beal.Cone.Separation

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.ExtendedRiemannHypothesis
open scoped Classical

variable {L : PriceModel} {X Y Z : Type} [Finite X]
variable {b c : Body L X} {V : View Plane X} {f : X → Y}

/-- `b` carries taps jointly determining `f`. -/
def Encodes (b : Body L X) (f : X → Y) : Prop :=
  ∃ V : View Plane X, b + view L V ≤ b ∧
    ∀ x x', (∀ a, V.rel a x x') → f x = f x'

def Sep (b : Body L X) : Prop := b.Encodes id

theorem Encodes.mono {g : X → Z} (h : b.Encodes f)
    (hf : ∀ x x', f x = f x' → g x = g x') : b.Encodes g := by
  obtain ⟨V,hb,hV⟩ := h
  exact ⟨V,hb,fun x y k => hf x y (hV x y k)⟩

theorem Encodes.add_right (h : b.Encodes f) (c : Body L X) : (b+c).Encodes f := by
  obtain ⟨V,hb,hV⟩ := h
  exact ⟨V,by rw [add_right_comm]; exact add_le_add hb le_rfl,hV⟩

theorem Encodes.add_left (h : b.Encodes f) (c : Body L X) : (c+b).Encodes f := by
  rw [add_comm]; exact h.add_right c

theorem Encodes.pair {g : X → Z} (h : b.Encodes f) (k : b.Encodes g) :
    b.Encodes (fun x => (f x, g x)) := by
  obtain ⟨V,hb,hV⟩ := h
  obtain ⟨W,hc,hW⟩ := k
  refine ⟨V ⊔ W, ?_, fun x y r => Prod.ext (hV x y (fun a => (r a).1))
    (hW x y (fun a => (r a).2))⟩
  rw [view_sup, ← add_assoc]
  exact (add_le_add hb le_rfl).trans hc

theorem Encodes.comap [Finite Z] (h : b.Encodes f) (r : Z → X) :
    (b.comap r).Encodes (f ∘ r) := by
  obtain ⟨V,hb,hV⟩ := h
  exact ⟨V.comap r, by simpa using comap_mono hb r, fun _ _ => hV _ _⟩

theorem Encodes.map (h : b.Encodes f) (p : Plane → Plane) : (b.map p).Encodes f := by
  obtain ⟨V,hb,hV⟩ := h
  exact ⟨V.map p, by simpa using map_mono hb p, fun x y r => hV x y (fun a => r _ a rfl)⟩

theorem encodes_pi {I : Type} [Finite I] {Y : I → Type} {f : X → ∀ i, Y i}
    (h : ∀ i, b.Encodes (fun x => f x i)) : b.Encodes f := by
  choose V hb hV using h
  refine ⟨.join V, ?_, fun x y r => funext fun i => hV i x y (fun a => r a i)⟩
  let := Fintype.ofFinite I
  rw [view_join]
  generalize (Finset.univ : Finset I) = s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s h ih =>
    rw [Finset.sum_insert h, ← add_assoc]
    exact (add_le_add (hb i) le_rfl).trans ih

theorem Sep.add_right (h : b.Sep) (c : Body L X) : (b+c).Sep :=
  Encodes.add_right h c

theorem Sep.add_left (h : b.Sep) (c : Body L X) : (c+b).Sep :=
  Encodes.add_left h c

theorem Sep.encodes_comap [Finite Y] (h : b.Sep) (r : Y → X) : (b.comap r).Encodes r :=
  Encodes.comap h r

theorem Sep.comap [Finite Y] (h : b.Sep) {r : Y → X} (hr : Function.Injective r) :
    (b.comap r).Sep :=
  (h.encodes_comap r).mono (fun _ _ e => hr e)

theorem Sep.map (h : b.Sep) (p : Plane → Plane) : (b.map p).Sep :=
  Encodes.map h p

theorem Sep.shift (h : b.Sep) (a : Plane) : (b.shift a).Sep := h.map _

theorem Sep.prod [Finite Y] {c : Body L Y} (h : b.Sep) (k : c.Sep) :
    (b.comap Prod.fst + c.comap Prod.snd).Sep :=
  ((h.encodes_comap Prod.fst).add_right _).pair ((k.encodes_comap Prod.snd).add_left _)

theorem sep_pi {I : Type} [Fintype I] {Y : I → Type} [∀ i, Finite (Y i)]
    {b : ∀ i, Body L (Y i)} (h : ∀ i, (b i).Sep) :
    (∑ i, (b i).comap (fun x : ∀ i, Y i => x i)).Sep := by
  apply encodes_pi
  intro i
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  exact ((h i).encodes_comap _).add_right _

theorem sep_view (h : V.Separates) : (view L V).Sep :=
  ⟨V, (view_add_self ..).le, fun _ _ e => h e⟩

@[simp] theorem encodes_tap (a : Plane) (f : X → Y) : (tap L a f).Encodes f :=
  ⟨.copy a f, (view_add_self ..).le, fun _ _ k => k a rfl⟩

@[simp] theorem sep_tap (a : Plane) : (tap L a (id : X → X)).Sep := encodes_tap _ _

theorem encodes_taps {S : Finset Plane} (h : S.Nonempty) (f : X → Y) :
    (taps L S f).Encodes f :=
  ⟨.copies S f, (view_add_self ..).le, fun _ _ k => k _ h.choose_spec⟩

theorem sep_taps {S : Finset Plane} (h : S.Nonempty) :
    (taps L S (id : X → X)).Sep :=
  encodes_taps h _

end OAI.NumberTheory.Beal.Cone.Body
end
end

end

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Beal.Cone
open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor Filter
open scoped Classical

variable {L : PriceModel} {X Y : Type}

/-! ### Backs -/

/-- Rear chain on one side. Up to reflection this is the path from (0,-1),
straight towards (1,0), then continuing vertically. We cut it off at
the ray of temperature zero for slope `s`, and use the vertices. -/
def Sector.rearSide (sign s : ℝ) : Finset Plane :=
  let x := (1 + max s 0)⁻¹
  { !₂[sign * x, x - 1], !₂[sign * x, -s * x] }

def Sector.rear (I : Sector) : Finset Plane :=
  insert (up (-1)) (Sector.rearSide 1 I.hi ∪ Sector.rearSide (-1) (-I.lo))

/-- The rear taps at scale `r`. -/
def Rows.backs (R : Rows X) (r : ℝ) : View Plane X :=
  (View.join (fun i => View.copies (R.tag i).rear (fun x => R.equiv x i))).map (r • ·)

theorem Rows.backs_has (R : Rows X) (r : ℝ) : (R.backs r).Has (up (-r)) id := by
  have h : r • up (-1) = up (-r) := by rw [← up_mul]; simp
  intro x y k
  exact R.equiv.injective (funext fun i => k _ h i (Finset.mem_insert_self ..))

theorem Rows.backs_separates (R : Rows X) (r : ℝ) : (R.backs r).Separates :=
  fun _ _ h => R.backs_has r (h _)

/-- Ordinary width budget for backs and origin taps at scale one. -/
def Rows.base (R : Rows X) : ℝ :=
  ∑ i, Flat.width (insert 0 (R.tag i).rear) * Real.log (Nat.card (R.α i))

/-- Translation cost. -/
def Rows.drift (R : Rows X) (a : Plane) : ℝ :=
  ∑ i, (R.tag i).dot a * Real.log (Nat.card (R.α i))

def Env.drift (A : Env X) (a : Plane) : ℝ := A.rows.drift a

namespace Body

/-- Ordinary price of the total. Intended with sep, nonempty finite assignments. -/
def ord (b : Body L X) : ℝ := L.price.real b.out.lay b.out.total

/-- Add backs. -/
def backed [Finite X] (b : Body L X) (R : Rows X) (r : ℝ) : Body L X :=
  b + view L (R.backs r)

theorem sep_backed [Finite X] (b : Body L X) (R : Rows X) (r : ℝ) : (b.backed R r).Sep :=
  (sep_view (R.backs_separates r)).add_left b

/-- Cone price. Dummy off separated bodies and nonempty assignments. -/
def cost [Finite X] (b : Body L X) (A : Env X) : ℝ :=
  limUnder atTop (fun r => (b.backed A.rows r).ord - r * A.rows.base)

/-- Adding `b` costs at most `d` more than adding `c`, universally in
ordinary-price contexts with separation. Implies a corresponding
statement for cone prices (even when separation uses added bodies,
since with backs assignment taps are automatic). -/
def FrameLE (b c : Body L X) (d : ℝ) : Prop :=
  ∀ ⦃Y : Type⦄ [Finite Y] [Nonempty Y] (f : Y → X) (s : Body L Y), s.Sep →
    (s + b.comap f).ord ≤ (s + c.comap f).ord + d

theorem FrameLE.trans {b c e : Body L X} {d d' : ℝ} (h : b.FrameLE c d) (k : c.FrameLE e d') :
    b.FrameLE e (d+d') := by
  intro Y _ _ f s hs
  rw [add_comm d, ← add_assoc]
  exact (h f s hs).trans (add_le_add (k f s hs) le_rfl)

theorem FrameLE.mono {b c : Body L X} {d d' : ℝ} (h : b.FrameLE c d) (hle : d ≤ d') :
    b.FrameLE c d' :=
  by
    intro Y _ _ f s hs
    exact (h f s hs).trans (add_le_add le_rfl hle)

theorem FrameLE.add_left {b c : Body L X} {d : ℝ} (h : b.FrameLE c d) (a : Body L X) :
    (a+b).FrameLE (a+c) d := by
  intro Y _ _ f s hs
  simp only [comap_add, ← add_assoc]
  exact h _ _ (hs.add_right _)

theorem FrameLE.add_right {b c : Body L X} {d : ℝ} (h : b.FrameLE c d) (a : Body L X) :
    (b+a).FrameLE (c+a) d := by
  rw [add_comm b,add_comm c]
  exact h.add_left a

theorem FrameLE.add {b c b' c' : Body L X} {d d' : ℝ} (h : b.FrameLE c d)
    (k : b'.FrameLE c' d') :
    (b+b').FrameLE (c+c') (d+d') :=
  (h.add_right _).trans (k.add_left _)

theorem FrameLE.comap {b c : Body L X} {d : ℝ} (h : b.FrameLE c d) (f : Y → X) :
    (b.comap f).FrameLE (c.comap f) d := by
  intro Z _ _ g s hs
  simpa only [comap_comap] using h (f ∘ g) s hs

/-- A formal interpolation. `Slide t b₀ b₁ bm` implies
`price(bm) ≤ (1-t) price(b₀) + t price(b₁)` when `0 ≤ t ≤ 1`.
One can move legs together and charge diagonal penalties interpolating
log-affinely in norm while doing so. -/
inductive Slide {L : PriceModel} (t : ℝ) : {X : Type} → Body L X → Body L X → Body L X → Prop where
  | refl {X : Type} (b : Body L X) : Slide t b b b
  | add {X : Type} {b c e b' c' e' : Body L X} (h : Slide t b c e) (k : Slide t b' c' e') :
      Slide t (b+b') (c+c') (e+e')
  | comap {X Y : Type} {b c e : Body L X} (h : Slide t b c e) (f : Y → X) :
      Slide t (b.comap f) (c.comap f) (e.comap f)
  | shift {X : Type} {b c e : Body L X} (h : Slide t b c e) (a p : Plane) :
      Slide t (b.shift a) (c.shift p) (e.shift ((1-t) • a + t • p))
  | leg {X I : Type} [Finite I] {M₀ M₁ Mm : Leg L X} (f : I → X → L.K)
      (c₀ c₁ cm : I → L.K) (a p : Plane)
      (n₀ : ∀ i, c₀ i ≠ 0) (n₁ : ∀ i, c₁ i ≠ 0) (nm : ∀ i, cm i ≠ 0)
      (g₀ : M₀.Gen (fun i x => c₀ i * f i x))
      (g₁ : M₁.Gen (fun i x => c₁ i * f i x))
      (gm : Mm.Gen (fun i x => cm i * f i x))
      (h : ∀ i, Real.log (L.av (cm i)) =
        (1-t) * Real.log (L.av (c₀ i)) + t * Real.log (L.av (c₁ i))) :
      Slide t (M₀.atSite a) (M₁.atSite p) (Mm.atSite ((1-t) • a + t • p))

theorem slide_tap [Finite X] (t : ℝ) (f : X → Y) (a p : Plane) :
    Slide t (tap L a f) (tap L p f) (tap L ((1-t) • a + t • p) f) := by
  simpa using (Slide.refl (t := t) (tap L 0 f)).shift a p

theorem slide_sum {I : Type*} {t : ℝ} (s : Finset I) {b c e : I → Body L X}
    (h : ∀ i ∈ s, Slide t (b i) (c i) (e i)) :
    Slide t (∑ i ∈ s, b i) (∑ i ∈ s, c i) (∑ i ∈ s, e i) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .refl _
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih (fun j hj => h j (by simp [hj])))

/-- Restrict a product power to words in `s`. -/
def batch (b : Body L X) {n : ℕ} (s : Finset (Fin n → X)) : Body L s :=
  ∑ i : Fin n, b.comap (fun x => x.val i)

end Body
end OAI.NumberTheory.Beal.Cone
