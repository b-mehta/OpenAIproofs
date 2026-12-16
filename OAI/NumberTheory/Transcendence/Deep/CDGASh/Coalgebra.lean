module

public import OAI.NumberTheory.Transcendence.Deep.CDGASh.Defs

/-!
# Construction by coalgebras

For the Godement comonad G, if we equip stalk CDGAs with coactions
by CDGA morphisms, we get a sheaf of CDGAs. This is useful e.g. for
stalks defined by a universal property: the coaction can be
constructed by the same universal property. Also for constructing
maps of such sheaves: it suffices to commute with coactions.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence
namespace Site.G

variable {S : Site}

section
variable {A : S.pt → Type*} {B : S.pt → Type*} {C : S.pt → Type*}
variable {P : ∀ q, A q → Prop} {Q : ∀ q, B q → Prop} {p : S.pt}

lemma Pred.congr {f g : ∀ q, A q → B q} {a : G A p} (ha : Pred P a)
    (h : ∀ q x, P q x → f q x = g q x) : G.map f a = G.map g a :=
  (pred_eq_iff f g a).mp (ha.mono h)

lemma Pred.congr₂ {f g : ∀ q, A q → B q → C q} {a : G A p} {b : G B p}
    (ha : Pred P a) (hb : Pred Q b)
    (h : ∀ q x y, P q x → Q q y → f q x y = g q x y) : G.map₂ f a b = G.map₂ g a b := by
  induction a, ha, b, hb using Pred.inductionOn₂ with | _ _ _ _ _ hs ht =>
  rw [map₂_germ, map₂_germ]
  exact germ_congr (fun _ _ => h _ _ _ (hs ..) (ht ..))

lemma map₂_swap (f : ∀ q, A q → B q → C q) (a : G A p) (b : G B p) :
    map₂ f a b = map₂ (fun q y x => f q x y) b a := by
  induction a, b using inductionOn₂
  simp

def addSubgroup [∀ q, AddGroup (A q)] (H : ∀ q, AddSubgroup (A q)) (p : S.pt) :
    AddSubgroup (G A p) where
  carrier := {a | Pred (fun q x => x ∈ H q) a}
  zero_mem' := pred_global p (fun _ => zero_mem _)
  add_mem' hx hy := Pred.map₂ hx hy (fun _ _ _ => add_mem)
  neg_mem' hx := Pred.map hx (fun _ _ => neg_mem)

lemma mem_addSubgroup [∀ q, AddGroup (A q)] (H : ∀ q, AddSubgroup (A q)) (a : G A p) :
    a ∈ addSubgroup H p ↔ Pred (fun q x => x ∈ H q) a := Iff.rfl

end

section
variable (A : S.pt → GA)

@[implicit_reducible]
def ga (p : S.pt) : GA where
  carrier := G (fun q => A q) p
  deg i := addSubgroup (fun q => (A q).deg i) p
  sign := mapRingHom (fun q => (A q).sign)
  sign_sign x := by simp [mapRingHom_apply, map_map]
  one_mem := pred_global p (fun q => (A q).one_mem)
  mul_mem hx hy := Pred.map₂ hx hy (fun q _ _ => (A q).mul_mem)
  sign_even {i x} hi hx :=
    (Pred.congr hx (fun q _ => (A q).sign_even hi)).trans (map_id x)
  sign_odd hi hx := Pred.congr hx (fun q _ => (A q).sign_odd hi)
  comm_even {i x} hi hx y := by
    change map₂ _ x y = map₂ _ y x
    rw [map₂_swap _ y]
    exact Pred.congr₂ hx (pred_true y) (fun q _ _ h _ => (A q).comm_even hi h _)
  comm_odd {i x} hi hx y := by
    change map₂ _ x y = map₂ _ (map _ y) x
    rw [map₂_map_left, map₂_swap _ y]
    exact Pred.congr₂ hx (pred_true y) (fun q _ _ h _ => (A q).comm_odd hi h _)
  mul_self_odd {i x} hi hx := by
    rw [mem_addSubgroup] at hx
    induction x, hx using Pred.inductionOn with | _ _ _ y hs =>
    rw [← germ_zero y, ← germ_mul]
    exact germ_congr (fun q _ => (A q).mul_self_odd hi (hs ..))

variable {p : S.pt}

lemma ga_sign (x : G (fun q => A q) p) :
    (ga A p).sign x = map (fun q => (A q).sign) x := rfl

def extractGA (p : S.pt) : (ga A p).Hom (A p) where
  f := extractRingHom
  map_mem := Pred.extract
  map_sign x := extract_map (fun q => (A q).sign) x

def dupGA (p : S.pt) : (ga A p).Hom (ga (ga A) p) where
  f := dupRingHom
  map_mem := Pred.dup
  map_sign x := dup_map (fun q => (A q).sign) x

variable {A}

def mapGA {B : S.pt → GA} (u : ∀ q, (A q).Hom (B q)) (p : S.pt) :
    (ga A p).Hom (ga B p) where
  f := mapRingHom (fun q => (u q).f)
  map_mem h := Pred.map h (fun q _ => (u q).map_mem)
  map_sign x := by
    rw [ga_sign, ga_sign]
    dsimp only [ga]
    simp [mapRingHom_apply, map_map]

def overGA {T : Site} {B : T.pt → GA} (f : Geom T S)
    (u : ∀ q, (A (f q)).Hom (B q)) (p : T.pt) :
    (ga A (f p)).Hom (ga B p) where
  f := f.gOverRingHom (fun q => (u q).f)
  map_mem h := Pred.map (f.gMap_pred h) (fun q _ => (u q).map_mem)
  map_sign x := by
    rw [ga_sign, ga_sign]
    dsimp only [ga]
    simp [Geom.gOverRingHom_apply, Geom.map_gOver, Geom.gOver_map]

end

section
variable (A : S.pt → CDGA)

@[implicit_reducible]
def cdga (p : S.pt) : CDGA where
  toGA := ga (fun q => A q) p
  d := mapAddHom (fun q => (A q).d)
  d_mem h := Pred.map h (fun q _ => (A q).d_mem)
  d_mul x y := by
    change G (fun q => A q) p at x y
    rw [ga_sign]
    induction x, y using inductionOn₂
    dsimp only [ga]
    simp [← germ_add, ← germ_mul, CDGA.d_mul]
  d_sign x := by
    rw [ga_sign, ga_sign]
    change G (fun q => A q) p at x
    induction x using inductionOn
    dsimp only [ga]
    simp [← germ_neg]
  d_d x := by
    change G (fun q => A q) p at x
    induction x using inductionOn
    dsimp only [ga]
    simp [germ_zero]

lemma cdga_d {p : S.pt} (x : G (fun q => A q) p) :
    (cdga A p).d x = map (fun q => (A q).d) x := rfl

def extractCDGA (p : S.pt) : (cdga A p).Hom (A p) where
  toGA := extractGA (fun q => A q) p
  map_d x := extract_map (fun q => (A q).d) x

def dupCDGA (p : S.pt) : (cdga A p).Hom (cdga (cdga A) p) where
  toGA := dupGA (fun q => A q) p
  map_d x := dup_map (fun q => (A q).d) x

variable {A} {B : S.pt → CDGA} {C : S.pt → CDGA} {T : Site} {D : T.pt → CDGA}

def mapCDGA (u : ∀ q, (A q).Hom (B q)) (p : S.pt) :
    (cdga A p).Hom (cdga B p) where
  toGA := mapGA (A := fun q => A q) (B := fun q => B q) (fun q => (u q).toGA) p
  map_d x := by
    change map (fun q => (u q).f) (map (fun q => (A q).d) x) =
      map (fun q => (B q).d) (map (fun q => (u q).f) x)
    simp [map_map]

def overCDGA (f : Geom T S)
    (u : ∀ q, (A (f q)).Hom (D q)) (p : T.pt) :
    (cdga A (f p)).Hom (cdga D p) where
  toGA := overGA (A := fun q => A q) (B := fun q => D q) f (fun q => (u q).toGA) p
  map_d x := by
    change f.gOver (fun q => (u q).f) (map (fun q => (A q).d) x) =
      map (fun q => (D q).d) (f.gOver (fun q => (u q).f) x)
    simp [Geom.map_gOver, Geom.gOver_map]

/-- A coaction defined on the stalk CDGAs. -/
structure IsCDGACoaction (u : ∀ q, (A q).Hom (cdga A q)) : Prop where
  counit (p) : (extractCDGA A p).comp (u p) = .id _
  coassoc (p) : (dupCDGA A p).comp (u p) = (mapCDGA u p).comp (u p)

lemma isCDGACoaction_iff (u : ∀ q, (A q).Hom (cdga A q)) :
    IsCDGACoaction u ↔ IsCoaction (A := fun q => A q) (fun q => (u q).f) :=
  ⟨fun h => ⟨fun p => CDGA.Hom.congr_f (h.counit p),
    fun p => CDGA.Hom.congr_f (h.coassoc p)⟩,
   fun h => ⟨fun p => CDGA.Hom.ext (h.counit p), fun p => CDGA.Hom.ext (h.coassoc p)⟩⟩

lemma IsCDGACoaction.isCoaction {u : ∀ q, (A q).Hom (cdga A q)}
    (h : IsCDGACoaction u) : IsCoaction (A := fun q => A q) (fun q => (u q).f) :=
  (isCDGACoaction_iff _).mp h

end

end Site.G

open Site (G)

namespace CDGASh

variable {S : Site} {T : Site}

section
variable (A : CDGASh S)

def coact (p : S.pt) : (A.stalk p).Hom (G.cdga A.stalk p) where
  f := {
    __ := A.sheets.coactAddHom p
    map_one' := A.sheets.global_one.coact p
    map_mul' := A.hasMul.mul.coact p
  }
  map_mem := (A.open_deg _).coact
  map_sign := A.map_sign.coact p
  map_d := A.map_d.coact p

lemma map_iff_coact (B : CDGASh T) (f : Geom T S)
    (u : ∀ q, (A.stalk (f q)).Hom (B.stalk q)) :
    (f.pullSheets A.sheets).Map B.sheets (fun q => (u q).f) ↔
    ∀ p, (B.coact p).comp (u p) =
      (G.overCDGA (A := A.stalk) f u p).comp (A.coact (f p)) := by
  rw [Geom.map_pull_iff_coact]
  exact forall_congr' (fun _ => ⟨fun h => CDGA.Hom.ext h, CDGA.Hom.congr_f⟩)

end

section

variable {A : S.pt → CDGA}

@[implicit_reducible]
def ofCoactEq (a : Sheets (fun q => A q)) (u : ∀ q, (A q).Hom (G.cdga A q))
    (h : a.coact = fun q x => (u q).f x) : CDGASh S where
  stalk := A
  sheets := a
  additive := a.additive_of_coact_add (by
    rw [h]; exact fun q => map_add (u q).f)
  hasMul := {
    one := by
      rw [Sheets.global_iff_coact, h]
      exact fun q => map_one (u q).f
    mul := by
      rw [Sheets.map₂_iff_coact, h]
      exact fun q => map_mul (u q).f
  }
  open_deg _ := by
    rw [Sheets.open_iff_coact, h]
    exact fun q _ => (u q).map_mem
  map_sign := by
    rw [Sheets.map_iff_coact, h]
    exact fun q => (u q).map_sign
  map_d := by
    rw [Sheets.map_iff_coact, h]
    exact fun q => (u q).map_d

lemma ofCoactEq_coact (a : Sheets (fun q => A q))
    (u : ∀ q, (A q).Hom (G.cdga A q)) (h : _) (p) :
    (ofCoactEq a u h).coact p = u p :=
  CDGA.Hom.ext fun x => congrFun (congrFun h p) x

@[implicit_reducible]
def ofCoalgebra (u : ∀ q, (A q).Hom (G.cdga A q))
    (h : G.IsCDGACoaction u) : CDGASh S :=
  ofCoactEq (.ofCoalgebra _ h.isCoaction) u (Sheets.coact_ofCoalgebra ..)

lemma ofCoalgebra_coact (u : ∀ q, (A q).Hom (G.cdga A q))
    (h : G.IsCDGACoaction u) (p) : (ofCoalgebra u h).coact p = u p :=
  ofCoactEq_coact ..

end

end CDGASh

end OAI.NumberTheory.Transcendence
