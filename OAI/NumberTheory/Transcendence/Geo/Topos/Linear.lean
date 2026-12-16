module

public import OAI.NumberTheory.Transcendence.Geo.Topos.AssocCx
public import Mathlib.Algebra.Module.Pi

/-!
# Constant scalars in the sheaf formalism

AbSh.Scalar, CxSh.Scalar (analogous to Cx.Scalar): action of a ring on the
sheaf, in particular on all sections, induced by stalk actions.

As usual, provide Scalar instances only for canonical actions, and take
care with ℤ. Use `def` with implicit_reducible for noncanonical actions.
In particular if you do provide an instance over a ring of sections,
make sure its action on sections agrees definitionally with the pointwise
one in case both exist (see Sheets.HasSMul in the ModSh library).

This file also handles semilinearity and the induced Cx.Scalar actions on
sections, and Scalar for associated sheaves of complexes with ScalarF.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence
open CategoryTheory Opposite

variable {R : Site} {S : Site} {T : Site}
variable {K : Type*} {L : Type*} {M : Type*}

namespace Sheets

variable {A : S.pt → Type*}

/-- A constant action respects sections. -/
class HasScalar (a : Sheets A) (K : Type*) [∀ p, SMul K (A p)] : Prop where
  map (r : K) : a.Map a (fun _ => (r • ·))

lemma map_scalar [∀ p, SMul K (A p)] (a : Sheets A) [h : a.HasScalar K] (r : K) :
    a.Map a (fun _ => (r • ·)) := h.map r

variable {a : Sheets A} {D : S.pt → Type*} {d : Sheets D}

section
variable [∀ p, AddCommGroup (A p)] [a.Additive]

instance : a.HasScalar ℕ where map n _ _ h := h.nsmul n

instance : a.HasScalar ℤ where map z _ _ h := h.zsmul z

end

end Sheets

end OAI.NumberTheory.Transcendence
