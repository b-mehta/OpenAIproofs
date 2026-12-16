module

public import OAI.NumberTheory.Transcendence.Drive.Operations
public import OAI.NumberTheory.Transcendence.Arith.Local.StdEmb
public import OAI.NumberTheory.Transcendence.Groups.RSys.Defs

/-!
# Comparison systems from vertices

`Vertex.sys` retains the comparison and uses the family of local Galois
actions at primes in a specified set. Uses the chosen p-adic embeddings
into the complex numbers throughout.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Drive.Vertex
open Groups Matrix Arith.Local

variable {K L : IntermediateField ℚ ℂ} {ι J : Type}
variable [DecidableEq ι] [Fintype ι] [DecidableEq J] [Fintype J]

variable (V : Vertex K ι)

/-- p-adic component of the Galois action, embedded into ℂ. -/
def galC (p : Nat.Primes) : GK K →* GL ι ℂ :=
  (GeneralLinearGroup.map ((stdEmbInt p).comp (ZHat.proj p))).comp V.gal

def sys (S : Set Nat.Primes) : RSys qbar (↥S × ↥(GK K)) ι where
  P := V.P
  T i := V.galC i.1 i.2

@[simp]
lemma sys_P (S : Set Nat.Primes) :
    (V.sys S).P = V.P := rfl

@[simp]
lemma sys_T (S : Set Nat.Primes) (i : ↥S × ↥(GK K)) :
    (V.sys S).T i = V.galC i.1 i.2 := rfl

lemma baseChange_sys {S T : Set Nat.Primes} (h : K ≤ L) (hS : T ⊆ S) :
    (V.baseChange h).sys T =
      (V.sys S).restrict qbar
        (Prod.map (Set.inclusion hS) (Subgroup.inclusion (GK_antitone h))) := rfl

@[simp]
lemma sum_galC (W : Vertex K J) (p : Nat.Primes) (σ : GK K) :
    (V.sum W).galC p σ = glSum (V.galC p σ, W.galC p σ) :=
  map_glSum _ _ _

lemma sum_sys (W : Vertex K J) (S : Set Nat.Primes) :
    (V.sum W).sys S = (V.sys S).sum (W.sys S) :=
  RSys.ext rfl (funext fun _ => sum_galC _ _ _ _)

@[simp]
lemma copies_galC (p : Nat.Primes) (σ : GK K) :
    (V.copies J).galC p σ = glCopies J (V.galC p σ) :=
  map_glCopies _ _ _

end OAI.NumberTheory.Transcendence.Drive.Vertex
