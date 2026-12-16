module
public import OAI.NumberTheory.Transcendence.Tensor.Diagonal.DiskBasic

/-!
# Substitution in panels

Choose disjoint connected windows in a panel and list the cut darts of
each window in an order satisfying the `Map.OpenLift` property (availability
of such an order is dealt with elsewhere). We show the map resulting from
replacing such windows by disks with corresponding boundary again satisfies
the disk identity. We work with a named family of windows and fixed wiring.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

structure Window (b k : ℕ) where
  V : Type
  finite : Finite V
  nonempty : Nonempty V
  G : Map V
  conn : G.Preconn
  stub : Fin k → Dart V
  inj : Function.Injective stub
  fixed (s : Fin k) : G.flip (stub s) = stub s
  terminal : V → Option (Fin b)
  term_fixed (v : V) (h : terminal v ≠ none) : G.flip (v,0) = (v,0)
  sep (v : V) (h : terminal v ≠ none) : (v,0) ∉ Set.range stub

namespace Window
open Map

attribute [instance] finite nonempty

variable {b : ℕ}

section
variable {k : ℕ}

inductive Subs (old : Window b k) : Window b k → Prop
  | refl : Subs old old
  | replace (newW : Window b k)
      (emptyOld : ∀ v, old.terminal v = none)
      (emptyNew : ∀ v, newW.terminal v = none)
      (lift : old.G.OpenLift (List.ofFn old.stub))
      (disk : newW.G.Disk (List.ofFn newW.stub)) : Subs old newW


private structure Admissible (W : Window b k) (x : Fin b → Plane)
    (u : Dart W.V → Plane) : Prop where
  sum (v : W.V) : ∑ p, u (v,p) = 0
  neg (d : Dart W.V) (hd : d ∉ Set.range W.stub)
      (hn : d.2 = 0 → W.terminal d.1 = none) : u (W.G.flip d) = -u d
  val (v : W.V) (t : Fin b) (ht : W.terminal v = some t) : u (v,0) = x t

private theorem admissible_iff {W : Window b k} (h : ∀ v, W.terminal v = none)
    {x : Fin b → Plane} {u : Dart W.V → Plane} :
    W.Admissible x u ↔ W.G.Flow (List.ofFn W.stub) u := by
  refine ⟨fun hu => ⟨hu.sum, fun d hd => hu.neg d ?_ (fun _ => h _)⟩, ?_⟩
  · simpa using hd
  · intro hu
    refine ⟨hu.sum, fun d hd _ => hu.neg d ?_, ?_⟩
    · simpa using hd
    · simp [h]


private theorem Subs.pull {old newW : Window b k} (h : Subs old newW)
    {x : Fin b → Plane} {u : Dart newW.V → Plane} (hu : newW.Admissible x u) :
    ∃ u', old.Admissible x u' ∧
      (∀ s, u' (old.stub s) = u (newW.stub s)) ∧ totalArea u' = totalArea u := by
  cases h with
  | refl => exact ⟨_, hu, fun _ => rfl, rfl⟩
  | replace _ h₁ h₂ lift disk =>
    have h := (admissible_iff h₂).mp hu
    rw [disk _ h]
    have hs := h.boundary_sum (List.nodup_ofFn.mpr newW.inj) (by simp [newW.fixed])
    obtain ⟨v, hv, he, ha⟩ := lift _ (by simp) hs
    refine ⟨v, (admissible_iff h₁).mpr hv, ?_, ha⟩
    rw [List.map_ofFn, List.map_ofFn] at he
    exact congrFun (List.ofFn_injective he)

theorem Subs.exists_iff {old newW : Window b k} (h : Subs old newW) (t : Fin b) :
    (∃ v, newW.terminal v = some t) ↔ (∃ v, old.terminal v = some t) := by
  cases h with
  | refl => rfl
  | replace _ h₁ h₂ => simp [h₁, h₂]

theorem Subs.unique {old newW : Window b k} (h : Subs old newW) {t : Fin b}
    (ht : ∀ v w, old.terminal v = some t → old.terminal w = some t → v = w) :
    ∀ v w, newW.terminal v = some t → newW.terminal w = some t → v = w := by
  cases h with
  | refl => exact ht
  | replace _ _ h₂ => simp [h₂]

end


variable {I : Type} {k : I → ℕ}
    (W : ∀ i, Window b (k i))
    (φ : (Σ i, Fin (k i)) → (Σ i, Fin (k i))) (hinv : Function.Involutive φ)

def glue : Map (Σ i, (W i).V) :=
  Map.join (fun i => (W i).G) (fun i => (W i).stub)
    (fun i => (W i).inj) (fun i => (W i).fixed) φ hinv

def terminals (v : Σ i, (W i).V) : Option (Fin b) :=
  (W v.1).terminal v.2

abbrev embedStub := Map.embedStub fun i => (W i).stub

theorem flip_stub (s : Σ i, Fin (k i)) :
    (glue W φ hinv).flip (embedStub W s) = embedStub W (φ s) :=
  Map.join_flip_stub ..

theorem flip_other (i : I) (d : Dart (W i).V) (hd : d ∉ Set.range (W i).stub) :
    (glue W φ hinv).flip (embedDart i d) = embedDart i ((W i).G.flip d) :=
  Map.join_flip_other _ _ _ _ _ _ _ _ hd

theorem flip_term (v : Σ i, (W i).V) (hv : terminals W v ≠ none) :
    (glue W φ hinv).flip (v,0) = (v,0) := by
  obtain ⟨i,v⟩ := v
  exact (flip_other W φ hinv i _ ((W i).sep v hv)).trans (by rw [(W i).term_fixed v hv])

theorem glue_preconn_iff :
    (glue W φ hinv).Preconn ↔ ∀ i j, WiringReach φ i j :=
  Map.join_preconn_iff _ _ _ _ _ _ (fun i => (W i).conn)

private theorem flow_iff (r : Fin b → Σ i, (W i).V)
    (each : ∀ t, ∃! v, terminals W v = some t) (hr : ∀ t, terminals W (r t) = some t)
    (u : Dart (Σ i, (W i).V) → Plane) (x : Fin b → Plane) :
    ((glue W φ hinv).Flow (List.ofFn fun t => (r t, 0)) u ∧
      (fun t => u (r t,0)) = x) ↔
    ((∀ i, (W i).Admissible x (u ∘ embedDart (V := fun i => (W i).V) i)) ∧
      ∀ s, u (embedStub W (φ s)) = -u (embedStub W s)) := by
  have hb : ∀ d : Dart (Σ i, (W i).V), d ∈ List.ofFn (fun t => (r t, 0)) ↔
      d.2 = 0 ∧ terminals W d.1 ≠ none := by
    rintro ⟨v, p⟩
    simp only [List.mem_ofFn, Prod.ext_iff]
    refine ⟨?_, fun ⟨hp, hv⟩ => ?_⟩
    · rintro ⟨t, rfl, rfl⟩
      simp [hr]
    · obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.mp hv
      exact ⟨t, (each t).unique (hr t) ht, hp.symm⟩
  have hs : ∀ s, embedStub W s ∉ List.ofFn (fun t => (r t, 0)) := by
    rintro ⟨i, s⟩ h
    obtain ⟨h0, hn⟩ := (hb _).mp h
    exact (W i).sep _ hn ⟨s, Prod.ext rfl h0⟩
  constructor
  · rintro ⟨hf, rfl⟩
    refine ⟨fun i => ⟨fun v => hf.sum ⟨i, v⟩, fun d hd hn => ?_, fun v t ht => ?_⟩, fun s => ?_⟩
    · simpa [flip_other W φ hinv i d hd] using
        hf.neg (embedDart i d) (by simpa [hb, terminals] using hn)
    · simp [← (each t).unique (y₁ := ⟨i, v⟩) ht (hr t)]
    · simpa [flip_stub] using hf.neg _ (hs s)
  · rintro ⟨ha, hst⟩
    refine ⟨⟨fun v => (ha v.1).sum v.2,
      stub_cases (fun i => (W i).stub) (fun s _ => ?_) fun i d hd hn => ?_⟩, ?_⟩
    · rw [flip_stub, hst]
    · rw [flip_other W φ hinv i d hd]
      exact (ha i).neg d hd fun h0 => by simpa [hb, h0, terminals] using hn
    · exact funext fun t => (ha (r t).1).val _ t (hr t)

variable {W φ hinv}

/-- Simultaneously replacing windows preserves the panel condition. -/
theorem glue_subs [Finite I] {W' : ∀ i, Window b (k i)}
    (h : ∀ i, (W i).Subs (W' i))
    (hp : (glue W φ hinv).Panel (terminals W)) :
    (glue W' φ hinv).Panel (terminals W') := by
  have each (t : Fin b) : ∃! v, terminals W' v = some t := by
    obtain ⟨⟨i, v⟩, hv, hu⟩ := hp.each t
    obtain ⟨w, hw⟩ := ((h i).exists_iff t).mpr ⟨v, hv⟩
    refine ⟨⟨i, w⟩, hw, fun ⟨j, y⟩ hy => ?_⟩
    obtain ⟨x, hx⟩ := ((h j).exists_iff t).mp ⟨y, hy⟩
    obtain rfl : j = i := congrArg Sigma.fst (hu ⟨j, x⟩ hx)
    exact congrArg _ ((h j).unique (fun a b ha hb => by
      simpa using (hu ⟨j, a⟩ ha).trans (hu ⟨j, b⟩ hb).symm) y w hy hw)
  refine ⟨by simpa [glue_preconn_iff] using hp.preconn, each, flip_term _ _ _, fun r hr u hu => ?_⟩
  obtain ⟨hlocal, hwire⟩ := (flow_iff W' φ hinv r each hr u _).mp ⟨hu, rfl⟩
  choose v hadm hstub harea using fun i => (h i).pull (hlocal i)
  obtain ⟨hu', hx⟩ := (flow_iff W φ hinv hp.root hp.each hp.terminal_root
    (fun d => v d.1.1 (d.1.2, d.2)) _).mpr
      ⟨hadm, fun s => (hstub _ _).trans ((hwire s).trans (congrArg _ (hstub _ _).symm))⟩
  have := Fintype.ofFinite I
  rw [totalArea_sigma, ← Finset.sum_congr rfl fun i _ => harea i]
  refine (totalArea_sigma (fun d : Dart (Σ i, (W i).V) => v d.1.1 (d.1.2, d.2))).symm.trans ?_
  rw [hp.disk _ hu', List.map_ofFn, List.map_ofFn]
  exact congrArg (area ∘ List.ofFn) hx

end Window
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
