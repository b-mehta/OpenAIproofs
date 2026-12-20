module

public import OAI.NumberTheory.Vojta.Geometry.Logarithmic.CanonicalComparison
public import OAI.NumberTheory.Vojta.Geometry.Logarithmic.Cotangent
public import OAI.NumberTheory.Vojta.Geometry.Logarithmic.LocalFormula
public import OAI.NumberTheory.Vojta.Geometry.Birational.IsomorphismLocus
public import OAI.NumberTheory.Vojta.Geometry.LineBundle.Positivity
import OAI.NumberTheory.Transcendence.Geo.Ideal.Decompose
import Mathlib.AlgebraicGeometry.PullbackCarrier

/-!
# Comparison section of log canonical lines

For a map p between smooth schemes of equal constant dimension over a
field, with normal crossings boundary D on target and E on source, such
that E contains the inverse image of D, we obtain a section s of

  logCanonical(E) / p* logCanonical(D),

uniquely specified by p*σD · s = σE · J(p), where σ denotes boundary section
and J(p) denotes Jacobian. Indeed p*σD is regular (nonzerodivisor) since E is
a divisor. For divisibility it suffices to see p*σD divides σE · vol(p*z)
for any tuple z from target; check this étale locally, reducing to the SNC
case. There each pulled-back chart coordinate is a unit times a monomial in the
chart coordinates upstairs (`SNCN.exists_monomial`), and `prod_dvd_det` gives the
divisibility of the Jacobian determinant. In the case of exact inverse image, σE divides p*σD,
so s is invertible wherever p is étale.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence

namespace OAI.NumberTheory.Vojta.Geometry

variable {X Y : Scheme.{0}} {p : Y ⟶ X} {D : Set X} {E : Set Y}

lemma dvd_of_mapOs_dvd (p : Y ⟶ X) [Flat p] (y : Y) {a b : X.Os (p y)}
    (h : p.mapOs y a ∣ p.mapOs y b) : a ∣ b := by
  let := (p.mapOs y).toAlgebra
  have : Module.FaithfullyFlat (X.Os (p y)) (Y.Os y) := p.faithfullyFlat_mapOs y
  rw [← Ideal.mem_span_singleton,
    ← (Ideal.span {a}).comap_map_eq_self_of_faithfullyFlat (B := Y.Os y),
    Ideal.mem_comap, Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton]
  exact h

lemma boundarySection_comap (p : Y ⟶ X) [Smooth p] (hc : (boundaryIdeal D).IsCartier)
    (y : Y) :
    Associated (p.rawMap (boundarySection D) y) (boundarySection (p ⁻¹' D) y) := by
  have h := (cuts_boundary hc).comap p
  rw [← boundaryIdeal_comap] at h
  have hc' := isCartier_boundaryIdeal_comap p hc
  obtain ⟨u, _, e⟩ := h.exists_iso (cuts_boundary hc') hc'
  rw [← e, Pi.mul_apply]
  exact associated_mul_unit_right _ _ (Pi.isUnit_iff.mp u.isUnit y)

section

open KaehlerDifferential

lemma good_mul {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] {n : ℕ}
    (v : Fin n → A) (b : Module.Basis (Fin n) A Ω[A⁄R]) {x y : A}
    (hx : ∀ j, ∃ c, b.repr (KaehlerDifferential.D R A x) j * v j = x * c)
    (hy : ∀ j, ∃ c, b.repr (KaehlerDifferential.D R A y) j * v j = y * c) :
    ∀ j, ∃ c, b.repr (KaehlerDifferential.D R A (x * y)) j * v j = x * y * c := by
  intro j
  obtain ⟨c, hc⟩ := hx j
  obtain ⟨d, hd⟩ := hy j
  refine ⟨c + d, ?_⟩
  rw [Derivation.leibniz, map_add, map_smul, map_smul, Finsupp.add_apply,
    Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul, add_mul, mul_assoc,
    mul_assoc, hc, hd]
  ring

/-- If each `t i` is a unit times a monomial in `v`, and `D v` is a basis, then
`∏ t` divides `∏ v` times the determinant of `D t`. -/
lemma prod_dvd_det {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] {n : ℕ}
    (v : Fin n → A) (b : Module.Basis (Fin n) A Ω[A⁄R]) (hb : ∀ j, b j = KaehlerDifferential.D R A (v j))
    (t : Fin n → A) (ht : ∀ i, ∃ (u : Aˣ) (a : Fin n → ℕ), t i = u * ∏ j, v j ^ a j) :
    (∏ i, t i) ∣ (∏ j, v j) * b.det (KaehlerDifferential.D R A ∘ t) := by
  have hv (i : Fin n) : ∀ j, ∃ c, b.repr (KaehlerDifferential.D R A (v i)) j * v j = v i * c := by
    intro j
    refine ⟨b.repr (KaehlerDifferential.D R A (v i)) j, ?_⟩
    rw [← hb, b.repr_self, Finsupp.single_apply]
    split_ifs with h
    · rw [h]; ring
    · ring
  have hg (i : Fin n) : ∀ j, ∃ c, b.repr (KaehlerDifferential.D R A (t i)) j * v j = t i * c := by
    obtain ⟨u, a, e⟩ := ht i
    rw [e]
    refine good_mul v b (fun j => ⟨(u⁻¹ : Aˣ) * b.repr (KaehlerDifferential.D R A u) j * v j, ?_⟩) ?_
    · rw [← mul_assoc, ← mul_assoc, Units.mul_inv, one_mul]
    · refine Finset.prod_induction _ (fun x => ∀ j, ∃ c, b.repr (KaehlerDifferential.D R A x) j * v j = x * c)
        (fun x y => good_mul v b) (fun j => ⟨0, by simp⟩) (fun j _ => ?_)
      induction a j with
      | zero => exact fun j => ⟨0, by simp⟩
      | succ m ih => rw [pow_succ]; exact good_mul v b ih (hv j)
  choose C hC using hg
  have e : Matrix.diagonal v * b.toMatrix (KaehlerDifferential.D R A ∘ t) =
      Matrix.of (fun j i => C i j) * Matrix.diagonal t := by
    ext j i
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.of_apply, b.toMatrix_apply,
      Function.comp_apply, mul_comm, hC, mul_comm]
  refine ⟨(Matrix.of (fun j i => C i j)).det, ?_⟩
  have := congrArg Matrix.det e
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal] at this
  rw [b.det_apply, this, mul_comm]

end

variable {K : Type} [Field K] {f : X ⟶ Sp K} {g : Y ⟶ Sp K} {n : ℕ}

namespace SNCN

open Prelog LogSch

/-- A germ invertible off an SNC boundary is a unit times a monomial in log chart
coordinates. -/
lemma exists_monomial (k : SNCN g E n) {y : Y} {v : Fin n → Y.Os y}
    (cv : IsLogChart g E y v) (a : (boundaryStalk E y).M) :
    ∃ (u : (Y.Os y)ˣ) (e : Fin n → ℕ), (boundaryStalk E y).α a = u * ∏ j, v j ^ e j := by
  obtain ⟨m, hm, hmv⟩ := cv.freeGenerators k.snc.nc
  obtain ⟨l, u, hl⟩ := (IsFreeChart.strict hm).assoc_surj ((boundaryStalk E y).toAssoc.map a)
  have e := congrArg (boundaryStalk E y).assoc.α hl
  rw [map_mul, α_toAssoc, α_toAssoc, IsLog.α_unit, (freeChart m).comm] at e
  refine ⟨u, l.toAdd, ?_⟩
  rw [e, mul_comm]
  simp only [RingHom.id_apply, FreeM.lift_fintype, Function.comp_apply, hmv]
  rfl

/-- Pulled-back boundary equations divide the boundary equation times the volume. -/
lemma boundary_dvd (h : SNCN f D n) (k : SNCN g E n)
    (w : p ≫ f = g) (s : Set.MapsTo p Eᶜ Dᶜ)
    (y : Y) (z : Fin n → X.Os (p y)) :
    p.mapOs y (boundarySection D (p y)) ∣
      boundarySection E y * k.dim.volume y (p.mapOs y ∘ z) := by
  obtain ⟨x, cx⟩ := h.snc.exists_logChart (p y) (h.dim.rdim _)
  obtain ⟨v, cv⟩ := k.snc.exists_logChart y (k.dim.rdim _)
  let := (g.spOs y).toAlgebra
  obtain ⟨b, c, -, hb⟩ := k.dim.volume_det y
  have hcv := (Sp.chart_iff.mp cv.chart).2
  rw [g.pt_ptOs_sp, Sp.toRingHom_pt] at hcv
  change (algebraMap K (Y.Os y)).FormalChart v at hcv
  obtain ⟨mx, -, hmx⟩ := cx.freeGenerators h.snc.nc
  let φ : (boundaryStalk D (p y)).Hom (boundaryStalk E y) (p.mapOs y) :=
    (divisorialMap p s).log.stalk y
  have hd := prod_dvd_det v hcv.basis hcv.basis_apply (p.mapOs y ∘ x) fun i => by
    obtain ⟨u, e, he⟩ := k.exists_monomial cv (φ.map (mx i))
    refine ⟨u, e, ?_⟩
    rw [Function.comp_apply, ← hmx i, ← he, φ.comm]
  have key : p.mapOs y (boundarySection D (p y)) ∣
      boundarySection E y * k.dim.volume y (p.mapOs y ∘ x) := by
    refine ((cx.associated h.snc.nc.isCartier).map (p.mapOs y)).dvd.trans ?_
    rw [map_prod]
    refine hd.trans ?_
    rw [hb, congrFun (congrArg DFunLike.coe
      (AlternatingMap.eq_smul_basis_det hcv.basis b.det)) _]
    exact mul_dvd_mul (cv.associated k.snc.nc.isCartier).symm.dvd
      (Dvd.intro_left (c * b.det hcv.basis) (by simp [mul_assoc]))
  rw [h.dim.volume_pull k.dim w, ← mul_assoc] at key ⊢
  exact dvd_mul_of_dvd_left
    ((((h.dim.volume_chart cx.chart).map (p.mapOs y))).dvd_mul_right.mp key) _

end SNCN

/-- NC and smooth of constant relative dimension n. -/
structure NCN (f : X ⟶ Sp K) (D : Set X) (n : ℕ) : Prop where
  nc : NC f D
  dim : SmoothN f n

namespace NCN

open CategoryTheory.Limits

lemma exists_split (h : NCN f D n) (k : NCN g E n) (p : Y ⟶ X) (y : Y) :
    ∃ (X' Y' : Scheme.{0}) (i : X' ⟶ X) (j : Y' ⟶ Y) (q : Y' ⟶ X'),
      Etale i ∧ Etale j ∧ j ≫ p = q ≫ i ∧ y ∈ Set.range j ∧
      SNCN (i ≫ f) (i ⁻¹' D) n ∧ SNCN (j ≫ g) (j ⁻¹' E) n := by
  obtain ⟨Y₁, b, _, ⟨y₁, rfl⟩, hy⟩ := k.nc y
  obtain ⟨X', i, _, ⟨x', e⟩, hx⟩ := h.nc ((b ≫ p) y₁)
  obtain ⟨y', _, rfl⟩ := Scheme.Pullback.exists_preimage_pullback x' y₁ e
  refine ⟨X', _, i, pullback.snd i (b ≫ p) ≫ b, pullback.fst i (b ≫ p), inferInstance,
    inferInstance, by rw [Category.assoc, pullback.condition], ⟨y', rfl⟩,
    ⟨hx, h.dim.precomp _⟩, ?_, k.dim.precomp _⟩
  rw [Category.assoc]
  exact hy.precomp (pullback.snd i (b ≫ p))

lemma volume_dvd (h : NCN f D n) (k : NCN g E n) (w : p ≫ f = g)
    (s : Set.MapsTo p Eᶜ Dᶜ) (y : Y) (z : Fin n → X.Raw) :
    p.rawMap (boundarySection D) y ∣ boundarySection E y *
      k.dim.volume y (fun a => p.rawMap (z a) y) := by
  obtain ⟨X', Y', i, j, q, _, _, e, ⟨u, rfl⟩, h', k'⟩ := h.exists_split k p y
  have w' : q ≫ i ≫ f = j ≫ g := by rw [← Category.assoc, ← e, Category.assoc, w]
  have s' : Set.MapsTo q (j ⁻¹' E)ᶜ (i ⁻¹' D)ᶜ := by
    intro v hv
    change (q ≫ i) v ∈ Dᶜ
    rw [← e]
    exact s (x := j v) hv
  have comm (t : X.Raw) : j.mapOs u (p.rawMap t (j u)) =
      q.mapOs u (i.rawMap t (q u)) := by
    have eq : (j ≫ p).rawMap t u = (q ≫ i).rawMap t u := by rw [e]
    rw [Scheme.Hom.comp_rawMap, Scheme.Hom.comp_rawMap] at eq
    exact eq
  apply dvd_of_mapOs_dvd j u
  rw [comm, map_mul]
  refine dvd_trans ((boundarySection_comap i h.nc.isCartier _).map _).dvd ?_
  refine dvd_trans (SNCN.boundary_dvd h' k' w' s' _ (fun a => i.rawMap (z a) (q u)))
    (mul_dvd_mul (boundarySection_comap j k.nc.isCartier u).symm.dvd ?_)
  refine dvd_trans ?_ (k.dim.volume_etale k'.dim rfl (j.etaleAt u) _).symm.dvd
  exact dvd_of_eq (congrArg (k'.dim.volume u) (funext fun a => (comm (z a)).symm))

variable (h : NCN f D n) (k : NCN g E n)

lemma jacobian_dvd (w : p ≫ f = g) (s : Set.MapsTo p Eᶜ Dᶜ) (y : Y) :
    p.rawMap (boundarySection D) y ∣ boundarySection E y * h.dim.jacobian k.dim w y := by
  obtain ⟨z, c⟩ := h.dim.exists_chart (p y)
  choose t _ e using fun a => X.exists_regAt (z a)
  obtain rfl : z = fun a => t a (p y) := (funext e).symm
  refine dvd_trans ?_ (associated_mul_unit_right _ _
    ((h.dim.volume_chart c).map (p.mapOs y))).symm.dvd
  rw [mul_assoc, ← h.dim.volume_pull k.dim w]
  exact h.volume_dvd k w s y t

open scoped nonZeroDivisors

include h k in
lemma regular_pull (s : Set.MapsTo p Eᶜ Dᶜ) (y : Y) :
    p.rawMap (boundarySection D) y ∈ (Y.Os y)⁰ := by
  have := k.dim.smooth
  have := LocallyOfFiniteType.isLocallyNoetherian g
  have hc := (cuts_boundary h.nc.isCartier).comap p
  refine hc.regular (k.nc.isCartier.of_support_le ?_ (fun _ => ⟨_, hc.stalk _⟩)) y
  intro u hu
  rw [mem_support_comap, mem_support_boundaryIdeal h.nc.isClosed] at hu
  rw [mem_support_boundaryIdeal k.nc.isClosed]
  by_contra hn
  exact s hn hu

lemma exists_discrepancy (w : p ≫ f = g) (s : Set.MapsTo p Eᶜ Dᶜ) :
    ∃ t : Y.Raw, (logCanonical g E / p.lineMap (logCanonical f D)).Reg t ∧
      p.rawMap (boundarySection D) * t = boundarySection E * h.dim.jacobian k.dim w := by
  choose t e using h.jacobian_dvd k w s
  have eq : p.rawMap (boundarySection D) * t = boundarySection E * h.dim.jacobian k.dim w :=
    funext fun y => (e y).symm
  refine ⟨t, ((cuts_boundary h.nc.isCartier).comap p).reg.div (h.regular_pull k s) ?_, eq⟩
  rw [eq, logCanonical, logCanonical, map_mul, ← div_div, mul_div_cancel,
    mul_comm (canonical g), mul_div_assoc]
  exact (cuts_boundary k.nc.isCartier).reg.mul (h.dim.reg_jacobian k.dim w)

open Scheme.IdealSheafData

include h k in
lemma discrepancy (w : p ≫ f = g) (e : E = p ⁻¹' D) :
    ∃ t : Y.Raw,
      (logCanonical g E / p.lineMap (logCanonical f D)).Reg t ∧
      ∀ y, p.EtaleAt y → IsUnit (t y) := by
  subst E
  obtain ⟨t, ht, eq⟩ := h.exists_discrepancy k w (fun _ h => h)
  refine ⟨t, ht, fun y hp => ?_⟩
  have hle : (boundaryIdeal D).comap p ≤ boundaryIdeal (p ⁻¹' D) :=
    le_boundaryIdeal_iff.mpr fun y hy => (mem_support_comap _ _ _).mpr
      ((mem_support_boundaryIdeal h.nc.isClosed).mpr hy)
  have hc := cuts_boundary k.nc.isCartier
  obtain ⟨u, hu⟩ := (hc.dvd_iff ((cuts_boundary h.nc.isCartier).comap p) y).mpr (stalk_mono hle y)
  have e : u * t y = h.dim.jacobian k.dim w y :=
    (mul_cancel_left_mem_nonZeroDivisors (hc.regular k.nc.isCartier y)).mp (by
      rw [← mul_assoc, ← hu]
      exact congrFun eq y)
  exact (IsUnit.mul_iff.mp (e.symm ▸ h.dim.isUnit_jacobian k.dim w hp)).2

end NCN

lemma etaleAt_of_mem_isoLocus {y : Y} (h : p y ∈ isoLocus p) : p.EtaleAt y := by
  apply Scheme.Hom.EtaleAt.of_open (f := (p ⁻¹ᵁ isoLocus p).ι) (x := ⟨y, h⟩)
  rw [← morphismRestrict_ι]
  exact Scheme.Hom.etaleAt _ _

/-- For a birational map with SNC total transform of an NC boundary, the log canonical
line upstairs over the pullback of the one downstairs is effective. -/
lemma NC.eff_discrepancy [Smooth f] [PreconnectedSpace X] [IsIntegral Y] [IsSeparated p]
    (h : NC f D) (k : SNC (p ≫ f) (p ⁻¹' D)) (hp : Birat p) :
    Eff (logCanonical (p ≫ f) (p ⁻¹' D) / p.lineMap (logCanonical f D)) := by
  have := k.smooth
  obtain ⟨y, hy⟩ := hp.dense_preimage_isoLocus.nonempty
  have hy := etaleAt_of_mem_isoLocus hy
  obtain ⟨n, e⟩ := constRdim f
  obtain ⟨m, d⟩ := constRdim (p ≫ f)
  have hn : SmoothN f n := ⟨inferInstance, e⟩
  obtain ⟨z, c⟩ := hn.exists_chart (p y)
  obtain rfl : m = n := (d y).symm.trans ((c.precomp hy).rdim.trans (by simp))
  obtain ⟨t, ht, hu⟩ := NCN.discrepancy ⟨h, hn⟩ ⟨k.nc, inferInstance, d⟩ rfl rfl
  exact ⟨t, ht, y, hu y hy⟩

end OAI.NumberTheory.Vojta.Geometry
