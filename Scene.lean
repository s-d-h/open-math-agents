import Wheel
namespace PowerEight.Fan.FanPrime
open PowerEight.Fan.Bound Mirror

variable {m t : ℤ} {p : ℕ} {v w : Vec}
namespace Wheel
variable {F : Wheel}

lemma Sound.next_inj (s : F.Sound p) {a b d : ℕ}
    (x : a≤p) (y : b≤p) (h : d<3) (e : F.next a d=F.next b d) : a=b := by
  let f : Fin (p+1) → Fin (p+1) := fun i =>
    ⟨F.next i d,Nat.lt_succ_of_le (s.edges _ (Nat.le_of_lt_succ i.isLt) _ h).1⟩
  have g : Function.Surjective f := by
    intro i
    have t := s.edges _ (Nat.le_of_lt_succ i.isLt) _ h
    exact ⟨⟨F.prev i d,Nat.lt_succ_of_le t.2.2.1⟩,Fin.ext t.2.2.2.1⟩
  have j := (Finite.injective_iff_surjective).mpr g
  exact congrArg Fin.val (j (a₁:=⟨a,Nat.lt_succ_of_le x⟩) (a₂:=⟨b,Nat.lt_succ_of_le y⟩)
    (Fin.ext e))

/-- A putative counterexample together with an available prime. -/
structure Scene (F : Wheel) (p : ℕ) (m t : ℤ) where
  ok : F.Sound p
  ht : t%3≠0
  bad : AllBad m t
  k : ZMod p
  square : k^2+(m:ZMod p)=0

namespace Scene
variable (A : Scene F p m t)

structure Site (A : Scene F p m t) where
  v : Vec
  i : ℕ
  fr : Fr m t v
  label : F.Label p i v

lemma Site.eq {A : Scene F p m t} {x y : A.Site} (v : x.v=y.v) (i : x.i=y.i) :
    x=y := by cases x;cases y;congr

instance : Finite A.Site := by
  let B := Set.Icc (-m) m
  let z : A.Site → B × B × B × Fin (p+1) := fun x => by
    have h (u : ℤ) (e : u^2 ≤ m) : u ∈ B := by
      have a := Int.le_self_sq u
      have b := Int.le_self_sq (-u)
      rw [neg_sq] at b
      exact ⟨by omega,by omega⟩
    have n := x.fr.norm
    have a := sq_nonneg x.v.x
    have b := sq_nonneg x.v.y
    have c := sq_nonneg x.v.z
    exact (⟨_,h x.v.x (by omega)⟩,⟨_,h x.v.y (by omega)⟩,⟨_,h x.v.z (by omega)⟩,
      ⟨x.i,Nat.lt_succ_of_le x.label.1⟩)
  have _ : Finite B := Set.finite_Icc _ _
  apply Finite.of_injective z
  intro x y e
  simp only [z,Prod.mk.injEq,Fin.mk.injEq] at e
  apply Site.eq _ e.2.2.2
  have aux : ∀ v w : Vec, v.x=w.x → v.y=w.y → v.z=w.z → v=w := by
    rintro ⟨a,b,c⟩ ⟨u,v,w⟩ r s t
    exact Vec.mk.injEq .. |>.mpr ⟨r,s,t⟩
  exact aux _ _ (congrArg Subtype.val e.1) (congrArg Subtype.val e.2.1) (congrArg Subtype.val e.2.2.1)

noncomputable def flow : Flow m t := generate m t A.ht

noncomputable def shift (x : A.Site) : A.Site :=
  ⟨A.flow.f x.v,F.next x.i (A.flow.d x.v).val,(A.flow.full _ x.fr).1,
    A.ok.advance (A.flow.full _ x.fr).2 x.label⟩

noncomputable def digit (x : A.Site) := A.flow.d x.v

lemma goes (x : A.Site) : forward (A.digit x) x.v (A.shift x).v := (A.flow.full _ x.fr).2

lemma inj : Function.Injective A.shift := by
  intro x y e
  have g := A.goes y
  rw [← e] at g
  obtain ⟨d,v⟩ := left_unique A.ht x.fr (A.shift x).fr y.fr (A.goes x) g
  apply Site.eq v
  apply A.ok.next_inj x.label.1 y.label.1 (A.digit y).isLt
  rw [← d]
  have h : F.next x.i (A.digit x).val = F.next y.i (A.digit y).val := congrArg Site.i e
  rwa [← d] at h

lemma covers (f : Fr m t v) : ∃ x : A.Site, x.v=v := by
  obtain ⟨i,_,a,_⟩ := A.ok.cover f A.square
  exact ⟨⟨v,i,f,a⟩,rfl⟩

lemma another (k : A.k≠0) (x : A.Site) : ∃ y : A.Site, x.v=y.v ∧ y.i≠x.i := by
  obtain ⟨i,j,a,b,l⟩ := A.ok.cover x.fr A.square
  by_cases h : i=x.i
  · exact ⟨⟨x.v,j,x.fr,b⟩,rfl,h ▸ (l k).symm⟩
  exact ⟨⟨x.v,i,x.fr,a⟩,rfl,h⟩
#print axioms inj
#print axioms covers
#print axioms another

noncomputable def twin (x : A.Site) : A.Site :=
  let u := A.ok.rotate x.fr x.label
  ⟨u.choose,F.inv x.i,u.choose_spec.1,(A.ok.inverse x.label u.choose_spec.2).1⟩

lemma rotate (x : A.Site) : act (F.mat x.i) x.v=sm p (A.twin x).v :=
  (A.ok.rotate x.fr x.label).choose_spec.2

lemma twin_next (x : A.Site) :
    (A.shift (A.twin x)).v=(A.twin (A.shift x)).v ∧
    (A.digit (A.twin x)).val=F.side x.i (A.digit x).val := by
  have h := A.ok.image_forward x.label.1 (A.goes x) (A.rotate x) (A.rotate (A.shift x))
  have e := right_unique A.ht (A.twin x).fr (A.shift (A.twin x)).fr (A.twin (A.shift x)).fr
    (A.goes (A.twin x)) h
  exact ⟨e.2,congrArg Fin.val e.1⟩

lemma next_eq {x y : A.Site} (h : x.v=y.v) : (A.shift x).v=(A.shift y).v :=
  congrArg A.flow.f h

lemma flat (r : A.Site → ℕ) (h : ∀ x, r x ≤ r (A.shift x)) (x : A.Site) :
    r x=r (A.shift x) := by
  classical
  let _ := Fintype.ofFinite A.Site
  let e := Equiv.ofBijective A.shift A.inj.bijective_of_finite
  have g : ∑ y, r (A.shift y)=∑ y, r y := Equiv.sum_comp e r
  apply (h x).eq_or_lt.resolve_right
  intro a
  exact (ne_of_lt (Finset.sum_lt_sum (s:=Finset.univ) (fun y _ => h y)
    ⟨x,Finset.mem_univ _,a⟩)) g.symm

noncomputable def sector (x : A.Site) :=
  (region_bad (A.bad _ x.fr)).choose.val

lemma sector_eq {x y : A.Site} (h : x.v=y.v) : A.sector x=A.sector y := by
  unfold sector
  congr 2;rw [h]

lemma sector_lt (x : A.Site) : A.sector x<8 :=
  (region_bad (A.bad _ x.fr)).choose.isLt

lemma sector_in (x : A.Site) : InCone x.v (regions (A.sector x)) :=
  (region_bad (A.bad _ x.fr)).choose_spec

#print axioms twin_next
#print axioms flat

/-- An arbitrary finite coloring of the sites that carries a short axis on
each edge already contradicts a large squarefree norm. Multiple sectors may
share this axis. -/
theorem short (sf : Squarefree m) (big : 1000000 < m)
    (u r : A.Site → Vec) (smol : ∀ x, N (u x)≤1000000)
    (unit : ∀ x, dot (u x) (r x)=1)
    (rot : ∀ x, act (tr3 (A.digit x).val) (u x)=sm 3 (u (A.shift x)))
    (x : A.Site) : False := by
  let P := fun v w => ∃ y : A.Site, v=y.v ∧ w=u y
  have h : Carries P := by
    rintro v w ⟨y,rfl,rfl⟩
    exact ⟨A.digit y,_,_,⟨A.shift y,rfl,rfl⟩,A.goes y,rot y⟩
  have j := parallel h (show P x.v (u x) from ⟨x,rfl,rfl⟩) (unit x)
  have e : N x.v=m := by simpa only [N,dot,sq] using x.fr.norm
  rw [j, show ∀ (z : ℤ) (b : Vec), N (sm z b)=z^2*N b by intros;simp only [N,dot,sm]; ring] at e
  have q := sf (dot x.v (r x)) ⟨N (u x),by rw [←sq,e]⟩
  have a := smol x
  rcases Int.isUnit_iff.mp q with b|b <;> rw [b] at e <;> norm_num at e <;> omega

#print axioms short
end Scene
end Wheel
end PowerEight.Fan.FanPrime
