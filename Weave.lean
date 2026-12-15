import Def11

namespace PowerEight.Fan.Lane.Weave
open Grid

/-! The signs below give exact commuting squares for the two primes.
Every 5-edge is involutive. Reversing the 3-walk amounts to reflecting z. -/
def X (d : ℕ) := if d=2 then flipSign (rot d) else rot d
def alt (i : ℕ) := i=1 ∨ 4 ≤ i
instance (i : ℕ) : Decidable (alt i) := by unfold alt;infer_instance
def Y (i : ℕ) := if alt i then flipSign (r5 (i+1)) else r5 (i+1)
def salt (d i : ℕ) := (0x249a80cc22acd804b440a2e >>> (5*(d*6+i))) % 32
def across (d i : ℕ) := salt d i % 4
def down (d i : ℕ) := salt d i / 4
def xmirror (d : ℕ) := if d=0 then 0 else 3-d
def ymirror (i : ℕ) := (0x234501 >>> (4*i))%16
def yturn (i : ℕ) := (0x452310 >>> (4*i))%16

theorem squares : ∀ d : Fin 3, ∀ i : Fin 6,
    across d i < 3 ∧ down d i < 6 ∧
    comp (Y (down d i)) (X d) = comp (X (across d i)) (Y i) ∧
    ∀ j : Fin 6, i≠j → down d i≠down d j := by decide +kernel

theorem relations : ∀ i : Fin 6, comp (Y i) (Y i) = diag 25 ∧
    ymirror i < 6 ∧ yturn i < 6 ∧
    comp (Y (ymirror i)) S = comp S (Y i) ∧ comp (Y (yturn i)) U = comp U (Y i) ∧
    ∀ j : Fin 6, i≠j → ymirror i≠ymirror j ∧ yturn i≠yturn j := by decide +kernel

theorem horiz : ∀ d : Fin 3, xmirror d < 3 ∧
    comp (X (xmirror d)) S = comp S (X d) ∧
    comp (X d) (comp U (X d)) = comp (diag 9) U := by decide +kernel

variable {m t : ℤ} {d i j : ℕ} {v w z : Vec}

structure H (m t : ℤ) (d : ℕ) (v w : Vec) : Prop where
  lt : d<3
  rot : act (X d) v = sm 3 w
  a : Fits m t v
  b : Fits m t w

structure V (m t : ℤ) (i : ℕ) (v w : Vec) : Prop where
  lt : i<6
  rot : act (Y i) v = sm 5 w
  a : Fits m t v
  b : Fits m t w

lemma twiceS (v : Vec) : act S (act S v)=v := by
  cases v;simp [act,unitA,unitB,unitC,dot,S,sm,neg]

lemma twiceU (v : Vec) : act U (act U v)=v := by
  cases v;simp [act,unitA,unitB,unitC,dot,U,sm,neg]

lemma diag_act (k : ℤ) (v : Vec) : act (diag k) v=sm k v := by
  simp [diag,act,dot,sm]

lemma goH (ht : t%3≠0) (h : Fits m t v) : ∃ d w, H m t d v w := by
  obtain ⟨d,w,a,b⟩ := route (v:=v) (by have := h.2;omega)
  have f := transfer (p:=3) (i:=d.val) (Or.inl rfl) d.isLt h a (fun _ => b)
  by_cases e : d.val=2
  · exact ⟨d.val,act S w,d.isLt,by rw [X,if_pos e,flip_act,a,act_sm],h,(sign_fit f).1⟩
  exact ⟨d.val,w,d.isLt,by rw [X,if_neg e,a],h,f⟩

lemma H.back (h : H m t d v w) : H m t d (act U w) (act U v) := by
  refine ⟨h.lt,?_,(sign_fit h.b).2,(sign_fit h.a).2⟩
  have e := congrArg (fun M => act M v) (horiz ⟨d,h.lt⟩).2.2
  dsimp only at e
  rw [act_comp,act_comp,act_comp,h.rot,act_sm,act_sm,diag_act] at e
  generalize act (X d) (act U w)=q at *
  cases q;simp only [sm,Vec.mk.injEq] at e ⊢;omega

lemma H.mir (h : H m t d v w) : H m t (xmirror d) (act S v) (act S w) := by
  obtain ⟨l,e,_⟩ := horiz ⟨d,h.lt⟩
  exact ⟨l,by rw [← act_comp,e,act_comp,h.rot,act_sm],(sign_fit h.a).1,(sign_fit h.b).1⟩

lemma H.clean (h : H m t d v w) (ht : t%3≠0) (hv : Clean v) : Clean w := by
  have e := h.rot
  have u := h.b.2
  unfold X at e
  split at e
  · rw [flip_act] at e
    have eq := congrArg (act S) e
    rw [twiceS,act_sm] at eq
    have g : (act S w).x=w.x := by simp [act,S,unitA,dot]
    have c := step_clean (i:=⟨d,h.lt⟩) (by rw [g];omega) hv eq
    simpa [Clean,Dvd,act,dot,S,unitA,unitB,unitC,sm,neg] using c
  · exact step_clean (i:=⟨d,h.lt⟩) (by omega) hv e

lemma makeV (hi : i<6) (h : Fits m t v) (e : act (Y i) v=sm 5 w) : V m t i v w := by
  refine ⟨hi,e,h,?_⟩
  have f {u : Vec} (q : act (r5 (i+1)) v=sm 5 u) : Fits m t u :=
    transfer (p:=5) (i:=i) (Or.inr (Or.inl rfl)) hi h q (by intro;contradiction)
  unfold Y at e
  split at e
  · rw [flip_act] at e
    have eq := congrArg (act S) e
    rw [twiceS,act_sm] at eq
    simpa only [twiceS] using (sign_fit (f eq)).1
  · exact f e

lemma obtainV (h : Fits m t v) (hi : i<6) (hm : Grid.Move 5 i v) : ∃ w, V m t i v w := by
  obtain ⟨w,hw⟩ := hm
  change act (r5 (i+1)) v=sm 5 w at hw
  by_cases a : alt i
  · exact ⟨_,makeV hi h (by rw [Y,if_pos a,flip_act,hw,act_sm])⟩
  exact ⟨w,makeV hi h (by rw [Y,if_neg a,hw])⟩

lemma goV (hs : Split5 m) (h : Fits m t v) (j : ℕ) : ∃ i w, V m t i v w ∧ i≠j := by
  have a : hit 5 (form v) := by rw [h.1];exact hs
  obtain ⟨x,l,u,b,c⟩ := source (p:=5) (Or.inl rfl) a
  by_cases e : x.a=j
  · obtain ⟨w,f⟩ := obtainV h u c
    exact ⟨_,w,f,by omega⟩
  obtain ⟨w,f⟩ := obtainV h (l.trans u) b
  exact ⟨_,w,f,e⟩

lemma V.back (h : V m t i v w) : V m t i w v := by
  refine ⟨h.lt,?_,h.b,h.a⟩
  have e := congrArg (fun M => act M v) (relations ⟨i,h.lt⟩).1
  dsimp only at e
  rw [act_comp,h.rot,act_sm,diag_act] at e
  generalize act (Y i) w=q at *
  cases q;simp only [sm,Vec.mk.injEq] at e ⊢;omega

lemma V.mir (h : V m t i v w) : V m t (ymirror i) (act S v) (act S w) := by
  obtain ⟨_,l,_,e,_⟩ := relations ⟨i,h.lt⟩
  exact ⟨l,by rw [← act_comp,e,act_comp,h.rot,act_sm],(sign_fit h.a).1,(sign_fit h.b).1⟩

lemma V.turn (h : V m t i v w) : V m t (yturn i) (act U v) (act U w) := by
  obtain ⟨_,_,l,_,e,_⟩ := relations ⟨i,h.lt⟩
  exact ⟨l,by rw [← act_comp,e,act_comp,h.rot,act_sm],(sign_fit h.a).2,(sign_fit h.b).2⟩

lemma cross (h : H m t d v w) (k : V m t i v z) :
    ∃ y, V m t (down d i) w y ∧ H m t (across d i) z y := by
  obtain ⟨l,r,e,_⟩ := squares ⟨d,h.lt⟩ ⟨i,k.lt⟩
  have f := congrArg (fun M => act M v) e
  dsimp only at f
  rw [act_comp,act_comp,h.rot,k.rot,act_sm,act_sm] at f
  obtain ⟨y,a,b⟩ := coprime (p:=3) (q:=5) ⟨.inl rfl,.inr (.inl rfl),by decide⟩ f
  have c := makeV r h.b a
  exact ⟨y,c,l,b,k.b,c.b⟩

end PowerEight.Fan.Lane.Weave

namespace PowerEight.Fan.Lane.Weave
open Grid

structure Gap (m t : ℤ) : Prop where
  ht : 0<t
  h3 : t%3≠0
  h5 : Split5 m
  hi : 551936*t^2 < m
  hb : ∀ v, Fits m t v → Blur t v

variable {m t : ℤ} {i : ℕ} {v w : Vec}
lemma V.clean (h : V m t i v w) (hs : Split5 m) (hv : Clean v) : Clean w := by
  intro p hp hg
  have h5 : ¬ (p:ℤ)∣5 := by
    intro d
    have eq : p=5 := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)).mp
      (by exact_mod_cast d)
    subst p
    have f : (5:ℤ)∣form w := by
      simp only [form,sq]
      exact dvd_add (dvd_add (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hg.1 _) _)
        (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hg.2.1 _) _))
        (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hg.2.2 _) _)
    rw [h.b.1] at f
    unfold Split5 at hs;omega
  have e := dvd_act (Y i) hg
  rw [h.back.rot] at e
  have c {x : ℤ} (q : (p:ℤ)∣5*x) : (p:ℤ)∣x := ((Eleven.iPrime hp).dvd_or_dvd q).resolve_left h5
  exact hv p hp ⟨c e.1,c e.2.1,c e.2.2⟩

lemma mirrorClean (h : Clean v) : Clean (act S v) := by
  simpa [Clean,Dvd,act,S,unitA,unitB,unitC,neg,dot,sm] using h

lemma turnClean (h : Clean v) : Clean (act U v) := by
  simpa [Clean,Dvd,act,U,unitA,unitB,unitC,neg,dot,sm] using h

end PowerEight.Fan.Lane.Weave

namespace PowerEight.Fan.Lane.Weave
open Grid

abbrev Word := List ℕ

inductive Run (R : ℕ → Vec → Vec → Prop) : Word → Vec → Vec → Prop
  | nil (v : Vec) : Run R [] v v
  | cons {a : Word} {d : ℕ} {v w z : Vec} : R d v w → Run R a w z → Run R (d::a) v z

variable {m t : ℤ} {d i j : ℕ} {v w z u : Vec} {a b : Word} {R : ℕ → Vec → Vec → Prop}

lemma Run.snoc (f : Run R a v w) (e : R d w z) : Run R (a++[d]) v z := by
  induction f with
  | nil => exact .cons e (.nil _)
  | cons h _ ih => exact .cons h (ih e)

lemma Run.left (f : Run R (a++b) v w) : ∃ u, Run R a v u := by
  induction a generalizing v with
  | nil => exact ⟨_,.nil _⟩
  | cons d a ih =>
    cases f with
    | cons h g =>
      obtain ⟨u,e⟩ := ih g
      exact ⟨_,.cons h e⟩

lemma Run.discard (f : Run R a v w) : ∃ u, Run R a.dropLast v u := by
  by_cases e : a=[]
  · exact ⟨v,by rw [e];exact .nil _⟩
  apply Run.left (b:=[a.getLast e]) (w:=w)
  rwa [List.dropLast_append_getLast e]

def row : ℕ → Word → Word
 | _, [] => []
 | d, i::b => down d i :: row (across d i) b

def col : ℕ → Word → Word
 | _, [] => []
 | i, d::a => across d i :: col (down d i) a

def rows : Word → Word → Word
 | [], b => b
 | d::a,b => rows a (row d b)

def cols : Word → Word → Word
 | [], a => a
 | i::b,a => cols b (col i a)

lemma Run.rowStep (f : Run (V m t) b v w) (e : H m t d v z) :
    ∃ u, Run (V m t) (row d b) z u := by
  induction f generalizing d z with
  | nil => exact ⟨_,.nil _⟩
  | cons g _ ih =>
    obtain ⟨x,y,h⟩ := cross e g
    obtain ⟨u,l⟩ := ih h
    exact ⟨u,.cons y l⟩

lemma Run.colStep (f : Run (H m t) a v w) (e : V m t i v z) :
    ∃ u, Run (H m t) (col i a) z u := by
  induction f generalizing i z with
  | nil => exact ⟨_,.nil _⟩
  | cons g _ ih =>
    obtain ⟨x,y,h⟩ := cross g e
    obtain ⟨u,l⟩ := ih y
    exact ⟨u,.cons h l⟩

lemma Run.rowAll (f : Run (H m t) a v z) (e : Run (V m t) b v w) :
    ∃ u, Run (V m t) (rows a b) z u := by
  induction f generalizing b w with
  | nil => exact ⟨w,e⟩
  | cons g _ ih =>
    obtain ⟨x,y⟩ := e.rowStep g
    exact ih y

lemma Run.colAll (f : Run (V m t) b v z) (e : Run (H m t) a v w) :
    ∃ u, Run (H m t) (cols b a) z u := by
  induction f generalizing a w with
  | nil => exact ⟨w,e⟩
  | cons g _ ih =>
    obtain ⟨x,y⟩ := e.colStep g
    exact ih y

lemma Run.rightClean (f : Run R a v z) (h : Clean v)
    (p : ∀ {i x y}, R i x y → Clean x → Clean y) : Clean z := by
  induction f with
  | nil => exact h
  | cons g _ ih => exact ih (p g h)

lemma Run.rightFit {m t : ℤ} (f : Run R a v z) (h : Fits m t v)
    (p : ∀ {i x y}, R i x y → Fits m t y) : Fits m t z := by
  induction f with
  | nil => exact h
  | cons g _ ih => exact ih (p g)

lemma Run.Hturn (f : Run (H m t) a v w) : Run (H m t) a.reverse (act U w) (act U v) := by
  induction f with
  | nil => exact .nil _
  | cons g _ ih => rw [List.reverse_cons];exact ih.snoc g.back

lemma Run.Vturn (f : Run (V m t) b v w) : Run (V m t) b.reverse w v := by
  induction f with
  | nil => exact .nil _
  | cons g _ ih => rw [List.reverse_cons];exact ih.snoc g.back

lemma Run.map {T : ℕ → Vec → Vec → Prop} (f : Run R a v w) {g : Vec → Vec} {s : ℕ → ℕ}
    (p : ∀ {i x y}, R i x y → T (s i) (g x) (g y)) :
    Run T (a.map s) (g v) (g w) := by
  induction f with
  | nil => exact .nil _
  | cons h _ ih => exact .cons (p h) ih

structure Tile where
  a : Word
  b : Word
  deriving DecidableEq, Repr

def At (m t : ℤ) (k : Tile) (v : Vec) : Prop :=
  Fits m t v ∧ (∃ w, Run (H m t) k.a v w) ∧ ∃ z, Run (V m t) k.b v z

def Seen (m t : ℤ) (k : Tile) : Prop := ∃ v, Clean v ∧ At m t k v

def Tile.mir (k : Tile) : Tile := ⟨k.a.map xmirror,k.b.map ymirror⟩
def Tile.turnH (k : Tile) : Tile := ⟨k.a.reverse,(rows k.a k.b).map yturn⟩
def Tile.turnV (k : Tile) : Tile := ⟨cols k.b k.a,k.b.reverse⟩
def Tile.sym (r : ℕ) (k : Tile) : Tile :=
  let l := if r%2=1 then k.mir else k
  let p := if r/2%2=1 then l.turnH else l
  if r/4%2=1 then p.turnV else p

variable {k : Tile}

lemma Seen.mir (f : Seen m t k) : Seen m t k.mir := by
  obtain ⟨v,c,h,⟨w,a⟩,z,b⟩ := f
  exact ⟨act S v,mirrorClean c,(sign_fit h).1,⟨_,a.map H.mir⟩,_,b.map V.mir⟩

lemma Seen.turnH (f : Seen m t k) (p : Gap m t) : Seen m t k.turnH := by
  obtain ⟨v,c,h,⟨w,a⟩,z,b⟩ := f
  obtain ⟨u,e⟩ := a.rowAll b
  exact ⟨act U w,turnClean (a.rightClean c (fun h => h.clean p.h3)),(sign_fit (a.rightFit h H.b)).2,⟨_,a.Hturn⟩,_,e.map V.turn⟩

lemma Seen.turnV (f : Seen m t k) (p : Gap m t) : Seen m t k.turnV := by
  obtain ⟨v,c,h,⟨w,a⟩,z,b⟩ := f
  obtain ⟨u,e⟩ := b.colAll a
  exact ⟨z,b.rightClean c (fun h => h.clean p.h5),b.rightFit h V.b,⟨_,e⟩,_,b.Vturn⟩

lemma Seen.sym (f : Seen m t k) (p : Gap m t) (r : ℕ) : Seen m t (k.sym r) := by
  unfold Tile.sym
  split_ifs <;> first | exact f | exact f.mir | exact f.turnH p | exact f.turnV p |
    exact f.mir.turnH p | exact f.mir.turnV p | exact (f.turnH p).turnV p | exact (f.mir.turnH p).turnV p

def Tile.shrink (r : ℕ) (k : Tile) : Tile :=
  if r=0 then ⟨k.a.dropLast,k.b⟩ else
  if r=1 then ⟨k.a,k.b.dropLast⟩ else
  if r=2 then ⟨k.a.tail,row (k.a.headD 0) k.b⟩ else
  ⟨col (k.b.headD 0) k.a,k.b.tail⟩

lemma Seen.shrink (f : Seen m t k) (p : Gap m t) (r : ℕ) (h : k.a≠[] ∧ k.b≠[]) :
    Seen m t (k.shrink r) := by
  obtain ⟨v,c,hv,⟨w,a⟩,z,b⟩ := f
  unfold Tile.shrink
  split
  · exact ⟨_,c,hv,a.discard,_,b⟩
  split
  · exact ⟨_,c,hv,⟨_,a⟩,b.discard⟩
  split
  · have := h.1
    generalize k.a=l at *
    cases a with
    | nil => contradiction
    | cons g u => exact ⟨_,g.clean p.h3 c,g.b,⟨_,u⟩,b.rowStep g⟩
  · have := h.2
    generalize k.b=l at *
    cases b with
    | nil => contradiction
    | cons g u => exact ⟨_,g.clean p.h5 c,g.b,a.colStep g,_,u⟩

def Tile.extendH (k : Tile) (d : ℕ) : Tile := ⟨k.a++[d], k.b⟩
def Tile.extendV (k : Tile) (i : ℕ) : Tile := ⟨k.a, k.b++[i]⟩

lemma Seen.moreH (f : Seen m t k) (ht : t%3≠0) : ∃ d : Fin 3, Seen m t (k.extendH d) := by
  obtain ⟨v,c,h,⟨w,a⟩,z,b⟩ := f
  obtain ⟨d,y,e⟩ := goH ht (a.rightFit h H.b)
  exact ⟨⟨d,e.lt⟩,_,c,h,⟨_,a.snoc e⟩,_,b⟩

lemma Seen.moreV (f : Seen m t k) (hs : Split5 m) :
    ∃ i : Fin 6, i.val ≠ k.b.getLastD 6 ∧ Seen m t (k.extendV i) := by
  obtain ⟨v,c,h,⟨w,a⟩,z,b⟩ := f
  obtain ⟨i,y,e,hj⟩ := goV hs (b.rightFit h V.b) (k.b.getLastD 6)
  exact ⟨⟨i,e.lt⟩,hj,_,c,h,⟨_,a⟩,_,b.snoc e⟩

end PowerEight.Fan.Lane.Weave
