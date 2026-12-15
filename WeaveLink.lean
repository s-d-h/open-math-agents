import Weave
import Gate


namespace PowerEight.Fan.Lane.Weave
open Grid

def vertical : Word → ℤ → Mat → List Grid.Test
  | [],d,F => [(d,F.a,F.b)]
  | i::b,d,F => (d,F.a,F.b)::vertical b (5*d) (comp (Y i) F)

def tests : Word → Word → ℤ → Mat → List Grid.Test
  | [],b,d,F => vertical b d F
  | i::a,b,d,F => vertical b d F ++ tests a (row i b) (3*d) (comp (X i) F)

def panels (k : Tile) := tests k.a k.b 1 (diag 1)

variable {m t D : ℤ} {v w z : Vec} {a b : Word} {F : Mat} {k : Tile}
lemma test_ok (g : Gap m t) (h : Fits m t w) (hd : 0<D) (f : act F v=sm D w) :
    Valid t v (D,F.a,F.b) := by
  have u := g.hb w h
  have a := congrArg Vec.x f
  have b := congrArg Vec.y f
  simp only [act,sm] at a b
  simp only [Valid,a,b]
  refine ⟨hd,?_⟩
  rcases u with u|⟨u,q⟩
  · left;linarith only [mul_lt_mul_of_pos_left u hd]
  right
  constructor
  · linarith only [mul_lt_mul_of_pos_left u hd]
  · linarith only [mul_lt_mul_of_pos_left q hd]


lemma vertical_ok (g : Gap m t) (h : Fits m t w) (e : Run (V m t) b w z)
    (hd : 0<D) (f : act F v=sm D w) : ∀ r ∈ vertical b D F, Valid t v r := by
  induction e generalizing D F with
  | nil =>
    simpa only [vertical,List.forall_mem_singleton] using test_ok g h hd f
  | cons r _ ih =>
    rw [vertical,List.forall_mem_cons]
    exact ⟨test_ok g h hd f,ih r.b (mul_pos (by decide) hd) (append_step f r.rot)⟩

lemma tests_ok (g : Gap m t) (h : Fits m t w) (e : Run (H m t) a w z)
    (p : ∃ u, Run (V m t) b w u)
    (hd : 0<D) (f : act F v=sm D w) : ∀ r ∈ tests a b D F, Valid t v r := by
  induction e generalizing b D F with
  | nil => exact vertical_ok g h p.choose_spec hd f
  | cons r _ ih =>
    obtain ⟨u,bv⟩ := p
    rw [tests,List.forall_mem_append]
    exact ⟨vertical_ok g h bv hd f,ih r.b (bv.rowStep r)
      (mul_pos (by decide) hd) (append_step f r.rot)⟩

lemma panels_ok (g : Gap m t) (f : At m t k v) : ∀ r ∈ panels k, Valid t v r := by
  obtain ⟨h,⟨w,e⟩,u⟩ := f
  exact tests_ok g h e u (by decide : (0:ℤ)<1) (diag_act _ _)

namespace Check
def assess (L : List Grid.Test) (u : Vec) : ℕ → ℕ → List Vec → ℕ
 | 0, _, _ => 0
 | k+1, n, A =>
   if n=0 then 0 else
   let i := n%64
   if i<60 then
     let f := L.getD i fallback
     let r := assess L u k (n/64) (sub (sm f.1 u) (sm 448 f.2.1)::A)
     assess L u k r (add (sm 2 f.2.1) (sm 3 f.2.2)::sub (sm 2 f.2.1) (sm 3 f.2.2)::A)
   else
     let row := fun j => A.getD j u
     if conflict (row (n/64%32)) (row (n/2048%32)) (row (n/65536%32)) (row (i-60)) then
       n/2097152 else 0

lemma zero (L : List Grid.Test) (u : Vec) (k : ℕ) (A : List Vec) : assess L u k 0 A=0 := by
  cases k <;> simp [assess]

theorem sound {t : ℤ} {v u : Vec} {L : List Grid.Test} (ht : 0<t)
    (h : ∀ r ∈ L, Valid t v r) (hf : Valid t v fallback) (hu : 224*t ≤ dot u v)
    (k n : ℕ) (A : List Vec) (ha : InCone v A) : assess L u k n A=0 := by
  induction k generalizing n A with
  | zero => rfl
  | succ k ih =>
    rw [assess]
    split
    · rfl
    dsimp only
    split
    · obtain ⟨hp,e⟩ := atD h hf (n%64)
      rcases e with f|⟨f,g⟩
      · rw [ih _ _ (cons_iff.mpr ⟨?_,ha⟩),zero]
        rw [dot_sub,dot_sm,dot_sm]
        linarith only [mul_le_mul_of_nonneg_left hu hp.le,f]
      · apply ih
        simp only [cons_iff,dot_sub,dot_add,dot_sm]
        exact ⟨by omega,by omega,ha⟩
    · have pos := atD (P:=fun a => 0<dot a v) ha (show 0<dot u v by omega)
      split
      · rename_i e
        exact (incompatible e (pos _) (pos _) (pos _) (pos _)).elim
      · rfl
def border (u : Mat) : List Vec :=
  let d := sm 2049 u.a
  [add d (sm 2048 u.b), sub d (sm 2048 u.b), add d (sm 2048 u.c),sub d (sm 2048 u.c)]

def scan (L : List Grid.Test) : List Mat → ℕ → ℕ
 | [],n => n
 | u::s,n => scan L s (assess L u.a 20 n (border u))

theorem scan_sound {t : ℤ} {v : Vec} {L : List Grid.Test} (ht : 0<t)
    (h : ∀ r ∈ L, Valid t v r) (hf : Valid t v fallback)
    (l : List Mat) (n : ℕ) (e : scan L l n ≠ 0) :
    n≠0 ∧ ∀ u ∈ l, 224*t≤dot u.a v → InCone v (border u) → False := by
  induction l generalizing n with
  | nil => exact ⟨e,by simp⟩
  | cons u l ih =>
    obtain ⟨g,f⟩ := ih _ e
    refine ⟨?_,?_⟩
    · rintro rfl
      exact g (zero _ _ _ _)
    · intro w hw
      rcases List.mem_cons.mp hw with rfl|hm
      · exact fun hu hx => g (sound ht h hf hu _ _ _ hx)
      · exact f _ hm

def Enough (t : ℤ) (v : Vec) := 551936*t^2 < form v

lemma max_face {v : Vec} {t : ℤ} (ht : 0<t) (hi : Enough t v) :
    ∃ u ∈ dirs, 224*t≤dot u.a v ∧ InCone v (border u) := by
  have z : 224*t ≤ |v.x| ∨ 224*t ≤ |v.y| ∨ 224*t ≤ |v.z| := by
    by_contra! e
    have sb {x : ℤ} (hx : |x|<224*t) : x^2≤50176*t^2 := by
      nlinarith [sq_abs x,abs_nonneg x]
    unfold Enough form at hi
    linarith only [hi,sb e.1,sb e.2.1,sb e.2.2]
  have ab := abs_choice v.x
  have ac := abs_choice v.y
  have ad := abs_choice v.z
  have hx := abs_nonneg v.x
  have hy := abs_nonneg v.y
  have hz := abs_nonneg v.z
  have hx' := le_abs_self v.x
  have hy' := le_abs_self v.y
  have hz' := le_abs_self v.z
  have hx'' := neg_le_abs v.x
  have hy'' := neg_le_abs v.y
  have hz'' := neg_le_abs v.z
  have sel : (|v.y|≤v.x ∧ |v.z|≤v.x) ∨ (|v.y|≤ -v.x ∧ |v.z|≤ -v.x) ∨
      (|v.x|≤v.y ∧ |v.z|≤v.y) ∨ (|v.x|≤ -v.y ∧ |v.z|≤ -v.y) ∨
      (|v.x|≤v.z ∧ |v.y|≤v.z) ∨ (|v.x|≤ -v.z ∧ |v.y|≤ -v.z) := by omega
  rcases sel with e|e|e|e|e|e
  · refine ⟨⟨unitA,unitB,unitC⟩,by simp [dirs],?_⟩
    simp [border,cons_iff,in_nil,unitA,unitB,unitC,dot,sm,add,sub]; omega
  · refine ⟨⟨neg unitA,unitB,unitC⟩,by simp [dirs],?_⟩
    simp [border,cons_iff,in_nil,unitA,unitB,unitC,dot,sm,add,sub,neg]; omega
  · refine ⟨⟨unitB,unitA,unitC⟩,by simp [dirs],?_⟩
    simp [border,cons_iff,in_nil,unitA,unitB,unitC,dot,sm,add,sub]; omega
  · refine ⟨⟨neg unitB,unitA,unitC⟩,by simp [dirs],?_⟩
    simp [border,cons_iff,in_nil,unitA,unitB,unitC,dot,sm,add,sub,neg]; omega
  · refine ⟨⟨unitC,unitA,unitB⟩,by simp [dirs],?_⟩
    simp [border,cons_iff,in_nil,unitA,unitB,unitC,dot,sm,add,sub]; omega
  · refine ⟨⟨neg unitC,unitA,unitB⟩,by simp [dirs],?_⟩
    simp [border,cons_iff,in_nil,unitA,unitB,unitC,dot,sm,add,sub,neg]; omega

lemma reject {v : Vec} {t : ℤ} {L : List Grid.Test} {n : ℕ} (ht : 0<t) (hi : Enough t v)
    (h : ∀ r ∈ L, Valid t v r) (hb : Blur t v) (e : scan L dirs n ≠ 0) : False := by
  have hf : Valid t v fallback := by
    simpa [Valid,fallback,dot,unitA,unitB,Blur] using hb
  obtain ⟨u,hu,h1,h2⟩ := max_face ht hi
  exact (scan_sound ht h hf dirs n e).2 _ hu h1 h2


def valid (k : Tile) (n : ℕ) : Bool := !(scan (panels k) dirs n == 0)

theorem geo (g : Gap m t) (f : Seen m t k) {n : ℕ} (e : valid k n=true) : False := by
  obtain ⟨v,_,a⟩ := f
  have hi : Enough t v := by rw [Enough,a.1.1];exact g.hi
  apply reject g.ht hi (panels_ok g a) (g.hb v a.1) (n:=n)
  simpa [valid] using e

end Check
end PowerEight.Fan.Lane.Weave

namespace PowerEight.Fan.Lane.Weave
open Grid

def liftTile (k : Num.Tile) : Tile := ⟨k.a,k.b⟩
def loadTile (n : ℕ) := liftTile (Num.unpack n)

namespace Check

def vec (v : Vec) : Num.Vec := ⟨v.x,v.y,v.z⟩
def mat (A : Mat) : Num.Mat := ⟨vec A.a,vec A.b,vec A.c⟩
def test (r : Grid.Test) : Num.Test := (r.1,vec r.2.1,vec r.2.2)

lemma hmat (d : ℕ) : Num.X d=mat (X d) := by
  unfold Num.X X Num.rot rot
  split_ifs <;> rfl

lemma vmat (i : ℕ) : Num.Y i=mat (Y i) := by
  have altEq : Num.alt i=alt i := rfl
  have eq : Num.r5 (i+1)=mat (r5 (i+1)) := by
    by_cases h : i<6
    · interval_cases i <;> rfl
    have d : ∃ q, i=q+6 := ⟨i-6,by omega⟩
    obtain ⟨q,rfl⟩ := d
    rfl
  unfold Num.Y Y
  by_cases p : alt i
  · rw [if_pos (show Num.alt i from p),if_pos p,eq];rfl
  · rw [if_neg (show ¬Num.alt i from p),if_neg p,eq]

lemma matrix (A B : Mat) : Num.comp (mat A) (mat B)=mat (comp A B) := rfl

lemma col_eq (b : Word) (d : ℤ) (F : Mat) :
    Num.vertical b d (mat F) = (vertical b d F).map test := by
  induction b generalizing d F with
  | nil => rfl
  | cons i b ih => rw [Num.vertical,vertical,List.map_cons,vmat,matrix,ih];rfl

lemma num_row (b : Word) (i : ℕ) : Num.row i b=row i b := by
  induction b generalizing i with
  | nil => rfl
  | cons j b ih => rw [Num.row,row,ih];rfl

lemma grid_eq (a b : Word) (d : ℤ) (F : Mat) :
    Num.tests a b d (mat F) = (tests a b d F).map test := by
  induction a generalizing b d F with
  | nil => exact col_eq b d F
  | cons i a ih => rw [Num.tests,tests,List.map_append,col_eq,hmat,matrix,num_row,ih]

lemma pull {α β : Type} (L : List α) (f : α → β) (d : α) (i : ℕ) :
    (L.map f).getD i (f d) = f (L.getD i d) := by
  simp only [List.getD,List.getElem?_map]
  cases L[i]? <;> rfl

lemma pull_test (L : List Grid.Test) (i : ℕ) :
    (L.map test).getD i Num.fallback = test (L.getD i fallback) := pull L test fallback i

lemma pull_conflict (a b c d : Vec) :
    Num.conflict (vec a) (vec b) (vec c) (vec d) = conflict a b c d := rfl

lemma pull_assess (L : List Grid.Test) (u : Vec) (k n : ℕ) (A : List Vec) :
    Num.assess (L.map test) (vec u) k n (A.map vec) = assess L u k n A := by
  induction k generalizing n A with
  | zero => rfl
  | succ k ih =>
    rw [Num.assess,assess]
    split
    · rfl
    dsimp only
    split
    · rw [pull_test]
      let f := L.getD (n%64) fallback
      let l := sub (sm f.1 u) (sm 448 f.2.1)::A
      let h := add (sm 2 f.2.1) (sm 3 f.2.2)::sub (sm 2 f.2.1) (sm 3 f.2.2)::A
      change Num.assess _ _ k (Num.assess _ _ k _ (l.map vec)) (h.map vec) = _
      rw [ih,ih]
    · simp only [pull,pull_conflict]

lemma pull_scan (L : List Grid.Test) (B : List Mat) (n : ℕ) :
    Num.scan (L.map test) (B.map mat) n = scan L B n := by
  induction B generalizing n with
  | nil => rfl
  | cons u B ih =>
    rw [List.map_cons,Num.scan,scan,ih]
    rw [show Num.border (mat u)=(border u).map vec by rfl]
    rw [show (mat u).a=vec u.a by rfl,pull_assess]

lemma checked (k : Num.Tile) (n : ℕ) :
    Num.valid k n=valid (liftTile k) n := by
  rw [Num.valid,Num.panels,show Num.diag 1=mat (diag 1) by rfl,grid_eq,
    show Num.dirs=dirs.map mat by rfl,pull_scan]
  rfl

theorem geo_key (reg : Num.Covered Num.geoKey 0 6301)
    {m t : ℤ} (g : Gap m t) {i : ℕ} (hi : i<6301) :
    ¬Seen m t (loadTile (Num.geoKey i)) := by
  obtain ⟨n,h⟩ := reg i hi
  rw [zero_add,checked] at h
  exact fun f => geo g f h

end Check
end PowerEight.Fan.Lane.Weave

namespace PowerEight.Fan.Lane.Weave
open Grid Grid.State

def revX (d : ℕ) := if d=2 then comp (back3 d) S else back3 d

lemma x_form {d : ℕ} (hd : d<3) (v : Vec) : form (act (X d) v) = 9*form v := by
  interval_cases d <;> simp [form,act,dot,X,rot,flipSign,neg,sm] <;> ring

lemma rev_eq {d : ℕ} (hd : d<3) (v : Vec) : act (revX d) (act (X d) v) = sm 9 v := by
  by_cases h : d=2
  · rw [revX,if_pos h,act_comp,X,if_pos h,flip_act,twiceS]
    exact back_rot ⟨d,hd⟩ v
  rw [revX,if_neg h,X,if_neg h]
  exact back_rot ⟨d,hd⟩ v

lemma push_delta {d : ℕ} {u v w y : Vec} (hd : d<3)
    (a : act (X d) u=sm 3 y) (b : act (X d) v=sm 3 w) :
    act (X d) (delta u v)=sm 3 (delta y w) ∧ act (revX d) (delta y w)=sm 3 (delta u v) := by
  have hi : Grid.State.inner (act (X d) u) (act (X d) v)=9*Grid.State.inner u v := by
    interval_cases d <;> simp [Grid.State.inner,act,dot,X,rot,flipSign,neg,sm] <;> ring
  have n := x_form hd u
  rw [a,b] at hi
  rw [a] at n
  have he : Grid.State.inner y w=Grid.State.inner u v := by simp only [Grid.State.inner,sm] at hi ⊢;linarith
  have hf : form y=form u := by simp only [form,sm] at n ⊢;linarith
  have z : act (X d) (delta u v)=sm 3 (delta y w) := by
    rw [delta,delta,act_sub,act_sm,act_sm,a,b,hf,he]
    simp only [sub,sm];congr 1 <;> ring
  refine ⟨z,?_⟩
  have c := rev_eq hd (delta u v)
  rw [z,act_sm] at c
  generalize act (revX d) (delta y w)=q at *
  cases q;simp only [sm,Vec.mk.injEq] at c ⊢;omega

lemma step_mod {d e : ℕ} {u v w z : Vec} (hd : d<3) (he : e<3)
    (hu : u.x%3≠0) (h : Grid.State.inner u v=0)
    (a : act (revX d) v=sm 3 w) (b : act (X e) v=sm 3 z) : Dvd 3 v := by
  have x : 3∣v.x := by
    have z1 : 3∣2*u.x*v.x := by
      unfold Grid.State.inner at h
      exact ⟨-(u.y*v.y+2*u.z*v.z),by linarith only [h]⟩
    have h3 : Prime (3:ℤ) := by norm_num
    exact (h3.dvd_or_dvd z1).resolve_left (fun H =>
      hu (Int.emod_eq_zero_of_dvd ((h3.dvd_or_dvd H).resolve_left (by decide))))
  have i : 3∣v.y+v.z := by
    interval_cases d <;> norm_num [revX,back3,act,dot,sm,S,unitA,unitB,unitC,comp,lin,add,neg] at a <;> omega
  have j : 3∣v.y-v.z := by
    interval_cases e <;> norm_num [X,rot,flipSign,act,dot,sm,neg] at b <;> omega
  exact ⟨x,by omega,by omega⟩

lemma digits_dvd {d e : ℕ} {u v w z : Vec} {p : ℤ} (hp : p≠0) (hd : d<3) (he : e<3)
    (hu : u.x%3≠0) (h : Grid.State.inner u v=0)
    (a : act (revX d) v=sm 3 w) (b : act (X e) v=sm 3 z)
    (hv : Dvd p v) (hw : Dvd p w) (hz : Dvd p z) : Dvd (3*p) v := by
  have aux {q : Vec} (s : Dvd p q) : ∃ r, q=sm p r := by
    obtain ⟨⟨i,r⟩,⟨j,t⟩,⟨k,l⟩⟩ := s
    exact ⟨⟨i,j,k⟩,by rw [sm,← r,← t,← l]⟩
  obtain ⟨x,rfl⟩ := aux hv
  obtain ⟨y,rfl⟩ := aux hw
  obtain ⟨z,rfl⟩ := aux hz
  have cancel {M : Mat} {r s : Vec} (g : act M (sm p r)=sm 3 (sm p s)) :
      act M r=sm 3 s := by
    rw [act_sm,show sm 3 (sm p s)=sm p (sm 3 s) by simp only [sm];congr 1 <;> ring] at g
    generalize act M r=c at *
    cases c;simp only [sm,Vec.mk.injEq,mul_right_inj' hp] at *
    exact g
  have c : Grid.State.inner u x=0 := by
    apply (mul_eq_zero.mp (show p*Grid.State.inner u x=0 by simp only [Grid.State.inner,sm] at h ⊢;linarith)).resolve_left hp
  have r := step_mod hd he hu c (cancel a) (cancel b)
  rw [mul_comm]
  exact ⟨mul_dvd_mul_left _ r.1,mul_dvd_mul_left _ r.2.1,mul_dvd_mul_left _ r.2.2⟩


/-- Restrict a nonempty family to successors. A two-sided step gives another
    factor of three in the component perpendicular to the recorded axis. -/
structure Follows (m t K : ℤ) (R : Vec → Vec → Prop) : Prop where
  init : ∃ u v, R u v
  bounds : ∀ {u v}, R u v → u.x%3≠0 ∧ form u ≤ K ∧ Clean v ∧ form v=m
  more : ∀ {u v}, R u v → ∃ d y w, H m t d v w ∧ act (X d) u=sm 3 y ∧ R y w

variable {m t K : ℤ} {R : Vec → Vec → Prop}

theorem arbitrarily (f : Follows m t K R) (n : ℕ) :
    ∃ P : Vec → Vec → Prop, Follows m t K P ∧ ∀ u v, P u v → Dvd (3^n) (delta u v) := by
  induction n with
  | zero => exact ⟨R,f,by simp [Dvd]⟩
  | succ n ih =>
    obtain ⟨P,g,h⟩ := ih
    let Q := fun y w => P y w ∧ ∃ d u v, P u v ∧ H m t d v w ∧ act (X d) u=sm 3 y
    refine ⟨Q,⟨?_,fun s => g.bounds s.1,?_⟩,?_⟩
    · obtain ⟨u,v,a⟩ := g.init
      obtain ⟨d,y,w,e,b,c⟩ := g.more a
      exact ⟨y,w,c,d,u,v,a,e,b⟩
    · intro u v s
      obtain ⟨d,y,w,e,b,c⟩ := g.more s.1
      exact ⟨d,y,w,e,b,c,d,u,v,s.1,e,b⟩
    · rintro y w ⟨a,d,u,v,b,e,c⟩
      obtain ⟨j,z,r,l,o,i⟩ := g.more a
      rw [pow_succ']
      exact digits_dvd (pow_ne_zero n (by decide)) e.lt l.lt (g.bounds a).1
        (orthogonal _ _) (push_delta e.lt c e.rot).2 (push_delta l.lt o l.rot).1
        (h _ _ a) (h _ _ b) (h _ _ i)

theorem no_follow (f : Follows m t K R) (hi : K < m) : False := by
  let n := (K^2*m).toNat
  obtain ⟨P,g,h⟩ := arbitrarily f n
  obtain ⟨x,v,a⟩ := g.init
  obtain ⟨hx0,k,hc,hv⟩ := g.bounds a
  have pos : 0<form x := by
    have hx : x.x≠0 := by intro e;exact hx0 (by rw [e];decide)
    unfold form
    nlinarith only [sq_pos_of_ne_zero hx,sq_nonneg x.y,sq_nonneg x.z]
  have high : 0 < m := pos.trans_le (k.trans hi.le)
  have D := h _ _ a
  have lower : 3^n ≤ form (delta x v) := by
    by_cases r : delta x v=⟨0,0,0⟩
    · have dv : Dvd (Grid.State.inner x v) (sm (form x) v) := by
        simp only [delta,sub,sm,Vec.mk.injEq,sub_eq_zero] at r
        exact ⟨⟨x.x,r.1⟩,⟨x.y,r.2.1⟩,⟨x.z,r.2.2⟩⟩
      have posv : 0<N v := by
        simp only [N,dot,form] at hv ⊢
        nlinarith only [hv,high,sq_nonneg v.x,sq_nonneg v.y,sq_nonneg v.z]
      have di := Grid.State.clean_dvd hc posv dv.1 dv.2.1 dv.2.2
      have eq := delta_form x v
      rw [hv,r,show form ⟨0,0,0⟩=0 by decide] at eq
      have eq' := sub_eq_zero.mp ((mul_eq_zero.mp eq.symm).resolve_left pos.ne')
      have le : |Grid.State.inner x v|≤form x := Int.le_of_dvd pos (by rcases abs_choice (Grid.State.inner x v) with e|e <;> simpa [e] using di)
      have u : form x*m ≤ form x*form x := by
        rw [eq']
        nlinarith only [sq_abs (Grid.State.inner x v),abs_nonneg (Grid.State.inner x v),le]
      have := le_of_mul_le_mul_left u pos
      omega
    have big {p : ℤ} {u : Vec} (hp : 0 < p) (d : Dvd p u) (r : u≠⟨0,0,0⟩) : p ≤ form u := by
      have low {a : ℤ} (ha : p∣a) (hn : a≠0) : p≤a^2 := by
        have e := Int.le_of_dvd (abs_pos.mpr hn) (by rcases abs_choice a with e|e <;> simpa [e] using ha)
        nlinarith [sq_abs a]
      obtain ⟨i,j,k⟩ := d
      by_cases h : u.x=0
      · by_cases s : u.y=0
        · have u' : u.z≠0 := by intro l;cases u; simp_all
          unfold form;nlinarith only [low k u',sq_nonneg u.x,sq_nonneg u.y,hp]
        · unfold form;nlinarith only [low j s,sq_nonneg u.x,sq_nonneg u.z,hp]
      · unfold form;nlinarith only [low i h,sq_nonneg u.y,sq_nonneg u.z,hp]
    exact big (by positivity) D r
  have hp : (n:ℤ)<3^n := by exact_mod_cast (Nat.lt_pow_self (by decide : 1<3) (n:=n))
  have Hn : K^2*m ≤ (n:ℤ) := Int.self_le_toNat _
  apply (hp.not_ge)
  refine lower.trans (le_trans ?_ Hn)
  rw [delta_form,hv]
  calc
    _ ≤ form x*(form x*m) := mul_le_mul_of_nonneg_left (sub_le_self _ (sq_nonneg _)) pos.le
    _ = (form x)^2*m := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith) (by omega)


end PowerEight.Fan.Lane.Weave

namespace PowerEight.Fan.Lane.Weave

open Grid

namespace Num
lemma col_ok (a : Word) (i : ℕ) : col i a=Weave.col i a := by
  induction a generalizing i with
  | nil => rfl
  | cons j a ih => rw [col,Weave.col,ih];rfl

lemma rows_ok (a b : Word) : rows a b=Weave.rows a b := by
  induction a generalizing b with
  | nil => rfl
  | cons i a ih => rw [rows,Weave.rows,Check.num_row,ih]

lemma cols_ok (b a : Word) : cols b a=Weave.cols b a := by
  induction b generalizing a with
  | nil => rfl
  | cons i b ih => rw [cols,Weave.cols,col_ok,ih]

@[simp] lemma lift_mir (k : Tile) : liftTile k.mir = (liftTile k).mir := rfl
@[simp] lemma lift_th (k : Tile) : liftTile k.turnH = (liftTile k).turnH := by
  simp only [Tile.turnH,Weave.Tile.turnH,liftTile,rows_ok];rfl
@[simp] lemma lift_tv (k : Tile) : liftTile k.turnV = (liftTile k).turnV := by
  simp only [Tile.turnV,Weave.Tile.turnV,liftTile,cols_ok]
@[simp] lemma lift_sym (k : Tile) (r : ℕ) : liftTile (k.sym r) = (liftTile k).sym r := by
  unfold Tile.sym Weave.Tile.sym
  split_ifs <;> simp only [lift_mir,lift_th,lift_tv]

@[simp] lemma lift_shrink (k : Tile) (r : ℕ) :
    liftTile (k.shrink r) = (liftTile k).shrink r := by
  simp only [Tile.shrink,Weave.Tile.shrink,liftTile,Check.num_row,col_ok]
  split_ifs <;> rfl

@[simp] lemma lift_extH (k : Tile) (r : ℕ) :
    liftTile (k.extendH r) = (liftTile k).extendH r := rfl
@[simp] lemma lift_extV (k : Tile) (r : ℕ) :
    liftTile (k.extendV r) = (liftTile k).extendV r := rfl

variable {m t : ℤ} {k l : Tile} {r i : ℕ} {B : File}

lemma sides (e : fullSides k=true) : (liftTile k).a≠[] ∧ (liftTile k).b≠[] := by
  simpa [fullSides,liftTile] using e

lemma same (e : seq k l=true) : k=l := by
  cases k;cases l;simpa [seq] using e

lemma checkH {p : ℕ → Bool} (h : allH p=true) (d : Fin 3) : p d=true := by
  simp only [allH,Bool.and_eq_true] at h
  fin_cases d
  · exact h.1.1
  · exact h.1.2
  · exact h.2

lemma checkV {p : ℕ → Bool} (h : allV p=true) (d : Fin 6) : p d=true := by
  simp only [allV,Bool.and_eq_true] at h
  fin_cases d
  · exact h.1.1.1.1.1
  · exact h.1.1.1.1.2
  · exact h.1.1.1.2
  · exact h.1.1.2
  · exact h.1.2
  · exact h.2

abbrev Occurs (m t : ℤ) (k : Tile) := Seen m t (liftTile k)

lemma ref_sound (g : Gap m t) (h : Occurs m t k) (e : matchRef B k r=true) :
    Occurs m t (B.tile (r%65536)) := by
  simp only [matchRef] at e
  split at e
  · rw [← same e]
    unfold Occurs;rw [lift_sym];exact h.sym g _
  · rw [Bool.and_eq_true] at e
    rw [← same e.2]
    unfold Occurs;rw [lift_sym,lift_shrink]
    exact (h.shrink g _ (sides e.1)).sym g _

def First (B : File) (m t : ℤ) (i : ℕ) :=
  ∀ j, j < i → ¬Occurs m t (B.tile j)

lemma reject (g : Gap m t) (f : First B m t i) (h : Occurs m t k)
    (e : lower B i k r=true) : False := by
  simp only [lower,Bool.and_eq_true,Nat.blt_eq] at e
  exact f _ e.1 (ref_sound g h e.2)

lemma no_left (g : Gap m t) (f : First B m t i) (h : Occurs m t k)
    (e : leftTest B i k r=true) : False := by
  obtain ⟨d,z⟩ := h.moreH g.h3
  exact reject g f (k:=k.extendH d) z (checkH e d)

lemma no_side (g : Gap m t) (f : First B m t i) (h : Occurs m t k)
    (e : sideTest B i k r=true) : False := by
  obtain ⟨j,ne,z⟩ := h.moreV g.h5
  have q := checkV e j
  rw [Bool.or_eq_true,beq_iff_eq] at q
  exact reject g f (k:=k.extendV j) z (q.resolve_left ne)

theorem descend (reg : Covered geoKey 0 6301) (g : Gap m t) (f : First B m t i)
    (h : Occurs m t (B.tile i)) (e : eliminate B i r=true) : False := by
  simp only [eliminate] at e
  split at e
  · simp only [Bool.and_eq_true,Nat.blt_eq,beq_iff_eq] at e
    unfold File.tile at h
    rw [e.2] at h
    exact Check.geo_key reg g e.1 h
  split at e
  · exact no_left g f h e
  split at e
  · exact no_side g f h e
  split at e
  · exact no_left g f (by unfold Occurs;rw [lift_th];exact h.turnH g) e
  split at e
  · exact no_side g f (by unfold Occurs;rw [lift_tv];exact h.turnV g) e
  split at e
  · exact reject g f h e
  rw [Bool.and_eq_true] at e
  exact reject g f (by unfold Occurs;rw [lift_shrink];exact h.shrink g _ (sides e.1)) e.2

end Num
end PowerEight.Fan.Lane.Weave

namespace PowerEight.Fan.Lane.Weave

open Grid

lemma carryH {m t : ℤ} {k : Tile} {v : Vec} (g : Gap m t)
    (h : At m t k v) (e : k.a≠[]) :
    ∃ d : Fin 3, At m t (k.extendH d) v ∧
      ∃ w, H m t (k.a.headD 0) v w ∧ At m t ((k.extendH d).shrink 2) w := by
  obtain ⟨hv,⟨u,a⟩,z,b⟩ := h
  obtain ⟨i,y,r⟩ := goH g.h3 (a.rightFit hv H.b)
  refine ⟨⟨i,r.lt⟩,⟨hv,⟨_,a.snoc r⟩,_,b⟩,?_⟩
  unfold Tile.shrink Tile.extendH
  dsimp only
  generalize k.a=l at *
  cases a with
  | nil => contradiction
  | cons q f => exact ⟨_,q,q.b,⟨_,f.snoc r⟩,b.rowStep q⟩

def convert (v : Num.Vec) : Vec := ⟨v.x,v.y,v.z⟩

namespace Num
variable {m t : ℤ} {B : File} {i r : ℕ}

def Tracks (B : File) (m t : ℤ) (u v : Fan.Vec) :=
  ∃ i, 36312 ≤ i ∧ i < 38836 ∧ u=convert (B.axis i) ∧ Clean v ∧ At m t (liftTile (B.tile i)) v

def ValidFile (B : File) := Correct B 0 48603 ∧ B.keys 48602 = 0

lemma gets (check : ValidFile B) (l : 36312 ≤ i) (h : i < 38836) :
    ∃ n, wheel B i n = true := by
  obtain ⟨n,e⟩ := check.1 i (by omega)
  exact ⟨n,by simpa only [Nat.zero_add,judge,if_pos (And.intro l h)] using e⟩

lemma carry_num {u v : Vec} {d : ℕ} (e : act (X d) u=sm 3 v) :
    Fan.act (Weave.X d) (convert u)=Fan.sm 3 (convert v) := by
  rw [Check.hmat] at e
  exact congrArg convert e

theorem follows (check : ValidFile B) (g : Gap m t) (f : First B m t 36312)
    (l : 36312 ≤ i) (h : i < 38836) (a : Occurs m t (B.tile i)) :
    Follows m t 478934 (Tracks B m t) := by
  refine ⟨?_,?_,?_⟩
  · obtain ⟨v,c,e⟩ := a
    exact ⟨_,v,i,l,h,rfl,c,e⟩
  · rintro _ v ⟨j,p,q,rfl,c,b⟩
    obtain ⟨n,e⟩ := gets check p q
    simp only [wheel,Bool.and_eq_true,decide_eq_true_eq] at e
    exact ⟨e.1.1.2,e.1.2,c,b.1.1⟩
  · rintro _ v ⟨j,p,q,rfl,c,b⟩
    obtain ⟨n,e⟩ := gets check p q
    simp only [wheel,Bool.and_eq_true,decide_eq_true_eq] at e
    obtain ⟨d,hv,w,r,z⟩ := carryH g b (sides e.1.1.1).1
    have s := checkH e.2 d
    simp only [leads] at s
    split at s
    · rename_i l
      exact (f _ l (ref_sound g (k:=(B.tile j).extendH d) ⟨v,c,hv⟩ s)).elim
    · rename_i l
      simp only [Bool.and_eq_true,Nat.blt_eq,decide_eq_true_eq] at s
      refine ⟨_,_,_,r,carry_num s.2,_,Nat.le_of_not_lt l,s.1.1,rfl,r.clean g.h3 c,?_⟩
      rw [← same s.1.2,lift_shrink,lift_extH]
      exact z

theorem impossible (reg : Covered geoKey 0 6301) (check : ValidFile B)
    (g : Gap m t) {v : Fan.Vec} (h : Fits m t v) (c : Clean v) : False := by
  have absent : ∀ i, i<48603 → ¬Occurs m t (B.tile i) := by
    intro i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      intro hi a
      have f : First B m t i := fun j l => ih j l (lt_trans l hi)
      obtain ⟨n,e⟩ := check.1 i hi
      rw [Nat.zero_add,judge] at e
      split at e
      · rename_i u
        have b : First B m t 36312 := fun j l => f j (l.trans_le u.1)
        have bound : 478934 < m := by
          have t1 : 1≤t := g.ht
          nlinarith only [g.hi,t1]
        exact no_follow (follows check g b u.1 u.2 a) bound
      · exact descend reg g f a e
  apply absent 48602 (by decide)
  unfold File.tile
  rw [check.2]
  exact ⟨v,c,h,⟨_,.nil _⟩,_,.nil _⟩

end Num
end PowerEight.Fan.Lane.Weave

namespace PowerEight.Fan.Lane.Weave
open Grid

theorem split_cone {B : Num.File} (reg : Num.Covered Num.geoKey 0 6301)
    (check : Num.ValidFile B) (three : Three)
    {n : ℕ} {t : ℤ} (ho : n%2=1) (ht : 0<t) (h3 : t%3≠0)
    (h5 : Split5 (6*(n:ℤ)-t^2)) (hi : 551937*t^2 < 6*(n:ℤ)) : Cone n t := by
  by_contra bad
  let m := 6*(n:ℤ)-t^2
  have h : Gap m t :=
    ⟨ht,h3,h5,by unfold m;omega,fun _ e => failing ht bad e.1 e.2⟩
  have hh : 0 < m := lt_of_le_of_lt (by positivity) h.hi
  have hm : m%3=2 := by have := sq_three t;unfold m;omega
  have hf : m%4=1 ∨ m%4=2 := by have := sq_four t;unfold m;omega
  obtain ⟨v,c,e,y⟩ := Lane.init (t:= -t) three (by omega) hh hm hf
  exact Num.impossible reg check h (v:=v) ⟨e,by omega⟩ c

lemma shift {n c : ℕ} (hc : Coeff c) (j : ℕ)
    (h : Cone n (required c*8^j)) : Good n c := by
  have hr : 0 < required c := by unfold required;split_ifs <;> decide
  apply good_of_rep (s:=required c*8^j) (rep_of_cone (by positivity) h)
  right
  have q : (c:ℤ)*required c=1 ∨ (c:ℤ)*required c=8 := by
    rcases hc with rfl|rfl|rfl <;> decide
  rw [← mul_assoc]
  rcases q with q|q
  · exact ⟨j,by rw [q,one_mul]⟩
  · exact ⟨j+1,by rw [q,pow_succ']⟩

theorem split_odd {B : Num.File} (reg : Num.Covered Num.geoKey 0 6301)
    (check : Num.ValidFile B) {n c : ℕ} (ho : n%2=1) (hc : Coeff c)
    (h1 : n%5≠1) (h4 : n%5≠4) : Good n c := by
  rcases lt_or_ge n 100000000 with l|l
  · exact verified100 l hc
  obtain ⟨j,p⟩ : ∃ j : Fin 2, Split5 (6*(n:ℤ)-(required c*8^j.val)^2) := by
    have test : ∀ a : Fin 5, a.val≠1 → a.val≠4 → ∀ u : Fin 5,
        (u.val=1 ∨ u.val=2 ∨ u.val=4) → ∃ j : Fin 2,
        Split5 (6*(a.val:ℤ)-(required u.val*8^j.val)^2) := by
      unfold Split5;decide +kernel
    obtain ⟨j,k⟩ := test ⟨n%5,by omega⟩ h1 h4 ⟨c,by unfold Coeff at hc;omega⟩ hc
    exact ⟨j,by simp only [Split5] at k ⊢;omega⟩
  have small : let t := required c*8^j.val
               0<t ∧ t≤32 ∧ t%3≠0 := by
    rcases hc with rfl|rfl|rfl <;> fin_cases j <;> decide
  exact shift hc j.val (split_cone reg check OMAmo302465R1H1Legendre.legendre_three_squares
    ho small.1 small.2.2 p (by nlinarith only [l,small.1,small.2.1]))

#print axioms split_odd
end PowerEight.Fan.Lane.Weave
