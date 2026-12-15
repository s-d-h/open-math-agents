import Def9b
namespace PowerEight

namespace Fan.Lane.Grid.State

def Registry := (∀ k : Fin 99, Zone k.val) ∧ ∀ i : Fin 175, ∃ n, flag i.val n

variable {m t : ℤ} {v w z : Vec} {x y : State}
def Seen (m t : ℤ) (x : State) := Realized m t x.b x.d x.e
def Here (m t : ℤ) (x : State) (v : Vec) := Path m t x.b x.d x.e v

lemma duo_inv {p : ℕ} {d : Duo} {u : Vec} (h : Kind p) (a : Pair p u d) :
    indexD p d < (if p=5 then 15 else 66) ∧ key p (indexD p d)=d := by
  have small : ∀ p ∈ ([5,11] : List ℕ), ∀ i j : Fin (card p), i.val<j.val →
      let d := Duo.mk i.val j.val
      indexD p d < (if p=5 then 15 else 66) ∧ key p (indexD p d)=d := by
    simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    decide +kernel
  obtain ⟨i,j,_⟩ := a
  exact small p (by simpa [Kind] using h) ⟨_,i.trans j⟩ ⟨_,j⟩ i

lemma board_inv {b : Board} (h : Allowed v b) :
    indexB b<990 ∧ board (indexB b)=b := by
  obtain ⟨i,j⟩ := duo_inv (Or.inl rfl) h.1
  obtain ⟨r,s⟩ := duo_inv (Or.inr rfl) h.2
  norm_num at i r
  unfold board indexB
  rw [show (indexD 5 b.x*66+indexD 11 b.y)/66=indexD 5 b.x by omega,
    show (indexD 5 b.x*66+indexD 11 b.y)%66=indexD 11 b.y by omega,j,s]
  exact ⟨by omega,rfl⟩

lemma correct (H : Registry) (e : Seen m t x) : Correct x := by
  obtain ⟨v,h,w,z,a,b⟩ := e
  obtain ⟨c,d⟩ := board_inv h
  have g := H.1 ⟨indexB x.b/10,by omega⟩ ⟨indexB x.b%10,by omega⟩ ⟨_,a.lt⟩ ⟨_,b.lt⟩
  simp only [show indexB x.b/10*10+indexB x.b%10=indexB x.b by omega,d] at g
  exact g

lemma clear (H : Registry) (g : World m t) (e : Seen m t x) (f : discharge x x.mark) :
    False := by
  obtain ⟨v,h,w,z,a,b⟩ := e
  obtain ⟨l,o,s⟩ := f
  obtain ⟨n,hn⟩ := H.2 ⟨x.mark,l⟩
  have r := trials_ok g (b:=x.b) (d:=x.d) (e:=x.e) (v:=v) ⟨h,w,z,a,b⟩ (record x.mark/16384)
  have high : Enough t v := by unfold Enough;rw [a.a.1];exact g.hi
  apply reject g.ht high r (g.hb _ a.a) (n:=n)
  unfold flag approve at hn
  dsimp only at hn o s ⊢
  rw [o] at hn
  rcases s with s|⟨s,u⟩|⟨s,u,j⟩
  · simpa only [s,trials,if_true] using hn
  · simpa only [s,if_true,u,trials] using hn
  · simpa only [s,show (2:ℕ)≠1 by decide,if_false,u,j] using hn

lemma pass5 (g : World m t) (a : Seen m t x) (i : ℕ) (hi : i=x.b.x.a ∨ i=x.b.x.b) :
    ∃ j : Fin 6, j.val≠back 5 i ∧ Seen m t (x.cast5 i j.val) := by
  obtain ⟨v,b,w,z,f,k⟩ := a
  have r : i < card 5 ∧ Move 5 i v := by
    obtain ⟨u,o,l,r⟩ := b.1
    rcases hi with rfl|rfl
    · exact ⟨u.trans o,l⟩
    · exact ⟨o,r⟩
  obtain ⟨u,w',hw⟩ := r
  have hp : Kind 5 := Or.inl rfl
  have h3 : Compatible 5 3 := ⟨.inr hp,.inl rfl,by decide⟩
  have h11 : Compatible 5 11 := ⟨.inr hp,.inr (.inr rfl),by decide⟩
  have c := transfer (.inr hp) u f.a hw (by intro;omega)
  obtain ⟨j,hj,P⟩ := back_pair g c hp u hw
  have Q := Pair.hop h11 u b.2 hw
  obtain ⟨u',p',r'⟩ := f.shift hp (i:=i) (by omega) (by rwa [signed_eq u]) c
  obtain ⟨v',q',_⟩ := k.shift hp (laws h3 ⟨i,by omega⟩ ⟨_,f.lt⟩).2.1 r' p'.b
  have ne : j≠back 5 i := by
    have a := P.1
    unfold Duo.ord at a
    split at a <;> dsimp only at a <;> omega
  exact ⟨⟨j,hj⟩,ne,w',⟨P,Q⟩,u',v',p',q'⟩

lemma pass11 (g : World m t) (a : Seen m t x) (i : ℕ) (hi : i=x.b.y.a ∨ i=x.b.y.b) :
    ∃ j : Fin 12, j.val≠back 11 i ∧ Seen m t (x.cast11 i j.val) := by
  obtain ⟨v,b,w,z,f,k⟩ := a
  have r : i < card 11 ∧ Move 11 i v := by
    obtain ⟨u,o,l,r⟩ := b.2
    rcases hi with rfl|rfl
    · exact ⟨u.trans o,l⟩
    · exact ⟨o,r⟩
  obtain ⟨u,w',hw⟩ := r
  have hp : Kind 11 := Or.inr rfl
  have h3 : Compatible 11 3 := ⟨.inr hp,.inl rfl,by decide⟩
  have h5 : Compatible 11 5 := ⟨.inr hp,.inr (.inl rfl),by decide⟩
  have c := transfer (.inr hp) u f.a hw (by intro;omega)
  obtain ⟨j,hj,P⟩ := back_pair g c hp u hw
  have Q := Pair.hop h5 u b.1 hw
  obtain ⟨u',p',r'⟩ := f.shift hp (i:=i) (by omega) (by rwa [signed_eq u]) c
  obtain ⟨v',q',_⟩ := k.shift hp (laws h3 ⟨i,by omega⟩ ⟨_,f.lt⟩).2.1 r' p'.b
  have ne : j≠back 11 i := by
    have a := P.1
    unfold Duo.ord at a
    split at a <;> dsimp only at a <;> omega
  exact ⟨⟨j,hj⟩,ne,w',⟨Q,P⟩,u',v',p',q'⟩

end Fan.Lane.Grid.State

namespace Fan.Lane.Grid.State

variable {m t : ℤ} {v w z : Vec} {x y : State}

lemma advance (g : World m t) (a : Here m t x v) :
    ∃ j : Fin 3, ∃ w, Edge m t x.d v w ∧ Here m t (x.next j.val) w := by
  obtain ⟨r,w,z,p,q⟩ := a
  obtain ⟨j,u,h⟩ := step g q.b
  exact ⟨⟨j,h.lt⟩,w,p,go_pair r p.lt p.rot,_,_,q,h⟩

lemma falls (g : World m t) (a : Seen m t x) (f : decrease x x.mark) :
    ∃ y, Seen m t y ∧ y.mark/8 < x.mark/8 := by
  unfold decrease at f
  split at f
  · obtain ⟨v,h⟩ := a
    exact ⟨x.symm,h.mir,f⟩
  · obtain ⟨v,h⟩ := a
    exact ⟨x.rev,h.rev,f⟩
  · obtain ⟨v,h⟩ := a
    obtain ⟨j,w,_,u⟩ := advance g (x:=x) h
    exact ⟨_,⟨w,u⟩,f j⟩
  · obtain ⟨j,ne,h⟩ := pass5 g a _ (Or.inl rfl)
    exact ⟨_,h,f j ne⟩
  · obtain ⟨j,ne,h⟩ := pass5 g a _ (Or.inr rfl)
    exact ⟨_,h,f j ne⟩
  · obtain ⟨j,ne,h⟩ := pass11 g a _ (Or.inl rfl)
    exact ⟨_,h,f j ne⟩
  · obtain ⟨j,ne,h⟩ := pass11 g a _ (Or.inr rfl)
    exact ⟨_,h,f j ne⟩

theorem bound (H : Registry) (g : World m t) (a : Seen m t x) : 2048 ≤ x.mark := by
  suffices ∀ n : ℕ, ∀ y, Seen m t y → y.mark/8 < n → 2048 ≤ y.mark from
    this (x.mark/8+1) x a (by omega)
  intro n
  induction n with
  | zero => intros;omega
  | succ n ih =>
    intro y h u
    have p := correct H h
    unfold Correct at p
    split at p
    · exact (clear H g h p).elim
    split at p
    · obtain ⟨z,e,l⟩ := falls g h p
      have := ih z e (by omega)
      omega
    · omega

lemma transition (H : Registry) (g : World m t) (a : Seen m t x)
    (j : Fin 3) (h : Seen m t (x.next j.val)) :
    let y := x.next j.val
    y.phase < x.phase ∨ (x.phase=0 ∧ y.phase=0 ∧ x.axis.x%3≠0 ∧ form x.axis≤809 ∧
      act (rot x.d) x.axis=sm 3 y.axis) := by
  have p := correct H a
  unfold Correct at p
  rw [if_neg (by have := bound H g a;omega),if_neg (not_lt.mpr (bound H g a))] at p
  exact (p j).resolve_left (not_lt.mpr (bound H g h))

structure Orbit (m t : ℤ) where
  K : Vec → Prop
  nextK : ∀ {v w : Vec} {d : ℕ}, K v → Edge m t d v w → K w
  primitive : ∀ {v : Vec}, K v → ∀ n a : ℤ, Dvd n (sm a v) → n∣a

def Cycle (O : Orbit m t) (x : State) (v : Vec) :=
  Here m t x v ∧ O.K v ∧ x.phase=0

lemma enters (H : Registry) (g : World m t) (O : Orbit m t) (a : Here m t x v)
    (k : O.K v) : ∃ y w, Cycle O y w := by
  suffices ∀ n : ℕ, ∀ y u, Here m t y u → O.K u → y.phase<n → ∃ z w, Cycle O z w from
    this (x.phase+1) x v a k (by omega)
  intro n
  induction n with
  | zero => intros;omega
  | succ n ih =>
    intro y u h e r
    obtain ⟨j,w,p,f⟩ := advance g h
    rcases transition H g (x:=y) ⟨_,h⟩ j ⟨_,f⟩ with l|l
    · exact ih _ w f (O.nextK e p) (by omega)
    · exact ⟨_,_,h,e,l.1⟩

lemma continues (H : Registry) (g : World m t) {O : Orbit m t} (a : Cycle O x v) :
    x.axis.x%3≠0 ∧ form x.axis≤809 ∧
    ∃ y w, Cycle O y w ∧ Edge m t x.d v w ∧ act (rot x.d) x.axis=sm 3 y.axis := by
  obtain ⟨h,k,p⟩ := a
  obtain ⟨j,w,e,f⟩ := advance g h
  obtain ⟨_,u,r,s,l⟩ := (transition H g (x:=x) ⟨_,h⟩ j ⟨_,f⟩).resolve_left (by omega)
  exact ⟨r,s,_,_,⟨f,O.nextK k e,u⟩,e,l⟩

end Fan.Lane.Grid.State

namespace Fan.Lane.Grid.State

def inner (u v : Vec) : ℤ := 2*u.x*v.x+3*u.y*v.y+6*u.z*v.z
def delta (u v : Vec) : Vec := sub (sm (form u) v) (sm (inner u v) u)

lemma orthogonal (u v : Vec) : inner u (delta u v)=0 := by
  simp only [inner,delta,form,sub,sm]
  ring

lemma delta_form (u v : Vec) :
    form (delta u v)=form u*(form u*form v-inner u v^2) := by
  have aux (p q : ℤ) :
      form (sub (sm p v) (sm q u))=p^2*form v-2*p*q*inner u v+q^2*form u := by
    simp only [form,sub,sm,inner]; ring
  rw [delta,aux];ring

lemma delta_transport {d : ℕ} {u v w y : Vec} (hd : d<3)
    (a : act (rot d) u=sm 3 y) (b : act (rot d) v=sm 3 w) :
    act (rot d) (delta u v)=sm 3 (delta y w) ∧ act (back3 d) (delta y w)=sm 3 (delta u v) := by
  have hi : inner (act (rot d) u) (act (rot d) v)=9*inner u v := by
    interval_cases d <;> simp [inner,act,dot,rot] <;> ring
  have n := rot_form ⟨_,hd⟩ u
  dsimp only at n
  rw [a,b] at hi
  rw [a] at n
  have he : inner y w=inner u v := by simp only [inner,sm] at hi ⊢;linarith
  have hf : form y=form u := by simp only [form,sm] at n ⊢;linarith
  have z : act (rot d) (delta u v)=sm 3 (delta y w) := by
    rw [delta,delta,act_sub,act_sm,act_sm,a,b,hf,he]
    simp only [sub,sm];congr 1 <;> ring
  refine ⟨z,?_⟩
  have c := back_rot ⟨d,hd⟩ (delta u v)
  dsimp only at c
  rw [z,act_sm] at c
  generalize act (back3 d) (delta y w)=q at *
  cases q;simp only [sm,Vec.mk.injEq] at c ⊢;omega

lemma modlift {d e : ℕ} {u v w z : Vec} (hd : d<3) (he : e<3)
    (hu : u.x%3≠0) (h : inner u v=0)
    (a : act (back3 d) v=sm 3 w) (b : act (rot e) v=sm 3 z) : Dvd 3 v := by
  have x : 3∣v.x := by
    have z1 : 3∣2*u.x*v.x := by
      unfold inner at h
      exact ⟨-(u.y*v.y+2*u.z*v.z),by linarith only [h]⟩
    have h3 : Prime (3:ℤ) := by norm_num <;> decide
    exact (h3.dvd_or_dvd z1).resolve_left (fun H =>
      hu (Int.emod_eq_zero_of_dvd ((h3.dvd_or_dvd H).resolve_left (by decide))))
  have i : 3∣v.y+v.z := by
    interval_cases d <;> norm_num [back3,act,dot,sm] at a <;> omega
  have j : 3∣v.y-v.z := by
    interval_cases e <;> norm_num [rot,act,dot,sm] at b <;> omega
  exact ⟨x,by omega,by omega⟩

lemma lift_delta {d e : ℕ} {u v w z : Vec} {p : ℤ} (hp : p≠0) (hd : d<3) (he : e<3)
    (hu : u.x%3≠0) (h : inner u v=0)
    (a : act (back3 d) v=sm 3 w) (b : act (rot e) v=sm 3 z)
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
  have c : inner u x=0 := by
    apply (mul_eq_zero.mp (show p*inner u x=0 by simp only [inner,sm] at h ⊢;linarith)).resolve_left hp
  have r := modlift hd he hu c (cancel a) (cancel b)
  rw [mul_comm]
  exact ⟨mul_dvd_mul_left _ r.1,mul_dvd_mul_left _ r.2.1,mul_dvd_mul_left _ r.2.2⟩

end Fan.Lane.Grid.State

namespace Fan.Lane.Grid.State

variable {m t : ℤ} {O : Orbit m t} {x y : State} {v w : Vec}

def Before (O : Orbit m t) : ℕ → State → Vec → Prop
 | 0,_,_ => True
 | n+1,y,w => ∃ x v, Cycle O x v ∧ Edge m t x.d v w ∧
     act (rot x.d) x.axis=sm 3 y.axis ∧ Before O n x v

lemma cut {n : ℕ} (h : Before O (n+1) x v) : Before O n x v := by
  induction n generalizing x v with
  | zero => trivial
  | succ n ih =>
    obtain ⟨y,w,a,b,c,d⟩ := h
    exact ⟨y,w,a,b,c,ih d⟩

theorem lift_many (H : Registry) (g : World m t) (n : ℕ) (a : Cycle O x v)
    (h : Before O n x v) : Dvd (3^n) (delta x.axis v) := by
  induction n generalizing x v with
  | zero => simp [Dvd]
  | succ n ih =>
    have s := ih a (cut h)
    obtain ⟨y,w,b,c,d,e⟩ := h
    have r := ih b e
    obtain ⟨l,_,z,u,f,j,k⟩ := continues H g a
    have q := ih f (cut (show Before O (n+1) z u from ⟨x,v,a,j,k,cut ⟨y,w,b,c,d,e⟩⟩))
    rw [pow_succ']
    exact lift_delta (pow_ne_zero n (by decide)) c.lt j.lt l (orthogonal _ _)
      (delta_transport c.lt d c.rot).2 (delta_transport j.lt k j.rot).1 s r q

lemma reaches (H : Registry) (g : World m t) (n : ℕ) (a : Cycle O x v) :
    ∃ y w, Cycle O y w ∧ Before O n y w := by
  induction n with
  | zero => exact ⟨x,v,a,trivial⟩
  | succ n ih =>
    obtain ⟨y,w,b,h⟩ := ih
    obtain ⟨_,_,z,u,f,j,k⟩ := continues H g b
    exact ⟨z,u,f,y,w,b,j,k,h⟩

lemma no_delta (H : Registry) (g : World m t) (a : Cycle O x v) (n : ℕ)
    (h : Before O n x v) : (3:ℤ)^n ≤ 809^2*m := by
  have uv := (continues H g a)
  have pos : 0<form x.axis := by
    have hx : x.axis.x≠0 := by intro e;exact uv.1 (by rw [e];decide)
    unfold form
    nlinarith only [sq_pos_of_ne_zero hx,sq_nonneg x.axis.y,sq_nonneg x.axis.z]
  have high : 809 < m := by
    have e : 1 ≤ t := g.ht
    nlinarith only [g.hi,e]
  have hv : form v=m := by
    obtain ⟨_,_,_,p,_⟩ := a.1
    exact p.a.1
  have D := lift_many H g n a h
  have lower : 3^n ≤ form (delta x.axis v) := by
    by_cases r : delta x.axis v=⟨0,0,0⟩
    · have dv : Dvd (inner x.axis v) (sm (form x.axis) v) := by
        simp only [delta,sub,sm,Vec.mk.injEq,sub_eq_zero] at r
        exact ⟨⟨x.axis.x,r.1⟩,⟨x.axis.y,r.2.1⟩,⟨x.axis.z,r.2.2⟩⟩
      have di := O.primitive a.2.1 _ _ dv
      have eq := delta_form x.axis v
      rw [hv,r,show form ⟨0,0,0⟩=0 by decide] at eq
      have eq' := sub_eq_zero.mp ((mul_eq_zero.mp eq.symm).resolve_left pos.ne')
      have le : |inner x.axis v|≤form x.axis := Int.le_of_dvd pos (by rcases abs_choice (inner x.axis v) with e|e <;> simpa [e] using di)
      have u : form x.axis*m ≤ form x.axis*form x.axis := by
        rw [eq']
        nlinarith only [sq_abs (inner x.axis v),abs_nonneg (inner x.axis v),le]
      have := le_of_mul_le_mul_left u pos
      have := uv.2.1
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
  refine lower.trans ?_
  rw [delta_form,hv]
  have k : form x.axis≤809 := uv.2.1
  calc
    _ ≤ form x.axis*(form x.axis*m) := mul_le_mul_of_nonneg_left (sub_le_self _ (sq_nonneg _)) pos.le
    _ = (form x.axis)^2*m := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith) (by omega)

end Fan.Lane.Grid.State

namespace Fan.Lane.Grid.State

theorem impossible (H : Registry) {m t : ℤ} (g : World m t) (O : Orbit m t)
    {v : Vec} (hv : Fits m t v) (hk : O.K v) : False := by
  obtain ⟨b,a⟩ := initial g hv
  obtain ⟨d,w,k⟩ := step g hv
  obtain ⟨e,z,f⟩ := step g k.b
  obtain ⟨x,u,h⟩ := enters H g O (x:=⟨b,d,e⟩) ⟨a,w,z,k,f⟩ hk
  let n := (809^2*m).toNat
  have hp : (n:ℤ)<3^n := by exact_mod_cast (Nat.lt_pow_self (by decide : 1<3) (n:=n))
  obtain ⟨y,q,p,l⟩ := reaches H g n h
  have hi := no_delta H g p n l
  unfold n at hp hi;omega

def Supply := ∀ m t : ℤ, t%3≠0 → 0 < m → m%3=2 → m%4=1 ∨ m%4=2 →
    ∃ (O : Orbit m t) (v : Vec), Fits m t v ∧ O.K v

theorem two_primes (H : Registry) (s : Supply) {n : ℕ} {t : ℤ} (ho : n%2=1)
    (ht : 0<t) (h3 : t%3≠0) (h5 : Split5 (6*(n:ℤ)-t^2)) (h11 : Split11 (6*(n:ℤ)-t^2))
    (hi : 11265*t^2 < 6*(n:ℤ)) : Cone n t := by
  by_contra bad
  let m := 6*(n:ℤ)-t^2
  have h : World m t :=
    ⟨ht,h3,h5,h11,by unfold m;omega,fun _ e => failing ht bad e.1 e.2⟩
  have hh : 0 < m := lt_of_le_of_lt (by positivity) h.hi
  have hm : m%3=2 := by have := sq_three t; unfold m; omega
  have hf : m%4=1 ∨ m%4=2 := by have := sq_four t; unfold m; omega
  obtain ⟨O,v,hv,hk⟩ := s _ _ h3 hh hm hf
  exact impossible H h O hv hk

set_option maxHeartbeats 1000000 in
lemma select (n c : ℕ) (h : n%5≠1) (h' : n%5≠4) (hc : Coeff c) :
    ∃ j : Fin 8, let m := 6*(n:ℤ)-(required c*8^j.val)^2
                 Split5 m ∧ Split11 m := by
  have pat : ∀ a : Fin 55, a.val%5≠1 → a.val%5≠4 → ∀ u : Fin 5,
      (u.val=1 ∨ u.val=2 ∨ u.val=4) → ∃ j : Fin 8,
      let m := 6*(a.val:ℤ)-(required u.val*8^j.val)^2
      Split5 m ∧ Split11 m := by
    unfold Split5 Split11
    decide +kernel
  obtain ⟨j,q⟩ := pat ⟨n%55,by omega⟩ (by dsimp;omega) (by dsimp;omega)
    ⟨c,by unfold Coeff at hc;omega⟩ hc
  refine ⟨j,?_⟩
  simp only [Split5,Split11] at q ⊢
  omega

theorem high (H : Registry) (s : Supply) {n c : ℕ} (ho : n%2=1)
    (hn : 132117317193564161 ≤ n) (h : n%5≠1) (h' : n%5≠4) (hc : Coeff c) :
    Good n c := by
  obtain ⟨j,a,b⟩ := select n c h h' hc
  let t := required c*8^j.val
  have e : 0<t ∧ t≤8388608 ∧ t%3≠0 := by
    unfold t
    rcases hc with rfl|rfl|rfl <;> fin_cases j <;> decide
  have hi : 11265*t^2<6*(n:ℤ) := by nlinarith only [hn,e.1,e.2.1]
  have f := two_primes H s ho e.1 e.2.2 a b hi
  apply good_of_rep (s:=t) (rep_of_cone e.1.le f)
  right
  have q : (c:ℤ)*required c=1 ∨ (c:ℤ)*required c=8 := by
    rcases hc with rfl|rfl|rfl <;> decide
  unfold t;rw [← mul_assoc]
  rcases q with q|q
  · exact ⟨j.val,by rw [q,one_mul]⟩
  · exact ⟨j.val+1,by rw [q,pow_succ']⟩

#print axioms high
end Fan.Lane.Grid.State
namespace Fan.Lane.Grid.State
lemma clean_dvd {n a : ℤ} {v : Vec} (hs : Lane.Clean v) (hp : 0<N v)
    (hx : n∣a*v.x) (hy : n∣a*v.y) (hz : n∣a*v.z) : n∣a := by
  have all {x y : ℤ} (h : n∣a*x) (e : n∣a*y) : n∣a*↑(Int.gcd x y) := by
    rw [Int.gcd_eq_gcd_ab,mul_add,← mul_assoc,← mul_assoc]
    exact dvd_add (dvd_mul_of_dvd_left h _) (dvd_mul_of_dvd_left e _)
  let d := Int.gcd v.x v.y
  let g := Int.gcd (d:ℤ) v.z
  have gd : (g:ℤ) ∣ (d:ℤ) := Int.gcd_dvd_left _ _
  have gx := gd.trans (Int.gcd_dvd_left v.x v.y)
  have gy := gd.trans (Int.gcd_dvd_right v.x v.y)
  have gz : (g:ℤ) ∣ v.z := Int.gcd_dvd_right _ _
  have hh := Lane.no_large hs gx gy gz
  have h0 : (g:ℤ)≠0 := by
    intro e
    rw [e,zero_dvd_iff] at gx gy gz
    simp [N,dot,gx,gy,gz] at hp
  have eq : (g:ℤ)=1 := by nlinarith only [hh,show (1:ℤ)≤g by omega]
  have b : n∣a*↑g := all (all hx hy) hz
  rwa [eq,mul_one] at b

theorem supply (three : Three) : Supply := by
  intro m t ht hm h3 h4
  obtain ⟨v,hv,e,g⟩ := Lane.init (t:= -t) three (by omega) hm h3 h4
  have a : Fits m t v := ⟨e,by omega⟩
  let K := fun u => Clean u ∧ Fits m t u
  have s : ∀ {u w : Vec} {d : ℕ}, K u → Edge m t d u w → K w := by
    intro u w d k f
    have z := f.b.2
    exact ⟨step_clean (i:=⟨d,f.lt⟩) (by omega) k.1 f.rot,f.b⟩
  have p : ∀ {u : Vec}, K u → ∀ n b : ℤ, Dvd n (sm b u) → n∣b := by
    intro u k n b h
    have pos : 0<N u := by
      have z : 0<form u := k.2.1.symm ▸ hm
      simp only [N,dot,form] at z ⊢
      nlinarith only [z,sq_nonneg u.x,sq_nonneg u.y,sq_nonneg u.z]
    exact clean_dvd k.1 pos h.1 h.2.1 h.2.2
  exact ⟨⟨K,s,p⟩,v,a,hv,a⟩

end Fan.Lane.Grid.State

theorem smallerOdd {n c : ℕ} (hn : n%2=1) (hi : 132117317193564161 ≤ n)
    (h1 : n%5≠1) (h4 : n%5≠4) (hc : Coeff c) : Good n c := by
  apply Fan.Lane.Grid.State.high _ _ hn hi h1 h4 hc
  · exact ⟨Fan.Lane.Grid.State.zones,Fan.Lane.Grid.State.shields⟩
  · exact Fan.Lane.Grid.State.supply OMAmo302465R1H1Legendre.legendre_three_squares

theorem odd9 {n c : ℕ} (ho : n%2=1) (hi : 3381951118576109748225 ≤ n) (hc : Coeff c) :
    Good n c := by
  by_cases h : n%5=1 ∨ n%5=4
  · exact odd_five ho h hc hi
  exact smallerOdd ho (by omega) (by omega) (by omega) hc

def SmallOddGap := ∀ n : ℕ, n%2=1 → ¬3 ∣ n → 25000000≤n → n<132117317193564161 →
    n%5≠1 → n%5≠4 → ∀ c : ℕ, Coeff c → Good n c

theorem partial9 (hg : SmallOddGap) (ho : OtherOdd) (he : Gap25) : Target ∧ CubeTarget := by
  apply partial7 _ ho he
  intro n hn h3 hi h1 h4 c hc
  rcases lt_or_ge n 132117317193564161 with e|e
  · exact hg n hn h3 hi e h1 h4 c hc
  · exact smallerOdd hn e h1 h4 hc
theorem odd9_cubes {n : ℕ} {c : ℤ} (ho : n%2=1) (hn : 3381951118576109748225≤n)
    (hc : c ∈ ({1,2,4} : Finset ℤ)) :
    ∃ x y z w : ℕ, y ≤ z ∧ n = x^2 + y^2 + z^2 + w^2 ∧
      ∃ m : ℕ, c * (2 * (x:ℤ) + y - z) = (m:ℤ)^3 := by
  simp only [Finset.mem_insert,Finset.mem_singleton] at hc
  obtain ⟨x,y,z,w,le,h,g⟩ := odd9 ho hn (c:=c.toNat) (by unfold Coeff;omega)
  rw [Int.toNat_of_nonneg (by omega : 0≤c)] at g
  refine ⟨x,y,z,w,le,h.symm,?_⟩
  rcases g with g|⟨j,e⟩
  · exact ⟨0,by simpa using g⟩
  · refine ⟨2^j,?_⟩
    rw [e];push_cast;rw [← pow_mul,mul_comm,pow_mul];rfl

#print axioms smallerOdd
#print axioms odd9
#print axioms odd9_cubes
#print axioms partial9
end PowerEight
