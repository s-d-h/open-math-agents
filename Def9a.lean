import Def7
namespace PowerEight

namespace Fan.Lane.Grid

def det3 (a b c : Vec) : ℤ :=
  a.x*(b.y*c.z-b.z*c.y)+a.y*(b.z*c.x-b.x*c.z)+a.z*(b.x*c.y-b.y*c.x)

def conflict (a b c d : Vec) : Bool :=
  decide (0<det3 a b c) && decide (det3 d b c≤0) &&
  decide (det3 a d c≤0) && decide (det3 a b d≤0)

lemma incompatible {a b c d v : Vec} (h : conflict a b c d=true)
    (ha : 0<dot a v) (hb : 0<dot b v) (hc : 0<dot c v) (hd : 0<dot d v) : False := by
  simp only [conflict,Bool.and_eq_true,decide_eq_true_eq] at h
  have e : det3 a b c * dot d v = det3 d b c*dot a v+
      det3 a d c*dot b v+det3 a b d*dot c v := by
    simp only [det3,dot];ring
  have high := mul_pos h.1.1.1 hd
  rw [e] at high
  exact high.not_ge (add_nonpos (add_nonpos (mul_nonpos_of_nonpos_of_nonneg h.1.1.2 ha.le)
    (mul_nonpos_of_nonpos_of_nonneg h.1.2 hb.le)) (mul_nonpos_of_nonpos_of_nonneg h.2 hc.le))

abbrev Test := ℤ × Vec × Vec

def Valid (t : ℤ) (v : Vec) (r : Test) : Prop :=
  0 < r.1 ∧ (2*dot r.2.1 v < t*r.1 ∨
  (3*dot r.2.2 v < 2*dot r.2.1 v ∧ -3*dot r.2.2 v < 2*dot r.2.1 v))

def unitA : Vec := ⟨1,0,0⟩
def unitB : Vec := ⟨0,1,0⟩
def unitC : Vec := ⟨0,0,1⟩

def fallback : Test := (1,unitA,unitB)

def assess (L : List Test) (u : Vec) : ℕ → ℕ → List Vec → ℕ
 | 0, _, _ => 0
 | k+1, n, A =>
   if n=0 then 0 else
   let i := n%32
   if i<27 then
     let f := L.getD i fallback
     let r := assess L u k (n/32) (sub (sm f.1 u) (sm 64 f.2.1)::A)
     assess L u k r (add (sm 2 f.2.1) (sm 3 f.2.2)::sub (sm 2 f.2.1) (sm 3 f.2.2)::A)
   else
     let row := fun j => A.getD j u
     if conflict (row (n/32%32)) (row (n/1024%32)) (row (n/32768%32)) (row (i-27)) then
       n/1048576 else 0

lemma zero (L : List Test) (u : Vec) (k : ℕ) (A : List Vec) : assess L u k 0 A=0 := by
  cases k <;> simp [assess]

lemma atD {α : Type} {P : α → Prop} {L : List α} {d : α}
    (H : ∀ r ∈ L, P r) (h : P d) (i : ℕ) : P (L.getD i d) := by
  by_cases g : i < L.length
  · simp only [List.getD,List.getElem?_eq_getElem g,Option.getD_some]
    exact H _ (List.getElem_mem _)
  · simpa only [List.getD,List.getElem?_eq_none (not_lt.mp g),Option.getD_none] using h

theorem sound {t : ℤ} {v u : Vec} {L : List Test} (ht : 0<t)
    (h : ∀ r ∈ L, Valid t v r) (hf : Valid t v fallback) (hu : 32*t ≤ dot u v)
    (k n : ℕ) (A : List Vec) (ha : InCone v A) : assess L u k n A=0 := by
  induction k generalizing n A with
  | zero => rfl
  | succ k ih =>
    rw [assess]
    split
    · rfl
    dsimp only
    split
    · obtain ⟨hp,e⟩ := atD h hf (n%32)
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
end Fan.Lane.Grid

namespace Fan.Lane.Grid

def dirs : List Mat :=
  [⟨unitA,unitB,unitC⟩,⟨neg unitA,unitB,unitC⟩,⟨unitB,unitA,unitC⟩,
   ⟨neg unitB,unitA,unitC⟩,⟨unitC,unitA,unitB⟩,⟨neg unitC,unitA,unitB⟩]

def border (u : Mat) : List Vec :=
  let d := sm 65 u.a
  [add d (sm 64 u.b), sub d (sm 64 u.b), add d (sm 64 u.c),sub d (sm 64 u.c)]

def scan (L : List Test) : List Mat → ℕ → ℕ
 | [],n => n
 | u::s,n => scan L s (assess L u.a 10 n (border u))

theorem scan_sound {t : ℤ} {v : Vec} {L : List Test} (ht : 0<t)
    (h : ∀ r ∈ L, Valid t v r) (hf : Valid t v fallback)
    (l : List Mat) (n : ℕ) (e : scan L l n ≠ 0) :
    n≠0 ∧ ∀ u ∈ l, 32*t≤dot u.a v → InCone v (border u) → False := by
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

def Enough (t : ℤ) (v : Vec) := 11264*t^2 < form v

lemma max_face {v : Vec} {t : ℤ} (ht : 0<t) (hi : Enough t v) :
    ∃ u ∈ dirs, 32*t≤dot u.a v ∧ InCone v (border u) := by
  have z : 32*t ≤ |v.x| ∨ 32*t ≤ |v.y| ∨ 32*t ≤ |v.z| := by
    by_contra! e
    have sb {x : ℤ} (hx : |x|<32*t) : x^2≤1024*t^2 := by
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

lemma reject {v : Vec} {t : ℤ} {L : List Test} {n : ℕ} (ht : 0<t) (hi : Enough t v)
    (h : ∀ r ∈ L, Valid t v r) (hb : Blur t v) (e : scan L dirs n ≠ 0) : False := by
  have hf : Valid t v fallback := by
    simpa [Valid,fallback,dot,unitA,unitB,Blur] using hb
  obtain ⟨u,hu,h1,h2⟩ := max_face ht hi
  exact (scan_sound ht h hf dirs n e).2 _ hu h1 h2

end Fan.Lane.Grid

namespace Fan.Lane.Grid

def card (p : ℕ) := if p=3 then 3 else p+1

def R11 : ℕ → Mat
 | 0 => ⟨⟨5,-12,0⟩,⟨8,5,0⟩,⟨0,0,11⟩⟩
 | 1 => ⟨⟨5,12,0⟩,⟨8,-5,0⟩,⟨0,0,-11⟩⟩
 | 2 => ⟨⟨-7,6,12⟩,⟨4,-5,12⟩,⟨4,6,1⟩⟩
 | 3 => ⟨⟨-7,6,-12⟩,⟨4,-5,-12⟩,⟨-4,-6,1⟩⟩
 | 4 => ⟨⟨-7,-6,12⟩,⟨4,5,12⟩,⟨-4,6,-1⟩⟩
 | 5 => ⟨⟨-7,-6,-12⟩,⟨4,5,-12⟩,⟨4,-6,-1⟩⟩
 | 6 => ⟨⟨8,-9,-3⟩,⟨6,7,6⟩,⟨-1,-3,10⟩⟩
 | 7 => ⟨⟨8,-9,3⟩,⟨6,7,-6⟩,⟨1,3,10⟩⟩
 | 8 => ⟨⟨8,9,-3⟩,⟨6,-7,6⟩,⟨1,-3,-10⟩⟩
 | 9 => ⟨⟨8,9,3⟩,⟨6,-7,-6⟩,⟨-1,3,-10⟩⟩
 | 10 => ⟨⟨11,0,0⟩,⟨0,7,-12⟩,⟨0,6,7⟩⟩
 | _ => ⟨⟨11,0,0⟩,⟨0,7,12⟩,⟨0,-6,7⟩⟩

def R (p i : ℕ) := if p=3 then rot i else if p=5 then r5 (i+1) else R11 i
def flipSign (x : Mat) : Mat := ⟨x.a,neg x.b,neg x.c⟩
def U : Mat := ⟨unitA,unitB,neg unitC⟩
def S : Mat := ⟨unitA,neg unitB,neg unitC⟩
def signed (p i : ℕ) := if i<card p then R p i else flipSign (R p (i-card p))
def raw (p q : ℕ) : ℕ :=
  if p=3 ∧ q=5 then 0xa0888a000880c0045110500611280080a51299502625210042004009084a1302040a20501140a853 else
  if p=3 ∧ q=11 then 0x99108c05140c0560928868a437119506028029183451048ac6e521d8e84a11080886848238cc32160a10c9202138c4b60628128aa381214c62270112494500316c7055058284410088946647240d02c19 else
  if p=5 ∧ q=3 then 0x191c0e251412c10451401c064610128142a0012446210391490250409484010189880240511000292 else
  if p=5 ∧ q=11 then 0x3b28570b9321ec86174a9415482589dd50a93d1942c522021176934099cca7a54aa108402905926bb33244f6645cae0a0950b90d04aa24961368a1908c0805130dcc0111c8a046324526c6e260281022603ca816eb63186c8818491449485581e14ea60d188325520a0cb694401a0c41a5329d06412a865285b34a4036635b2dca2920c1110a4a2315c762a1a8900602148e0c2101b09c4835150ec70290100c2061 else
  if p=11 ∧ q=3 then 0x21106e0f278d82a41010b80e20238b802410a9146e36218481833260c828562b890222803120222922090960f179282a2d011080e4013908022d0a894ae561781818531611828361b9402254030d022491 else
  0xa83098b51319918740a0b10e475994cdc2b05a1164523503c54a5478a8247222a29560e199cc88ab421a41ea1218a11005209b9042957204ca4804a88424f54810d083151aca0915688022b045928c00d1a8b1585503218d8941a030cea729acd1c0b15990a4b2450bc1445378286492529a8962e09a4d484b322245e4151820d02550a38c409271850aa81490802af2489110630522d607126800625035aa9002d0

def code (p q i j : ℕ) := (raw p q >>> (9*(card q*i+j)))%512
def hop (p q i j : ℕ) := code p q i j%16
def carry (p q i j : ℕ) := code p q i j/16

def back (p i : ℕ) : ℕ := ((if p=5 then 0x233200 else 0xab8998233211) >>> (4*i))%16
def mir (p i : ℕ) : ℕ := ((if p=5 then 0x234501 else 0xba6789234501) >>> (4*i))%16
def turn (p i : ℕ) : ℕ := ((if p=5 then 0x452310 else 0xab8967452310) >>> (4*i))%16

structure Duo where
  a : ℕ
  b : ℕ
  deriving DecidableEq

def Duo.map (f : ℕ → ℕ) (x : Duo) : Duo := ⟨f x.a,f x.b⟩
def Duo.ord (x : Duo) : Duo := if x.a < x.b then x else ⟨x.b,x.a⟩

structure Board where
  x : Duo
  y : Duo
  deriving DecidableEq

def Board.go (b : Board) (d : ℕ) : Board :=
  ⟨(b.x.map (hop 3 5 d)).ord,(b.y.map (hop 3 11 d)).ord⟩

def pairCode (p k : ℕ) := ((if p=5 then 0x453534252423151413120504030201 else
0xab9b9a8b8a897b7a79786b6a6968675b5a595857564b4a49484746453b3a3938373635342b2a292827262524231b1a19181716151413120b0a090807060504030201) >>> (8*k))%256

def key (p k : ℕ) : Duo := ⟨pairCode p k/16,pairCode p k%16⟩

def board (k : ℕ) : Board := ⟨key 5 (k/66),key 11 (k%66)⟩

def nine (b : Board) (D : ℤ) (F : Mat) : List Test :=
  let p := fun i => comp (R 5 i) F
  let q := fun i => comp (R 11 i) F
  let pq := fun i j => comp (R 11 (hop 5 11 i j)) (p i)
  let useR := fun (d : ℤ) (A : Mat) => (d*D,A.a,A.b)
  [useR 1 F,useR 5 (p b.x.a),useR 5 (p b.x.b),useR 11 (q b.y.a),useR 11 (q b.y.b),
   useR 55 (pq b.x.a b.y.a),useR 55 (pq b.x.a b.y.b),
   useR 55 (pq b.x.b b.y.a),useR 55 (pq b.x.b b.y.b)]

def trials (h : ℕ) (b : Board) (d e : ℕ) : List Test :=
  let a := nine b 1 (diag 1)
  let c := b.go d
  if h=0 then a else
  a ++ nine c 3 (rot d) ++ if h=1 then [] else nine (c.go e) 9 (comp (rot e) (rot d))

def approve (h k w n : ℕ) : Prop :=
  let L := trials h (board k) (if h=1 then w else w/3) (w%3)
  scan L dirs n ≠ 0

instance (h k w n : ℕ) : Decidable (approve h k w n) := by unfold approve; infer_instance
end Fan.Lane.Grid

namespace Fan.Lane.Grid

def Kind (p : ℕ) := p=5 ∨ p=11
def Compatible (p q : ℕ) := (p=3 ∨ Kind p) ∧ (q=3 ∨ Kind q) ∧ p≠q
def Law (p q : ℕ) := ∀ (i : Fin (2*card p)) (j : Fin (card q)),
    hop p q i.val j.val < card q ∧ carry p q i.val j.val < 2*card p ∧
    comp (signed p (carry p q i.val j.val)) (R q j.val) =
      comp (R q (hop p q i.val j.val)) (signed p i.val) ∧
    (∀ k : Fin (card q), j.val≠k.val → hop p q i.val j.val≠hop p q i.val k.val)

instance (p q : ℕ) : Decidable (Law p q) := by unfold Law;infer_instance

set_option maxHeartbeats 3000000 in
theorem laws {p q : ℕ} (h : Compatible p q) : Law p q := by
  have t : Law 3 5 ∧ Law 3 11 ∧ Law 5 3 ∧ Law 5 11 ∧ Law 11 3 ∧ Law 11 5 := by
    decide +kernel
  rcases t with ⟨a,b,c,d,e,f⟩
  rcases h with ⟨rfl|rfl|rfl,rfl|rfl|rfl,h⟩ <;> first | exact (h rfl).elim | assumption

def conjugate (p i j : ℕ) (Z : Mat) :=
  let A := comp (R p j) Z
  let B := comp Z (R p i)
  A=B ∨ A=flipSign B

def Symmetries (p : ℕ) := ∀ i : Fin (card p),
   back p i.val < card p ∧
    (comp (R p (back p i.val)) (R p i.val)=diag (p^2:ℤ) ∨
     comp (R p (back p i.val)) (R p i.val)=flipSign (diag (p^2:ℤ))) ∧
   mir p i.val < card p ∧ turn p i.val < card p ∧
   conjugate p i.val (mir p i.val) S ∧ conjugate p i.val (turn p i.val) U ∧
   ∀ j : Fin (card p), i.val≠j.val →
     mir p i.val≠mir p j.val ∧ turn p i.val≠turn p j.val

lemma symmetries {p : ℕ} (h : Kind p) : Symmetries p := by
  rcases h with rfl|rfl <;> unfold Symmetries conjugate <;> decide +kernel

def Move (p i : ℕ) (v : Vec) := ∃ w, act (R p i) v=sm p w

lemma signed_eq {p i : ℕ} (h : i<card p) : signed p i=R p i := by simp [signed,h]

lemma coprime {p q : ℕ} (h : Compatible p q)
    {a b : Vec} (e : sm p b=sm q a) : ∃ c, b=sm q c ∧ a=sm p c := by
  refine ⟨⟨b.x/q,b.y/q,b.z/q⟩,?_⟩
  rcases h with ⟨rfl|rfl|rfl,rfl|rfl|rfl,h⟩ <;> first
  | exact (h rfl).elim
  | cases a;cases b;norm_num [sm] at *;omega

lemma commute {p q i j : ℕ} {v w u : Vec} (h : Compatible p q)
    (hi : i<2*card p) (hj : j<card q) (a : act (signed p i) v=sm p w) (b : act (R q j) v=sm q u) :
    ∃ z, act (R q (hop p q i j)) w=sm q z ∧ act (signed p (carry p q i j)) u=sm p z := by
  have e := (laws h ⟨i,hi⟩ ⟨j,hj⟩).2.2.1
  have E := congrArg (fun M => act M v) e.symm
  dsimp only at E
  rw [act_comp,act_comp,a,b,act_sm,act_sm] at E
  exact coprime h E

lemma jumped {p q i j : ℕ} {v w : Vec} (h : Compatible p q)
    (hi : i<card p) (hj : j<card q) (a : act (R p i) v=sm p w) (b : Move q j v) :
    Move q (hop p q i j) w := by
  obtain ⟨u,hu⟩ := b
  rw [← signed_eq hi] at a
  obtain ⟨z,g,_⟩ := commute h (by omega) hj a hu
  exact ⟨z,g⟩

end Fan.Lane.Grid

namespace Fan.Lane.Grid

def Fits (m t : ℤ) (v : Vec) : Prop := form v=m ∧ 3 ∣ v.x+t
def Split11 (m : ℤ) := m%11=2 ∨ m%11=6 ∨ m%11=7 ∨ m%11=8 ∨ m%11=10
def Split5 (m : ℤ) := m%5=1 ∨ m%5=4
structure World (m t : ℤ) : Prop where
   ht : 0<t
   h3 : t%3≠0
   h5 : Split5 m
   h11 : Split11 m
   hi : 11264*t^2 < m
   hb : ∀ v, Fits m t v → Blur t v

lemma rot11_form (i : Fin 12) (v : Vec) :
    form (act (R11 i.val) v)=121*form v := by
  fin_cases i <;> simp [form,R11,act,dot] <;> ring

theorem scale_form {p i : ℕ} (h : p=3 ∨ Kind p) (hi : i<card p) (v : Vec) :
    form (act (R p i) v)=(p:ℤ)^2*form v := by
  rcases h with rfl|rfl|rfl
  · exact rot_form ⟨i,hi⟩ v
  · exact r5_form ⟨i+1,Nat.succ_lt_succ hi⟩ v
  · exact rot11_form ⟨i,hi⟩ v

lemma scale_mod {p i : ℕ} (h : Kind p) (hi : i<card p) (v : Vec) :
    (act (R p i) v).x%3=((p:ℤ)*v.x)%3 := by
  rcases h with rfl|rfl <;> norm_num [card] at hi <;> interval_cases i <;>
    norm_num [R,r5,R11,act,dot] <;> omega

lemma transfer {p i : ℕ} {v w : Vec} {m t : ℤ} (h : p=3 ∨ Kind p) (hi : i<card p)
    (hv : Fits m t v) (e : act (R p i) v=sm p w) (hw : p=3 → w.x%3=v.x%3) : Fits m t w := by
  have f := scale_form h hi v
  rw [e,hv.1] at f
  refine ⟨?_,?_⟩
  · simp only [form,sm] at f
    have : (p:ℤ)^2*form w=(p:ℤ)^2*m := by unfold form;linarith only [f]
    exact mul_left_cancel₀ (pow_ne_zero 2 (by rcases h with rfl|rfl|rfl <;> decide)) this
  · have g := hv.2
    rcases h with hp|hp
    · have := hw hp
      omega
    have a := scale_mod hp hi v
    rw [e] at a
    rcases hp with rfl|rfl <;> norm_num [sm] at a <;> omega

end Fan.Lane.Grid
namespace Fan.Lane.Grid
def T5 : ℕ := 0x502030400000000004500000000231314151200003524000000000000230305040200151312140000000000452400003500000000004514121315000204050300000000002335000024001215141300000000002300000000450403020500002435000034000025000034250000002534000025000034000101010100
def T11 : ℕ := 0x48007b00006a0059000000005a003829004b0000006b00490000000058007a23005700002b3a0000460089030a0804070605090b0200151b1612191813171a1400003900004a5b00002800678a00270000000036009b4500003b005647002a0000000026009a00008b0037000079000035000024000068ab1815131b17161a1214190000006a480000597b0000005b00003900002800004a67290000004b5a0000003800008a0000362700009b0045006b0000584900007a0023470000002a3b00000056003a00005700004600002b8900008b260000379a0000000603050a09080b0402070000792400000000356800ab0000002b46573a0000008900368a000000009b2700457b00000059480000006a00040903070b0a0602080500002a0056000047003b0000004b0038000029005a0000121715191a1b18141613009a00000037260000008b0000586b000000007a4900230000004a28395b0000006735007900000000680024ab4900006b00007a0000582316181a151213141b1917003b47000000000000562a00000059007b6a0048000000003a4600000000572b0089005b2800000000394a0067000037009a8b00260000005a29000000000000384b0008060b030405020a0709002700008a00009b0000364500000079352468000000ab0000563b00002a4700000028004a000000005b0039670b05070803020906040a00000000496b7a5800000023596a0000000000007b4800378b0000000000009a2600000000278a9b36000000451a13191615141718121b0046002b000000003a0057890000385a00004b2900000000240000796800003500ab0000294b00005a3800000057003a000000002b0046891b12181714151619131a00000000369b8a2700000045269a0000000000008b3700487b0000000000006a5900000000587a6b49000000230a04060902030807050b0039005b000000004a0028670000472a00003b5600000000350000687900002400ab3600009b00008a0000274509070a020504030b0608004b38000000000000295a00000026008b9a0037000000004a3900000000285b0067002b5700000000463a0089000048006a7b00590000002a56000000000000473b0017191b141312151a1816005800007a00006b0000492300000068243579000000ab0000005b39284a0000006700497a000000006b5800238b00000026370000009a00131614181b1a1915171200005a0029000038004b0000003b0047000056002a0000050802060a0b07030904006a00000048590000007b0000279b000000008a3600450000003a57462b0000008924006800000000790035ab0702040b08090a0503060000009a370000268b0000002b00004600005700003a89560000003b2a0000004700007a0000495800006b0023009b0000273600008a0045380000005a4b00000029004a00002800003900005b6700007b590000486a0000001914121a16171b1315180000683500000000247900ab0037008b00009a0026000000002a004756003b0000009b00360000000027008a45002800005b4a0000390067141a1713181912161b1500020b0905060704080a0300004600003a2b00005700897a00580000000049006b2300004b002938005a0000000059006a00007b0048000068000024000035000079ab00007800253400690000003400000069780000002500006900250000340078000078340000000000002569000000257800006934000000000034690000782500000069250000000000003478000078003400002500690000250000007869000000340000006900342500780000000101010101010101010100

def hit (p : ℕ) (r : ℤ) := if p=5 then Split5 r else Split11 r
instance (p : ℕ) (r : ℤ) : Decidable (hit p r) := by
  unfold hit Split5 Split11
  split <;> infer_instance

def Pair (p : ℕ) (v : Vec) (x : Duo) : Prop :=
  x.a < x.b ∧ x.b < card p ∧ Move p x.a v ∧ Move p x.b v

def Allowed (v : Vec) (b : Board) := Pair 5 v b.x ∧ Pair 11 v b.y

def point3 (p x y z : ℕ) :=
  let n := ((if p=5 then T5 else T11) >>> (8*((x*p+y)*p+z)))%256
  Duo.mk (n/16) (n%16)

def TestPair (p : ℕ) (v : Vec) (x : Duo) : Prop :=
  x.a < x.b ∧ x.b < card p ∧ Dvd p (act (R p x.a) v) ∧ Dvd p (act (R p x.b) v)

instance (p : ℕ) (v : Vec) (x : Duo) : Decidable (TestPair p v x) := by
  unfold TestPair;infer_instance

def Residues (p : ℕ) := ∀ x y z : Fin p,
  let v : Vec := ⟨x.val,y.val,z.val⟩
  hit p (form v) → TestPair p v (point3 p x.val y.val z.val)

instance (p : ℕ) : Decidable (Residues p) := by unfold Residues;infer_instance

set_option maxHeartbeats 5000000 in
theorem residues {p : ℕ} (hp : Kind p) : Residues p := by
  rcases hp with rfl|rfl <;> decide +kernel

lemma pull {v u : Vec} {p : ℕ} (e : Along p v u) {i : ℕ} (h : Dvd p (act (R p i) u)) :
    Move p i v := by
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩,⟨c,hc⟩⟩ := (e.act _).dvd h
  exact ⟨⟨a,b,c⟩,by rw [sm,← ha,← hb,← hc]⟩

theorem source {p : ℕ} {v : Vec} (hp : Kind p) (h : hit p (form v)) :
    ∃ x, Pair p v x := by
  let u : Vec := ⟨v.x%p,v.y%p,v.z%p⟩
  have a : form u%p=form v%p := by
    simp [u,form,Int.add_emod,Int.mul_emod,sq]
  have g : hit p (form u) := by
    rcases hp with rfl|rfl <;> norm_num [hit,Split5,Split11] at a h ⊢ <;> rwa [a]
  have r : 0 < p := by rcases hp with rfl|rfl <;> decide
  have hv {x : ℤ} : (x%p).toNat<p := by
    have := Int.emod_lt_of_pos x (show 0<(p:ℤ) by omega)
    omega
  have pos (x : ℤ) := Int.emod_nonneg x (show (p:ℤ)≠0 by omega)
  have A := residues hp ⟨_,hv (x:=v.x)⟩ ⟨_,hv (x:=v.y)⟩ ⟨_,hv (x:=v.z)⟩
  simp only [Int.toNat_of_nonneg (pos _)] at A
  obtain ⟨i,j,k,l⟩ := A g
  have E : Along p v u := by
    refine ⟨1,?_⟩
    simp only [u,sub,sm,Dvd,one_mul]
    exact ⟨by rw [Int.dvd_iff_emod_eq_zero,Int.sub_emod]; simp,
      by rw [Int.dvd_iff_emod_eq_zero,Int.sub_emod]; simp,
      by rw [Int.dvd_iff_emod_eq_zero,Int.sub_emod]; simp⟩
  exact ⟨_,i,j,pull E k,pull E l⟩
end Fan.Lane.Grid

namespace Fan.Lane.Grid

variable {p q i j : ℕ} {v w : Vec} {m t : ℤ}

lemma pair_sort {x : Duo} (ha : x.a<card p) (hb : x.b<card p)
    (h : x.a≠x.b) (u : Move p x.a v) (z : Move p x.b v) : Pair p v x.ord := by
  unfold Duo.ord
  split
  · exact ⟨by omega,hb,u,z⟩
  · exact ⟨show x.b<x.a by omega,ha,z,u⟩

lemma image_pair {x : Duo} (hq : Pair q v x) (f : ℕ → ℕ)
    (hf : ∀ j, j<card q → f j<card q ∧
      (Move q j v → Move q (f j) w) ∧ ∀ a, a<card q → j≠a → f j≠f a) :
    Pair q w (x.map f).ord := by
  obtain ⟨l,r,a,b⟩ := hq
  obtain ⟨g,u,y⟩ := hf _ (l.trans r)
  obtain ⟨h,z,_⟩ := hf _ r
  exact pair_sort g h (y _ r l.ne) (u a) (z b)

lemma Pair.hop {x : Duo} (h : Compatible p q) (hi : i<card p)
    (hv : Pair q v x) (a : act (R p i) v=sm p w) :
    Pair q w (x.map (Grid.hop p q i)).ord := by
  apply image_pair hv
  intro j hj
  have e := laws h ⟨i,by omega⟩ ⟨j,hj⟩
  exact ⟨e.1, jumped h hi hj a,fun b hb => e.2.2.2 ⟨b,hb⟩⟩

lemma go_pair {b : Board} {d : ℕ} (hv : Allowed v b) (hd : d<3)
    (e : act (rot d) v=sm 3 w) : Allowed w (b.go d) :=
  ⟨Pair.hop (p:=3) (q:=5) ⟨Or.inl rfl,Or.inr (Or.inl rfl),by decide⟩ hd hv.1 e,
   Pair.hop (p:=3) (q:=11) ⟨Or.inl rfl,Or.inr (Or.inr rfl),by decide⟩ hd hv.2 e⟩

lemma flip_act (M : Mat) (v : Vec) : act (flipSign M) v=act S (act M v) := by
  simp [act,flipSign,S,unitA,unitB,unitC,dot,neg,sm]
  constructor <;> ring

lemma alter {Z : Mat} (h : conjugate p i j Z) (mv : Move p i v) :
    Move p j (act Z v) := by
  obtain ⟨w,hw⟩ := mv
  unfold Move
  rw [← act_comp]
  rcases h with h|h
  · rw [h,act_comp,hw,act_sm];exact ⟨_,rfl⟩
  · rw [h,flip_act,act_comp,hw,act_sm,act_sm];exact ⟨_,rfl⟩

def mirror (b : Board) : Board := ⟨(b.x.map (mir 5)).ord,(b.y.map (mir 11)).ord⟩
def reverse (b : Board) : Board := ⟨(b.x.map (turn 5)).ord,(b.y.map (turn 11)).ord⟩

lemma symm_pair {x : Duo} (hp : Kind p) (hv : Pair p v x) :
    Pair p (act S v) (x.map (mir p)).ord ∧ Pair p (act U v) (x.map (turn p)).ord := by
  constructor
  · apply image_pair hv
    intro j hj
    obtain ⟨_,_,hm,_,u,_,l⟩ := symmetries hp ⟨j,hj⟩
    exact ⟨hm,alter u,fun a ha ne => (l ⟨a,ha⟩ ne).1⟩
  · apply image_pair hv
    intro j hj
    obtain ⟨_,_,_,ht,_,u,l⟩ := symmetries hp ⟨j,hj⟩
    exact ⟨ht,alter u,fun a ha ne => (l ⟨a,ha⟩ ne).2⟩

lemma symm_board {b : Board} (hv : Allowed v b) :
    Allowed (act S v) (mirror b) ∧ Allowed (act U v) (reverse b) := by
  obtain ⟨a,c⟩ := symm_pair (Or.inl rfl) hv.1
  obtain ⟨d,e⟩ := symm_pair (Or.inr rfl) hv.2
  exact ⟨⟨a,d⟩,c,e⟩

lemma world_pair (g : World m t) (hv : Fits m t v) (h : Kind p) :
    ∃ x, Pair p v x := by
  apply source h
  rw [hv.1]
  rcases h with rfl|rfl
  · exact g.h5
  · exact g.h11

lemma initial (g : World m t) (hv : Fits m t v) : ∃ b, Allowed v b := by
  obtain ⟨x,h⟩ := world_pair g hv (Or.inl rfl)
  obtain ⟨y,u⟩ := world_pair g hv (Or.inr rfl)
  exact ⟨⟨x,y⟩,h,u⟩

lemma back_pair (g : World m t) (hv : Fits m t w) (hp : Kind p) (hi : i<card p)
    (e : act (R p i) v=sm p w) :
    ∃ j, j < card p ∧ Pair p w (Duo.mk (back p i) j).ord := by
  obtain ⟨ha,a,_⟩ := symmetries hp ⟨i,hi⟩
  have b : Move p (back p i) w := by
    have r : act (diag (p^2:ℤ)) v=sm p (sm p v) := by
      simp [act,diag,sm,dot];constructor <;> [ring;constructor <;> ring]
    have h : ∃ z, act (comp (R p (back p i)) (R p i)) v=sm p (sm p z) := by
      rcases a with a|a
      · exact ⟨v,by rw [a,r]⟩
      · exact ⟨act S v,by rw [a,flip_act,r,act_sm,act_sm]⟩
    obtain ⟨z,hz⟩ := h
    rw [act_comp,e,act_sm] at hz
    have ne : (p:ℤ)≠0 := by rcases hp with rfl|rfl <;> decide
    refine ⟨z,?_⟩
    generalize act (R p (back p i)) w=u at *
    cases u;simp only [sm,Vec.mk.injEq,mul_right_inj' ne] at *
    exact hz
  obtain ⟨x,r,s,f,l⟩ := world_pair g hv hp
  by_cases h : back p i=x.a
  · exact ⟨x.b,s,pair_sort ha s (by change back p i≠x.b;omega) b l⟩
  exact ⟨x.a,r.trans s,pair_sort ha (r.trans s) h b f⟩
end Fan.Lane.Grid

namespace Fan.Lane.Grid

variable {m t : ℤ} {p i d e : ℕ} {v w z : Vec} {b : Board}

structure Edge (m t : ℤ) (d : ℕ) (v w : Vec) : Prop where
  lt : d<3
  rot : act (Lane.rot d) v=sm 3 w
  a : Fits m t v
  b : Fits m t w

def Path (m t : ℤ) (b : Board) (d e : ℕ) (v : Vec) : Prop :=
  Allowed v b ∧ ∃ w z, Edge m t d v w ∧ Edge m t e w z

def Realized (m t : ℤ) (b : Board) (d e : ℕ) := ∃ v, Path m t b d e v

lemma step (g : World m t) (hv : Fits m t v) : ∃ d w, Edge m t d v w := by
  have := hv.2
  have := g.h3
  obtain ⟨d,w,f,r⟩ := route (v:=v) (by have := hv.2; omega)
  exact ⟨d.val,w,d.isLt,f,hv,transfer (p:=3) (i:=d.val) (Or.inl rfl) d.isLt hv f (fun _ => r)⟩

lemma sign_fit (h : Fits m t v) : Fits m t (act S v) ∧ Fits m t (act U v) := by
  simpa [Fits,form,act,dot,S,U,unitA,unitB,unitC,neg,sm] using h

def reflect (d : ℕ) := if d=0 then 0 else 3-d
def keep (j : ℕ) (v : Vec) := if j=0 then act S v else v
def twist (j : ℕ) (v : Vec) := if j=2 then act S (act U v) else act U v

lemma Edge.mirror (h : Edge m t d v w) :
    Edge m t (reflect d) (act S v) (keep d w) := by
  obtain ⟨a,f,hv,hw⟩ := h
  refine ⟨by unfold reflect;split <;> omega,?_,(sign_fit hv).1,?_⟩
  · interval_cases d <;> norm_num [keep,reflect,Lane.rot,S,unitA,unitB,unitC,act,sm,dot,neg] at f ⊢ <;> omega
  · unfold keep;split
    · exact (sign_fit hw).1
    · exact hw

lemma Edge.turn (h : Edge m t d v w) : Edge m t (min d 1) (act U w) (twist d v) := by
  obtain ⟨a,f,hv,hw⟩ := h
  refine ⟨by omega,?_,(sign_fit hw).2,?_⟩
  · interval_cases d <;> norm_num [twist,Lane.rot,S,U,unitA,unitB,unitC,act,sm,dot,neg] at f ⊢ <;> omega
  · unfold twist;split
    · exact (sign_fit (sign_fit hv).2).1
    · exact (sign_fit hv).2

lemma backwards (h : Edge m t d v w) (k : ℕ) :
    ∃ u, Edge m t (if d=0 then 0 else if k=2 then 2 else 1) (twist k w) u := by
  by_cases a : k=2
  · exact ⟨_,by simpa [a,twist,show reflect (min d 1)=(if d=0 then 0 else 2) by unfold reflect;split_ifs <;> omega]
                    using h.turn.mirror⟩
  · exact ⟨_,by simpa [a,twist,show min d 1=if d=0 then 0 else 1 by split <;> omega] using h.turn⟩

lemma Path.rev (f : Path m t b d e v) :
    Realized m t (reverse ((b.go d).go e)) (min e 1) (if d=0 then 0 else if e=2 then 2 else 1) := by
  obtain ⟨a,w,z,h,g⟩ := f
  obtain ⟨u,r⟩ := backwards h e
  exact ⟨_,(symm_board (go_pair (go_pair a h.lt h.rot) g.lt g.rot)).2,_,u,g.turn,r⟩

lemma Path.mir (f : Path m t b d e v) :
    Realized m t (mirror b) (reflect d) (if d=0 then reflect e else e) := by
  obtain ⟨a,w,z,h,g⟩ := f
  refine ⟨_,(symm_board a).1,_,(if d=0 then keep e z else z),h.mirror,?_⟩
  by_cases r : d=0
  · simpa [r,keep] using g.mirror
  · simpa [r,keep] using g

lemma Edge.shift {x : Vec} (a : Edge m t d v w) (hp : Kind p)
    (hi : i<2*card p) (f : act (signed p i) v=sm p x) (hx : Fits m t x) :
    ∃ y, Edge m t (hop p 3 i d) x y ∧ act (signed p (carry p 3 i d)) w=sm p y := by
  have c : Compatible p 3 := ⟨.inr hp,.inl rfl,by rcases hp with rfl|rfl <;> decide⟩
  obtain ⟨y,r,s⟩ := commute c hi (j:=d) a.lt f a.rot
  have t' := laws c ⟨i,hi⟩ ⟨d,a.lt⟩
  refine ⟨y,⟨t'.1,r,hx,?_⟩,s⟩
  generalize he : carry p 3 i d=k at s
  have tlt : k<2*card p := he ▸ t'.2.1
  unfold signed at s
  split at s
  · exact transfer (Or.inr hp) (by assumption) a.b s (by intro h;exact (c.2.2 h).elim)
  rename_i hn
  rw [flip_act] at s
  have e' := congrArg (act S) s
  rw [act_sm] at e'
  have ss (v : Vec) : act S (act S v)=v := by
    cases v;simp [act,unitA,unitB,unitC,dot,S,sm,neg]
  rw [ss] at e'
  have hy := transfer (Or.inr hp) (i:=k-card p) (by omega) a.b e'
    (by intro h; exact (c.2.2 h).elim)
  simpa only [ss] using (sign_fit hy).1

end Fan.Lane.Grid

namespace Fan.Lane.Grid

variable {m t D : ℤ} {p i d e : ℕ} {v w z : Vec} {b : Board} {F : Mat}

lemma test_ok (g : World m t) (h : Fits m t w) (hd : 0<D) (f : act F v=sm D w) :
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

lemma append_step {q : ℤ} {A : Mat} (a : act F v=sm D w) (f : act A w=sm q z) :
    act (comp A F) v=sm (q*D) z := by
  rw [act_comp,a,act_sm,f]
  simp only [sm];congr 1 <;> ring

lemma move_test (g : World m t) (h : Fits m t w) (hd : 0<D) (f : act F v=sm D w)
    (hp : Kind p) (hi : i<card p) (u : Move p i w) :
    Valid t v (p*D,(comp (R p i) F).a,(comp (R p i) F).b) := by
  obtain ⟨x,hx⟩ := u
  have e : p≠3 := by rcases hp with rfl|rfl <;> decide
  have a : 0<(p:ℤ) := by rcases hp with rfl|rfl <;> decide
  exact test_ok g (transfer (.inr hp) hi h hx (by intro f;exact (e f).elim)) (mul_pos a hd) (append_step f hx)

lemma both_test (g : World m t) (h : Fits m t w) (hd : 0<D) (f : act F v=sm D w)
    {j : ℕ} (hi : i<6) (hj : j<12) (u : Move 5 i w) (a : Move 11 j w) :
    let A := comp (R 11 (hop 5 11 i j)) (comp (R 5 i) F)
    Valid t v (55*D,A.a,A.b) := by
  obtain ⟨x,hx⟩ := u
  have C : Compatible 5 11 := ⟨.inr (.inl rfl),.inr (.inr rfl),by decide⟩
  have B := jumped C hi hj hx a
  have X := transfer (p:=5) (Or.inr (Or.inl rfl)) hi h hx (by intro r;omega)
  have l := move_test g X (mul_pos (show 0<((5:ℕ):ℤ) by decide) hd) (append_step f hx)
    (Or.inr rfl) (laws C ⟨i,by change i<12;omega⟩ ⟨j,hj⟩).1 B
  dsimp only
  norm_num [← mul_assoc] at l
  exact l

lemma nine_ok (g : World m t) (h : Fits m t w) (hd : 0<D) (f : act F v=sm D w)
    (a : Allowed w b) : ∀ x ∈ nine b D F, Valid t v x := by
  obtain ⟨⟨i,j,k,l⟩,⟨r,s,u,z⟩⟩ := a
  have p {a : ℕ} := move_test (i:=a) g h hd f (p:=5) (Or.inl rfl)
  have q {a : ℕ} := move_test (i:=a) g h hd f (p:=11) (Or.inr rfl)
  have t' {a b : ℕ} := both_test (i:=a) (j:=b) g h hd f
  simp only [nine,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  exact ⟨by simpa using test_ok g h hd f,p (i.trans j) k,p j l,q (r.trans s) u,q s z,
    t' (i.trans j) (r.trans s) k u,t' (i.trans j) s k z,t' j (r.trans s) l u,t' j s l z⟩

theorem trials_ok (g : World m t) (f : Path m t b d e v) (h : ℕ) :
    ∀ r ∈ trials h b d e, Valid t v r := by
  obtain ⟨a,w,z,x,y⟩ := f
  have h1 := nine_ok g x.a (by decide : (0:ℤ)<1)
    (show act (diag 1) v=sm 1 v by simp [act,sm,diag,dot]) a
  have b' := go_pair a x.lt x.rot
  have h2 := nine_ok g x.b (by decide : (0:ℤ)<3) x.rot b'
  have h3 := nine_ok g y.b (by decide : (0:ℤ)<9) (append_step x.rot y.rot) (go_pair b' y.lt y.rot)
  unfold trials;dsimp only
  split
  · exact h1
  split <;> simp only [List.append_nil,List.forall_mem_append] <;> tauto

end Fan.Lane.Grid
namespace Fan.Lane.Grid
def banKeys : ℕ := 0xadb0acc2ac82abc4aa52a8d5a787a6b7a595949693a893a79290922591d691639127909790378ff28f628f228ee78e528de08d578c418be28bb58b158ad78ad18ac28aa68aa58aa38a488a038a0189d789c389a68986895788c688b388158786871786f5865585e785c085a0859385858550850384f284b2848784228256822481c781b181a7818173917381720271f27192711168e16851681167a1674166a16681664166316611530252f052e252e052d25260523251d051b251a0516051505130510050f2508050304fe24fb04e124da04d904d724d104d004cf04ce24ce04cb24ca24ca04c724bc04ba24ba14b904b104ab04a414a2049f149f049e1499249814961496049504941491248f148f048e048a148a04892487248514841471146c246a2467146114551453244f244d044a0445244404371435143504342422242114202420141b241a141814170416141522f8000900070005000300010
def axKeys : ℕ := 0x1da70967c1987065fc25670757c248ed91db669e76a79e28a78629df8a78219e27a78159e392476491f8647df91cae19a98619a17a68689618a585e96191f8627e179f85c7e181d8686e185a85e6a199785c56182082b95e5657a18de85d7a74de65379e8db6236e379b75e6de75b61d6e1bd88606214589a155a8558d549d5527e131f7cc
def book : ℕ → ℕ
  | 0 => 0x4c130a4c130a19b0784b21791123b632a50c0771221124ce4d94ca4962f12594d11424ea2312311924a111a27124b8551923911423912f912b27101a01a01a1121120763593591f134a18a1121a91a91a901901901917917911211219a2d911a3812714b91124b945412a4aa11a1241293cb12b2634d112c1121844012713693690753e31123a10180180181521524d10741a94c111a38411a23c4f14c34ee1a91e412227c2713911223910170170174d94d249225a11a3c51941223813f64a94a91311311310733b13b11234e24c94c236114a01601601638114939913b36136112a82e37112307211a4da4e21732e911211211a14b11a1c91c91c92191cc21912b1311311ab1d918b1a916b1a90150150151291933423513511e911a1311313512321120140140144ea3a64cd4bc4e924b13a2aa2ca2691b11332b92b92b90711a91124b21111424b21111422da2da4f311011011034135b1615014d54e41321114b94e93624e64e211b4eb4c135c12243a4231313124e14fd49a4e94a22f14494d211a1724f911225e2d92f12f11331122f114a43a4241314c135b1224e13124fd2f14494d249a4e94a217211a4f93db25e4b91101101104d11224d112912912912912912912912912934135c1610130130134d55014e34e93624e61321114b911c4e24ec1101101100120120120110110110100100103dc25d4b91224d14d12f12f113411225d2d92f111814a13c1d21224d11111224f22ac1223534dd4e618911021918b18914311011011013211111211022323a1591591591391391392d92c92d91101101104ca1104da4f94f14f94f62521121101101101104fa11a1511511511991991101224f92eb4eb17a4e112938d37a3122324f411011011011011011017a2c313b11011011025125125114914914950a1104da1101101105031184c12da1324e211225e1121222b24f127a2ba28111011011023a1112d11991990701511511514f91222ec12938d37a4ec17a4e12323124f311225e1122da1324e22b21224f100f00f00f50a06f4da1125044c125125125100e00e00e14914914900d00d00d00c00c00c2c417a13c1101101104eb1114d34f112a4f311238d48b11238e48c11111147a4d111112213b1d21222ab4f212218906e2193544dd4e618918c14400b00b00b4f62521124fa06d1204ca06c4da00a00a00a4f14f94f91391391391591591592c92d92d913211111200900900922406b23a4a119c4a14a119b4a10080080084ec1114d400700700712a4f14f400600600627a2ba28111123a2d112112112112912912911912912811011011011011011011011011011011011011011011011011011012112112111211112912112912811011011011011011011011011012112112112412912911912112011011011011011011011011011012112112112412912911912912811011011011011011011011011012112112112912912911912912812912912912112112112911912100400400400400400400400400412312912912112112112111911900300300300300300300300300311211112912112112112912112100200200200200200200200200212912912912112112112911912100100100100100100100100100112312912912112112112911912100000000000000000000000000013513e13313613d13413e13d122
  | 1 => 0x2c12c11841712c11792d92c927212a18c1112fa4e12ac3c13c133a1194d944c09112222a0360360361511511511991111c91192e22c42aa18a1521291194091848951321291111342a111911213a2c313b26109012217138b82918a08f1111241114e14e138b4e108e3fa4c11241114f514912211203503503525211108d08c11108b1ec3d91118384fd5044e91111124f11224d91a111112a2fc12285512220a1114d34da8341a22ea36914a3413414b94b914a49911140a4b91524b93024c93014e144511948c11211108a34a4e90340340344d21123424fa4fc1114de1114d337a1123721194ab17a39124a4090330330332ba27a46213b11a2292ab2924923e915c2db1121190891da0884e91311311310320320320310310314f94434ed0300300304fc4dc5052190871112d91193091511511514fd3824ed4f41190864fc4fe5024bc4d24c94d219b4dc11918911112c34208549a1192e312a11248902f02f02f4ec1324e519a42627430130108402e02e02e11913913982312b2da16a2614a11191922c92ec2f11f102d02d02d02c02c02c2fb08334318211111902b02b02b30b3f111102a02a02a12c1124bc19b2124691111221194a22e54823e239c4bb3691111321341411410290290291122614091191123f21192912912412613992c22e51ca3591624db02802802802702702725a20249211211a1120260260261191111114f13614c13023f94d512311108282f36111237937937914a14911113b14a0814394da4b21232021220250250250240240240230230231921221194ea4eb27912b2f21111ab1d918b2f216b33a0220220221291931921d11d11d11231311314f94294d34391124d52591111110210210211193493492b11b11330200200202b91821113f54b211a31931911230a50a4f311a4f24da11235b16146a21449a1414f411a0803852ea3d611b4eb3815023823193611313a512211211a25a2ec2d93491791222e937111912111a3d91121331211121194911514911211191191291121211991991921124f242a12c3852d23db8554fb4e11121124e21121121191211212112fc13c1b91121b94ed1294da1211191194f94f94e312411a07f8313553393d222218c13111a13116c1121121491491491191211214a23553392fa1c43421521524e21291121124c215c14a4012814012b23a13a18354f14e91b11242ea1892f921218b18914314218918982a38625911222318c2b907e2b901f01f01f1242c92d91224b94ed12111911912111911912249a11a07d3563394e44e23821511511511121991c93113e12eb2aa13a14c1293914d93d24ea4d901e01e01e29c1122ab1d32c313b25121a8551bc11211220a11211201d01d01d2511123413fa1124c138c12a12c12a3563391834ea3ac1222f92811222f93d126926926928928925901c01c01c4ed1224f93f611a25947c1124a93d23954a912a37425907c12a4aa4ed11250a11912112113913913912111911918a34a11a4f64fa50119c18a11211a1c42592f31ca11214c12c2d111a2ec12c01b01b01b4b13954b111912111a11219a4f11391391128121aa21213b1d22ea13c1911913f607b2db5094f24d92b224c8d511a11a48312111211934a4a24811411241414cc8554e211219a07a4f43a519946a16149a1123863f14e91224da16c12233925a11a079
  | 2 => 0x39914b39911a13a24241141127912b1222d11a91a918b11116b18a1a11a11a11211191191d11d11d111213113111911a12141141141123209d4e918439924b17a4d93d92a917a13311912112104b04b04b4ca1191191194e91424d24c44f314114114111235b16139c2e14d92c114411912111911916211b4d94eb12c1191122391314f21194f250109c5013524fe1a204a04a04a13113113113113113113113113111a37a37237e12a4e28954f11182f119a4f149a4f22291114514f93db2c21ca28238911209b1194d904904904912111911934a4e34eb24c1192721122b212b4694691495014f45011211191194994fa4f51911191911911911910480480484c94f45013e14ea1a64f65094f515250243448a1113954c24d214a4c539250e2b24e24f25014f14f913113113118915c21918b1891431b211918912111211909a2231181e11e11e11491491491511511511223093093fa4f94ee4dc4f14f91291291291291291291291291221511511511121991c90991191182fc1194d91211191121111191181822bc11912111911915915913b1a11a11a112a1a11a118118118111a0984344eb38b2c42c24f936d4da5094b215915911218314a1181291291291291291291291291294954dc33a37e35a4f14f212a11849546b3f92622fa2c94f918411811a12c1191211191194ea31e11849547114a1241321a630a8954aa11a4b11194d43422624c92db2d42a14fa1191291721344e92fa12249543111912a8553da0972d449111a4ab48b1211191191391391224ea12238213b1d22292ab4dc4d54c11da2db1291121212d24c14d50470470474963893892e12e12da46a12a2ac12111111924228a4d51711221198552f218411146212a5011224f54f93623968951190962028554c94ba19b5111fa3491184f33024ea4e22f32e311111911849642b2d94f11114f149b1ec2ba4f34e526424b1c21d104604604611a12b11911911911104504504511a2e11f11121191192492c12c10440440441191d11a61112fb2d92f914a2f914a3591714b14b14b119b0952d211912b1114c24da48a1291291291291291291291291293813813813913598551114da36e1834e13ba11935934a49a3ab4ec3993993993b93593aa0430430434b22da11912112112104204204211a12a4a92f21124a90410410410400400403f936138903f03f03f3da14911913b11111111112c3711232c12b23f931217325911917a03e03e03e19285522a17449912203d03d03d1ab1d918b03c03c03c2412c92c91291931a11a111919a1231311313f935a4d311111937103b03b03b3f939c24b1411341411d113a1332b11122b11111291293011fa11150111a1124c42024f317a30130111911a1123890941493112fc3213c911939a50c11b4eb4eb50112211211a1194f94ba4aa2fa3ce2294f311140a1224b14b12713e12d913913913327927927926c2ca4e11111118322d44ba4da2ea3ce2ba17a4e61120934514e13db49a3b136936911234119234118118112218118118103a03a03a4b24d94d909213e12b2e139c4e303903903903803803812a46a4993091112e11c11191120370370378554f94ec4f91191ca4fa4fd5094d930a4aa1121191b13f44d114a4f45015014d11114fd3924e94ec3533ce1211891522191221891432121891891122592592692238d5
  | 3 => 0x4b13924e111011012213c1911221891e11e11c11c112218911112211141d4434f23125014f54bc1221411241411224b94f91991991991211191192d11612d112111911911a11a11a16c1191891211191194ba19b4c12da2da4c14b21111424d141d4d13124f250243a4d94f311211211211011011011011011011911a12111111049221b17446111a1191194b912a4c33f91114c111a13a24239914b3994114112794094991121111112c11128952e311a2692691101101102a913241111a11a11a1231193f111011011018439924b2321104e94d917a3d911911a1211121311314114114111211191191a11a11a11d11d11d11a91a918b12b1222d116b11118a11a1411411411411411391391391124eb4e31101101102b91112b92e212b26319b11a14a11249a2b94ae1124f11222b24db1124021121211191192d91662d92a91112b91191211213113111f11101101104ca4214f54314194db1101101101121211211223d13d12fd3921e91121121121191211211101101103693691104318554bb1101101101191211212a917a1331101101104ca4ca0a54054924824e14d24f311a47a4f91191211214fa5055064fd11935c11a11a11a22211b18c4eb16512211911a1212522a91184f116523a12111211911112c11812111911911a11a11a11912112012a5024fb4ad1124f41114b511823a1111791122c22c92e94511183db4fa4fb1191211211c411811817a16613c1211191191191211205015013f211a11a12b2144f24e28554f95011211191191114ca4da16c4f42e411a11a11a1191211204f11224f13e511a4c93a12a91183e611a4e91124f150240211814a0a40a31224b13924e119113c1221c11c11221891e11e111118912216c11918911a11a11a1191211202d11612d11211191191191211201224b94f91411241411991991994f231250111141d4434bc4f512211915115111211211223123123147a1124e11211191191115091181ca1ca12214214214212c14c13b23916623912111911911911812005a05a05a11211211211912112050211a5011211191110590590590580580581121121120570570570560560564b12624e94d93824e94e346b3f211211214c4e93ab4f11124e94e911912111911912112011216614a2e91942e93622a94a91bc4c98551211121194022ac0a229c47947911a11211282717a46a3124f25024d141e4d14d943a4f385523948b1121121120550550552d22f218a13b1a22292ab4e24f12f22d218a1a21244f130249a50105405405411912112181749a47c4d51664e40a14214c91191211203122324ec4ae1da4f34da12437a17211a4e911a3624e11191211202da2da4c14ba19b4c11114b21421211191191211191191aa49a82611a1720a03621124f505305305314114114111a1411411391391390520520521124eb4e31112b92b93113111f11191211210510510512d91662d91211191191112a92b91222b24db4ae1124f140211811819b11a14a2e212b26349a1182b94318244bb36936909f05005005011912112111211211204f04f04f1223d13d11121211213922fd1e94314194db4ca4214f504e04e04e11109e49211911a12117421b4614b912a4c311a1191191113f94c11231193f111a11a11a04d04d04d04c04c04c11a2692691322a94111111112c14094991128301182e3
  | 4 => 0x1911911911911191911101101102823891123db2c21ca1191104d913113113113113113113113113113b1d22294ea1223824dc2ab4d51291121214c11da2db4c12d24d54f93623965011224f511980f1108282f218417112211946211112a12111111946a12a2ac28a2424d54963893891101101102e12e12da37e35a4f14954dc33a12a4f21112622fa2c949546b3f91844f91111291721342a14fa1192fa4e91224d434226211a4b11192db4c92d41241321a649547114a82530a4aa12111911911a12c11931e4ea1114f11114f149542b2d91ec49b2ba1121991c91511511511191101111211191122fc1194d91191111111591591124da5094b214a1831114eb38b2c411a1104344f92c236d12a1a11a11a11a11a11811811811211191191822bc11915915913b4e22f32e34f33024ea11911111112111911911a4ab48b1391391222b24e24f24c539250e4f15014f918915c21913113113118918b1431291291291291291291291291223fa4f94ee1223093094f14dc4f91491491491e11e11e11511511511211121191b21191892231101114ba19b5112028044c93491fa11112a8163da4964311192d41104911291291291291291291291291291211211214b22da1191101101102f21124a911a12a4a911011011019282c22a1101101104991741223f93121731232c12b211925917a13b1111113da14911912c1113713f93613891101101101101101103f939c24b1101101101341411413f935a4d31231311311191113711291931a12412c92c91191a119a1ab1d918b11011011011011011024b1c21d14f34e526411011011011911911111a12b11911011011011912b11119b1102d24da4c248a14a3591712f914a2f94b14b14b11191d11a61101101102fb1112d911211911911a2e11f12c12492c13b93593aa39939939911011011011935934a1834e13ba3ab49a4ec3913598193813813814da11136e1291291291291291291291291292b11122b11d113a1331291111294054924824ca4ca1104d24e14f311a11a12b5015013f24f22144e212111911981f4f95014ca1114da4ad1124f412a5024fb4b51111121122c22c923a1111794512e91121124f15023e511a4e911240214a11911a1214eb1651222a92521121211121194f116523a12c1111123e611a4c94f11224f12a93a111212111911917a16513c12111911911912112111a47a4f95054fa50611a11a11a4fd11935c11b22218c11a11a11a16c4f42e41211191191191211213db4fa4fb1121c411211a11a11a12111911912111911913b1a22292d22f218a4e22ab4f11a21244f12f22d218a49a30250111a3624e117211a4e91211191194ae1da4f33122324ec1244da37a1104214c94d51664e412111911911912112111011011049a89547c4b12624e91101101103824d94e911211214c4e346b3f23ab4e94f111a11211229c47947917a89546a1211121191bc4c98102ac4021102e91942e911216614a2a93624a91191211191124e94e91211191193621124f611a17211011011011011211211211915115123123123112111911947a1124e150911111212111911150211a5011101101101121121121101101101211191191211191192391662391121191191421421421ca1ca12214c12c13b12111911912111911949a1aa8d511211211280523948b110110110
  | 5 => 0x1ab1d918b12b13113116b1a91a924b8181924a111a2711423913911101101102f912b2711181181103cb12b26311a12412912c4d11184b91124b911a38127112a4544aa17917911211011011019a1182d934a18a1123593591f11a91a91a939112239112227c27111011011023c4f14c311a38411a1a94ee1e41521524d11101101101a91104c13693691101844012711183e33a12b92b92b92691b11331a911011850111a1123011fa1112024c44f311013e12b4b24d94d939c2e14e311011011011011011046a12a49911111185526c2ca4e14ba2d44da17a4e61122ea3ce2ba4511104e11121191b14d930a4aa4d13f414a11211a1194eb5011224ba4f94aa4f311140a2fa3ce2294b11224b14f91191ca8024f94ec4fe4fa50918118118118118112211011011011911a11217a3013011103891493c911939a3112fc32111b50c4eb1c11191123091112e11101101103693691123db49a3b11923413411391391332713e12d927927927913b11a2292ba27a4622922ab4921121191103e915c2db1101da4e94f41191104fd3824ed4fe4fc5022d91193092191101111511511511101101104f94434ed4dc4fc5051101101101311311311101101104e91111128554fd5041224f14d92fc1228111a111112a20a12211811011011011034a4e91184d23424e14451193024c930111848c11849911140a4b94b914a1524b94b91a22ea3694d34da85534114a3414ec1324e611011011042519a2741991111c91511511512e21192c41291194092aa18a15283a1841321491221121241114f51101101104e138b4e11241114e13fa1104c117138b85526111012211018a1182a11191121291111342c313a13b49a1192e312c34211011812a48939124a4091194ab17a1101101104d11114fd4f45015014e93924ec1891522193533ce12118912214311012222a1194d944c1101101102fa4e12ac12a18c1113c13c133a1712c11792c12c11842c92d927211225925921218918922326981e4d219b4dc4bc4d24c91891191184dd1114d34fa4fc11111837a3721101111102521111103d91ec11811211a11225a2024921101101104f13614c11191111113f93024d51921221191101101104eb4ea27911011011012320212211011011013b14a11014a1491114da4394b28553611121231111103793793791101101102591111113491193494f94294d31231311311184394d51291931921101101101d11d11d11ab1d918b12b2f211116b2f233a11011011030130111013911913916a2614a185512b2da1921192c911112211919b2124692e54a248211011011030b3f111111812c4bc1821111192fb1103431101101101101101102ec2f11f11101101101101101103591624db1101101102412613991192912912e52c21ca1122614091101101101181193f23691111323e239c4bb1411341411101101102b11b11331822b91181194e91424ca1191194c44d24f31122b212b24c1192724694691491211191195014f45014fa4994f537e12a4e211a37a3724f181c11149a4f22292f119a4f14511114f948a1113961525024344d24c214a1122391314eb12c1191194f24f23524fe1a25011105011101101103e14ea1a54c94f45015094f54f61211191191101101104e334a4eb11235b1611411411412e139c4d91211191192c114411911b1624d9
  | 6 => 0x2ea1a22a531131131114a3351a233b37311a06006006012b33536e1112d12a54ae3d149c1121191191191c311a11120913414b1122d113913912b1911914f211911911111912111a1114c44c41191191191524734f316916916913b19119111115c5094494494942b224b4e911138938938938911938912a3891411231412f23441191123493491110a71322d91612d91121511511114c14b905f05f05f2f13c911149a4cb4d94d24d94d91191791421224f922a05e05e05e1121191194f211a2a64d11194f68951c22124a117a11a4b12ea2444d11114d51111114a12ca3da4c912a4e92f12ec4c111105d05d05d4991742624b94b94b905c05c05c1211191191391391113f130111912c1334bc12312312905b05b05b4a212b4d11832fa4a14cc18411913414114111911a4a130a4e14aa4c41324be4e338311a23b4a14a11193361e335927b4e918c12a11939235a3b11114f340a4b12fa1191931114a211a11a1115024fa1224f138a4f250a4e140a4c24d214a48a1114aa14a4f91710a614a1194e94ca1121111821112012012011211191191191211212092091221921991994f14f13f44434fa4fb26e4b250b1194fc1ca4fb5014e15014c91e92e12e12a62d12d111911926911127c24222128128118c1122b22ca4f14f24d53012fa1221211191193193191123f54b211a50a30a4f31211191194ed1294da4f94f94e385535533912411a1102223d218c1211191194911514911181291281124f242a19919919238512c2d21291121121521524e215c4c214a3193611313815023821223a51182d934917911a25a2ec2e91223714a23563391191211211c42fa3422112fc13c1191211211181b91b911235b16111a4f24da21446a49a1103852ea1414f411a11b3d64eb16c11211213111a1311491491494e11121123db8034fb1184e21183d911213311912111a11812112013b1d22ea8551aa21219113c1915094f24d93f61102db24c2b283716c1223394e91224da11a25a11046a16149a4f43a51993861183f14cc8334e214112414119a11811012111211911a11a4834a234a4811101101102892892591224ed4f947c1124a93f611a2593953d24a92f31ca11211a1c425912c14c2d14f64fa50118a34a11a18a19c11813913913911912112111912112011012a4aa12a3742591184ed50a4d11424ea4952f12592312311921121991c91511511513e13112eb1293914d92aa13a14c4ea3d24d912a35633938c12a12c4ea1833ac2511123411101101101183fa4c11bc11211225121a81d11820a11829c1122ab1101101102c31d313b1101221123b532a50c4d94cd4ca11219a4f111912111a1391391182b23a13a14012814014f18954e91892f92121b11242ea18918b14311035633912249a11a4e24e43821211191191224b94ed1191211201101101102b91102b92c91242d985538625914218918922311818c30a19b1104c130a4c11794b211811011011011a2ec12c3964b14b11222f93d11222f928126926926925a11a3c54d94d24921221943811311311313f64a94a93b11103b11c91c91c911a14b11a1cc2192194da4e217312311011a1182e911813b36136138114939989512a3714c236114a1234e24c91101101104bc4e924b4ea3a64cd2aa13a2ca35123211211a1311311101101101291933421101101103513511e9
  | 7 => 0x1241191194ec1121111211191191c22212124f64fa2291121191194a911934a4961923ba4e24e911211a14114113a1f913b0ad11911224c12911a11911911912912912912311a3012f22fc33a1291291291c11512111211121191491491491191211213e11f92e90ac1191921311311311211191194e415b11211a2813d91da3a13a11124e14e11b11233d912215c1114db1524e91113a93d94964c14c117a4a91122b91192b91b91b91321231191511113311194c949a4e31211191191291291291291291291291291294b237a4f14c34fb5015094d94ba2b211a14b1a111127224227c45a17211913429b30a1114ee4dc3d425119222a18a1f91112ab48c2e93d11191192510ab2c44e24e940a15915911a15915915919114a1913623a93d91224c14c18951112744db3894e93e11f51114e91192b24c911a4c91ca1f52c94e91111323d212c4011241124014ea4b511811912112111911211911211911917111a2e24b91123d219b1112b52a11c31b212918211114b1111188072eb12b1191912e916a2d42b53513511a11191f51111211111184713fa47147129247113b11a1914c11194f23924a11214ea1115044d112a30c4964ba44c11111148114112314111918c1991211111191712f21994f116118411911a1121114a13a916b21121111211a11231131131120920220935911a11238a4b44f14fa4ba4aa11211a11811a2f11221191b281323111111811912112119a4ba4ec4e91324eb12a5054e237a1123728951114e22d44d92621211121114d94d91183124b94b91891891890aa24a11881a14a1a214a3011711a21334a21231231291211121194f912b4f91831b118c12220a11147112247111114b4aa4e11524e14e14e140a11128211a23b1f61ca4e94b61e350327b8064f91223f45091111124f33521a24fc82050112111911934a11a4ca1211191114f412222a1324e91194964d214a1121198221114f21192ba1f91113811221122f91191194d14d11823091191121191211212ec4c142917412211811112112112a2992994e11191182418084ea4fa5014e15021191ca1113794591211191191111221184cc18438a4bb39c1111411341414814f93e93011123424f912211811a85511a1fa1191194ba1114f312218118111121912a2192131491112fc11a5014f44f93fa4d54e54bb5014f31111191194e13ca36d11a11a11a2021191791211191194414414410640640644e14d62d21191211210a912c2da2552532d91111c11114ad3d185512b11211a3e12d13012491192492552f11121112c911119119113b2552ab1b211912112118a1ac1522e139c8361111211211111441892f12f118b24a2d12b116b11917a1211191191932bb1923e611919a1191c311111911a12106306306325615b3ea4d111a4d12d23a13a126d1124ec11a12312127a2ba46226d4a14a11324e63b11114d24f326d43118b4cb12a18406206206212333c11211918c2b21623d12ac12111911911949a44c2f92f911926d11247b11947911124228a1194891111111351d214b4c94b24c91844f138a11912111129b3513514e14a239c1221921111714b125212a4ea2d41221111110610610612564b14b11223e911a11112c2c91211111111190a85053824fc82d1ec4fd1a21193892a53eb3eb4f150a3353aa11a11911a2fc17a4e327c33537a
  | 8 => 0x4d14d11111d11d113d39289514250114a12211011011012b4e24bb4e94fa2d21101101104c24fe4f92f92f918c1101101101331411414b35054eb5044e21113ea11912080e1194f219a4fc11119a5011111ba1194f911a1191111194e14ea23230a1114ea13a1114f14e24f91121121121191691114f42ca2f10680680684e94fa2d24fe4c24f906706706750114a1224e212c4bc1d11d113d4d14d11118003921428094f311a2411192411744992ca11a1191111ba1194f94e11194ea19a4fb1118551194f250119a1185034e21114b45054ec1193ea11a0660660662f92f918b1411341414814811114814811112ba2ba4811114b21421114b21424ba4ba4f317a4f64f14da12937a4da1da4fa1414f318a1242c11192224ea18c1101101101191211211211191191191211211991991791121121121191211211423e237a1121121121191211210650650651191211201991991791191211211181181184f24fc50519411a11a1191211201111d913c1111d913b1421421424da12937a17a4f64f11da4da4fa1232c11191414f418a4ea22218b16c11a2b116b11a2b148948911219311a11a4f24fb5061211191191423e237a1191211211181181183012813012d330130119113c1911b112312211113112224c4f24fa16c2492494a14a111a1122c218b4cb1614f14f411911a1211191191114f24f91411241411181181181114ba11a1114eb5021184f247b1111324f13623894e94424ca4f31112c214b80b3794e24da4f24f118918911a29b1c411912c14c2d11111ba22a1bb11a30212111911911011011011011011011011011011911a11a1322da4e21184e23ab3621194e211113211a2491121183623894e91111324f14ca4424f48553794e21112c214c4f24da4f11322da4e211911a11a4e21123ac0050050050050050050050050051bc11a3021111ba22a11912112029c1c311918918911a14b12b2d111912111a1111914e21125034fd1112ce1a11112cd1a11191191192d430130130128130113b1911911111311221b11241224f224b4fa1114ec5021114ba11a4f211247c1411231411114f24f91121121124f311911a4cc1614f11191211204a14a111a16b2492492c211818c4d94cb4d94d94cc4d91191191191111914e211912111a5041184fe11113211a3621194e21182491111811811814da4ba4d21111124eb4ea4fa1224f243a4f64f24c24f24f94f980138c2ca11913a1121104fc80d35211111a4f21121121121114724da4e430150211912111812311a1294924db4da4e91184fb1834794e14f14e94e41121122ca17111a1711a91a91a92692e22cc3c238311a23b2ce4e21124c21e31191211214de3828554ea2623b14da4ba4d21811811811181114ec4f243a4f64ea4fa1224c24f24f24924dc4da12411a1291124e94fc4e33015021114724da12111911111111a4f24fb85535211811811838b2ca1194f94f985511813a0ae4de38280a1191211212624ea3b123c2ce4e23c238411a4c21181e41a91a91a917111a1712e22692cb4f14e94e31844794e11181182ca30117a46a30117a46a1181121124e11191421194ca1114d249a4f320c1ac1d94954d94ca2fa2134fa1411441891891991992fa4e94ec11a12c35112a1122e91211191192612612611211191111211111193144a24d1121119119381381381
  | 9 => 0x4b91123d217111a2e211119c2b51191121191191211211191181201231124013d212b4014b54ea1111191b285511a2f11221112311114c44fc5014b237a4f14d95094ba1a11112722b211a14c27b24245a15915915915915911a14a1911912511102c33d11191194e94e240a18a1f911125119222a48b2ac2e929c30a1111721191334db4ee3d34fa4ba4aa38a4b34f111a1181111191f61113513511a11111211111da3a13a111a2813d94e11184e112215b1111b11243d91524dc4e91291291291291291291291291294c949a4e41113311191191211201b91b91322b91192b91191241514964c14c11113a93d94a917a11820920220931131131111a3591181191912e98552ec12c2d316a2b61224c14c13623a93d91118142734fb8555014f43521a211912112012111911134a11a4ca1224f322a2eb4c14291191211211221731114d14d11822f91191191193091182ba1f91111114f21191223811184964d214a1324e91191191188d54bc39b1114cb18338a1331411411211191191113794591221111114fa5014e12418554ea1195021ca12a2992991111211211194e111119a4ba4eb1191211211324e94ec37a11237212a5054e21118214e212111211912412412912c4f94f914a30117185514a1a21341a24a21891891893124b94b924a1101111211121112d34d92624d94d91114f91223f350327c85511150911823c1f61ca11128211a4b64e91e44e11524e111114c4aa4e14e140a12220a1111841b118b1224714713011123424814f93e91224f91112d21691112d21691114ba4ba4f31811811811191211211911911491291191291291291291291291294ea11950111a11a11a4e21194f213a16922930a1691194fa5024fa1311311311191211193f93f42d211a11a11a4ea1195011194e24f230a16911913a1692295024fa4fa3e119a1191194f34ec1194fd4f21211191191211191194724721221191211211811811811911911491291291291291191291291291291c11511421c11511421191191111194f44eb3e119a1194fe1194f21191211191311311313f33f92d24d94144e92ca80c4fa4db4e94eb42e16912142e15c4d94c12ca4e931911931931931931913a2412412d92d91831711191221511511511191121191191ba2ab3ca4ea4ca1211211211291291291191291281192b92b94ea3ca4ca1191121182a21692c91a11692ea1831191201101101102a14721224f34dc1181101101101712361222e948c1201231191224fa4712c44e24fe1181191211213e912b50236114a1202392392394f94f94dc1eb2321184ea3ca4ca1192b92b91181191111a11692ea2a21692c911918411a3e912c50211912112114a36111a4fa4712c31241191224fe4e211117123612206a06a06a48b2e911a2a14721220690690694db4f311117917917912c4b34f21121121123924c41423924c31421291291292ca8554fa4d94134e94e94dc4ec42e15b4d942e1691212ca4c14e91291291291211211211291191211191ba2ac1191121194ea3ca4ca1711191222d92d918415115115131931931931911931924113a2412e12e12e12e12e12e12d22d211112b4b44f21791791791181181184f94f94db2392392392321ec1114ea13a11123230a1114e24f14f91191691111121121122ca4f32f12411192418554f411a4991732ca
  | _ => 0x1fa11911911a82b11a1114ba4f318a1ab15211912112139b2e18d51111431891111211212f12f118c11012b2da1191211212542552d94ad3d18391111c111111812c12011011011011911a12115c2553ea1111191194bc5014f43ca4e136d20211917911a11a11a1191211203e511919a1942bc1921c411911819119113c1112c91112ac2561b211121912a1221811812142191495014f34f91112fb11a4d53fa4e516c11917a24a2d12b11191211202491192493e12d13012f12561181101101104414414414d54e12d21691691691524744f419113c19144944949311115b50924c2b24e91101101101114c14b93c92f11182d91612d91111101321511181512f234311914112414134911834938938911911138938912a3893893ec3ec4f11193892a533550a3aa2fb17a4e411a11911a33527b37a1112091331191c411a11814c2d14ae3d149b1112d12a511911812011011011033c37411a33512c36e3113113112ea1a22a533514a1a24d11194f54f211a2a51c281b21224228a1191194791111114891184c94b24c91351d214c4f118338a11112b2c91223e911a1111211181101101101221111114b12564b11714b12521221921114ea12a2d329c3513511191211114a24e139b1101101101224f922a1191181201114c34c311912111a1191191202d23a13a14d111a4d111826d4eb27a2ba46211a1241214a126d4a12f92f911911949a44b11826d47c1623d12ab11918b2b21191211201101101104cc12a18333b1241181114d24f41324e63b143126d18c4d24d94d949a4cc4d91791191421911914f213913912c1191191183824fb8551191105064fe1eb1a24b12fa1191114f440a1111944a25024fa12211a11a11138a4f14f220920912211912112119919219920120120111118211111912112011014a11914a4f91714ca4e91184c24d214a50a4e140a11148a4aa28128118b27b2422212b21182ca2d12d11192e12e12a62691191184fc5014e11194fb1ca4c95011e94444fa4fc4f14f13f34b226e50c4b12ea2434a117a11a1114d14d52ca3da4c91111114a14e912a2f111011011012412412912c4a24d13f130111913913911113412b4bb1101101104b94b94b91191211201101101102eb4c111117349926218b12a11935927c4e935a3923b123c4a14a14e438411a3361191e430a4e14aa11911a4a11324c34be4cb1831191842fa4a11411331413012fa1224f14f24d61191211201194ca1114e111914249a4d24f311911911924b12911a1291291292f22fb33a12411a3011291291294eb1121111231191191191211204f64fa2291c222121211911812012111911913113113115c4e311812a1122e911a12b3511191211201211191112612612611111211203e11f92e911912112111911019213a1f913c11a1411411191101184954d94ca20b1ab1d92142fa4fa1891991991411431894e92fa4eb1211121191c11512111491491494951923ba4a911934a4e94e21181211191193134a24d13813813814712924714713fa47111a13c1913924a11214c11194f21114ea50316c2112111114a13a911a1181184f11611831712f219911a11911811918b1991411241411111211204964ba44b4d112a30b1111114813e11f51114dc3894e91194e92b21ca1f52c94c911a4c91114e91321291821112a11c41b211114c111
end Fan.Lane.Grid

namespace Fan.Lane.Grid

def indexD (p : ℕ) (x : Duo) := (2*p+1-x.a)*x.a/2+x.b-1-x.a
def indexB (b : Board) := indexD 5 b.x*66+indexD 11 b.y

structure State where
  b : Board
  d : ℕ
  e : ℕ

namespace State

def mark (x : State) : ℕ :=
  let k := indexB x.b
  (book (k/90) >>> (12*((k%90)*9+x.d*3+x.e)))%4096

def axis (x : State) : Vec :=
  let k := axKeys >>> (18*(x.mark%64))
  ⟨((k%64 : ℕ):ℤ)-32, ((k/64%64:ℕ):ℤ)-32, ((k/4096%64:ℕ):ℤ)-32⟩

def phase (x : State) := x.mark/64%4

def next (x : State) (f : ℕ) : State := ⟨x.b.go x.d,x.e,f⟩
def symm (x : State) : State :=
  ⟨mirror x.b,reflect x.d,if x.d=0 then reflect x.e else x.e⟩
def rev (x : State) : State :=
  ⟨reverse ((x.b.go x.d).go x.e),min x.e 1,if x.d=0 then 0 else if x.e=2 then 2 else 1⟩
def cast5 (x : State) (i j : ℕ) : State :=
  ⟨⟨(Duo.mk (back 5 i) j).ord,(x.b.y.map (hop 5 11 i)).ord⟩,
    hop 5 3 i x.d,hop 5 3 (carry 5 3 i x.d) x.e⟩
def cast11 (x : State) (i j : ℕ) : State :=
  ⟨⟨(x.b.x.map (hop 11 5 i)).ord,(Duo.mk (back 11 i) j).ord⟩,
    hop 11 3 i x.d,hop 11 3 (carry 11 3 i x.d) x.e⟩

def record (n : ℕ) := (banKeys >>> (16*n))%65536

def discharge (x : State) (n : ℕ) : Prop :=
  let a := record n
  let h := a/16384
  n<175 ∧ board (a/16%1024) = x.b ∧
   (h=0 ∨ (h=1 ∧ a%16=x.d) ∨ (h=2 ∧ a%16/3=x.d ∧ a%16%3=x.e))

def decrease (x : State) (r : ℕ) : Prop :=
  match r%8 with
  | 0 => x.symm.mark/8 < r/8
  | 1 => x.rev.mark/8 < r/8
  | 2 => ∀ j : Fin 3, (x.next j.val).mark/8 < r/8
  | 3 => ∀ j : Fin 6, j.val≠back 5 x.b.x.a → (x.cast5 x.b.x.a j.val).mark/8 < r/8
  | 4 => ∀ j : Fin 6, j.val≠back 5 x.b.x.b → (x.cast5 x.b.x.b j.val).mark/8 < r/8
  | 5 => ∀ j : Fin 12, j.val≠back 11 x.b.y.a → (x.cast11 x.b.y.a j.val).mark/8 < r/8
  | _ => ∀ j : Fin 12, j.val≠back 11 x.b.y.b → (x.cast11 x.b.y.b j.val).mark/8 < r/8

def persist (x y : State) : Prop :=
  y.mark<2048 ∨ y.phase<x.phase ∨ (x.phase=0 ∧ y.phase=0 ∧
    x.axis.x%3≠0 ∧ form x.axis≤809 ∧ act (rot x.d) x.axis=sm 3 y.axis)

def Correct (x : State) : Prop :=
  if x.mark<256 then discharge x x.mark else
  if x.mark<2048 then decrease x x.mark else
    ∀ j : Fin 3, persist x (x.next j.val)

instance (x : State) (n : ℕ) : Decidable (discharge x n) := by
  unfold discharge;infer_instance
instance (x : State) (r : ℕ) : Decidable (decrease x r) := by
  unfold decrease;split <;> infer_instance
instance (x y : State) : Decidable (persist x y) := by unfold persist;infer_instance
instance (x : State) : Decidable (Correct x) := by
  unfold Correct;split_ifs <;> infer_instance

def Zone (k : ℕ) := ∀ i : Fin 10, ∀ d e : Fin 3, Correct ⟨board (k*10+i.val),d.val,e.val⟩

instance (k : ℕ) : Decidable (Zone k) := by unfold Zone;infer_instance
end State
end Fan.Lane.Grid

namespace Fan.Lane.Grid.State
def flag (i n : ℕ) := approve (record i/16384) (record i/16%1024) (record i%16) n

instance (i n : ℕ) : Decidable (flag i n) := by unfold flag;infer_instance
end Fan.Lane.Grid.State
end PowerEight
