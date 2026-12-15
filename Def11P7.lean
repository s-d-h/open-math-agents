import Def11Core
namespace PowerEight
namespace Fan.Sieve.Runs

variable {A : Atlas} {m t : ℤ}

def digit (w : ℕ) : Fin 3 := ⟨w%3,by omega⟩

def fan (A : Atlas) (q : ℕ) : ℕ → ℕ → List Mat
  | 0,_ => pair A q
  | l+1,w => pair A q ++ liftRows (tr3 (digit w).val)
    (fan A (A.next q (digit w)) l (w/3))

def index (q l w : ℕ) := q+32*(l+6*w)

def Guard (A : Atlas) (H : ℕ) := ∀ q l w, q<32 → l≤5 → ∀ v : Vec,
    Bad v → Fails (fan A q l w) v → H.testBit (index q l w) = false

lemma guard_of_cover {q l w : ℕ} {C : Cover} (hq : q<32) (hl : l≤5)
    (h : Covers (fan A q l w) C) : Guard A (2^index q l w) := by
  intro x y z h1 h2 v b f
  rw [Nat.testBit_two_pow]
  simp only [decide_eq_false_iff_not]
  intro e
  unfold index at e
  have : q=x := by omega
  have : l=y := by omega
  have : w=z := by omega
  subst x y z
  exact eliminates h b f

lemma Guard.join {a b : ℕ} (h : Guard A a) (g : Guard A b) : Guard A (a ||| b) := by
  intro q l w hq hl v u f
  rw [Nat.testBit_or,h q l w hq hl v u f,g q l w hq hl v u f];rfl

variable (F : Bound.Flow m t)

def bits (v : Vec) : ℕ → ℕ
  | 0 => 0
  | l+1 => (F.d v).val + 3*bits (F.f v) l

lemma cut (v : Vec) (l : ℕ) :
    digit (bits F v (l+1))=F.d v ∧ bits F v (l+1)/3=bits F (F.f v) l := by
  rw [bits];constructor
  · apply Fin.ext;dsimp only [digit];omega
  · omega

lemma small (v : Vec) (l : ℕ) : bits F v l<3^l := by
  induction l generalizing v with
  | zero => simp [bits]
  | succ l ih =>
    rw [bits,pow_succ];have := ih (F.f v);omega

lemma trunc (v : Vec) {k l : ℕ} (h : k≤l) :
    bits F v l%3^k=bits F v k := by
  induction k generalizing l v with
  | zero => rw [pow_zero,bits];omega
  | succ k ih =>
    cases l with
    | zero => omega
    | succ l =>
      rw [bits,bits,pow_succ']
      have hh := ih (F.f v) (show k≤l by omega)
      have a := small F (F.f v) k
      let p := bits F (F.f v) l
      have g : p=p%3^k+3^k*(p/3^k) := (Nat.mod_add_div _ _).symm
      change p%3^k=_ at hh
      change ((F.d v).val+3*p)%(3*3^k)=_
      rw [g,mul_add,← add_assoc,← mul_assoc]
      rw [Nat.add_mul_mod_self_left,hh]
      exact Nat.mod_eq_of_lt (by omega)

lemma concrete (s : Sound A) (no : AllBad m t) (l : ℕ)
    {v : Vec} {q : ℕ} (fv : Fr m t v) (a : At A q v) :
    Fails (fan A q l (bits F v l)) v := by
  induction l generalizing v q with
  | zero => exact a.block s no fv
  | succ l ih =>
    obtain ⟨h,g⟩ := F.full v fv
    rw [fan,(cut F v l).1,(cut F v l).2]
    exact (a.block s no fv).join ((ih h (a.go s _ g)).lift (no _ h) g)

end Fan.Sieve.Runs
namespace Fan.Sieve.Runs
variable {A : Atlas} {m t : ℤ} {H : ℕ}

def clear (H q : ℕ) : ℕ → ℕ → Bool
  | 0,_ => true
  | k+1,w => clear H q k w && !(H.testBit (index q (k+1) (w%3^(k+1))))

def legal (A : Atlas) (H q : ℕ) : ℕ → ℕ → Bool
  | 0,_ => true
  | k+1,w => clear H q (k+1) w && legal A H (A.next q (digit w)) k (w/3)

variable (F : Bound.Flow m t)

lemma prefix_ok (s : Sound A) (no : AllBad m t) (g : Guard A H) (ha : A.size≤32)
    {v : Vec} {q : ℕ} (fv : Fr m t v) (a : At A q v) {k l : ℕ} (h : k≤l) (hi : l≤5) :
    clear H q k (bits F v l)=true := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [clear,ih (by omega),trunc F v h]
    have x := g q (k+1) (bits F v (k+1)) (a.1.trans_le ha) (by omega)
      v (no _ fv) (concrete F s no (k+1) fv a)
    rw [x];rfl

lemma legal_ok (s : Sound A) (no : AllBad m t) (g : Guard A H) (ha : A.size≤32)
    {v : Vec} {q : ℕ} (fv : Fr m t v) (a : At A q v) {l : ℕ} (hi : l≤5) :
    legal A H q l (bits F v l)=true := by
  induction l generalizing v q with
  | zero => rfl
  | succ k ih =>
    obtain ⟨h,t⟩ := F.full v fv
    rw [legal,prefix_ok F s no g ha fv a (le_refl _) hi,(cut F v k).1,(cut F v k).2,
      ih h (a.go s _ t) (by omega)];rfl

def Check (A : Atlas) (H : ℕ) (lab : ℕ → ℕ → Mark) (q w : ℕ) :=
  let d := digit w
  let b := lab q (w%81)
  let c := lab (A.next q d) (w/3)
  legal A H q 5 w = true → b.r≤c.r → b.r=c.r ∧ b.OK ∧ act (tr3 d.val) b.axis=sm 3 c.axis

instance (A : Atlas) (H : ℕ) (lab : ℕ → ℕ → Mark) (q w : ℕ) :
    Decidable (Check A H lab q w) := by
  unfold Check
  dsimp only
  infer_instance

structure GoodTable (A : Atlas) (H : ℕ) (lab : ℕ → ℕ → Mark) : Prop where
  active : Sound A
  size : A.size≤32
  safe : Guard A H
  valid : ∀ q : Fin A.size, ∀ w : Fin 243, Check A H lab q.val w.val

variable {lab : ℕ → ℕ → Mark}

def track (F : Bound.Flow m t) (lab : ℕ → ℕ → Mark) (q : ℕ) (v : Vec) :=
  lab q (bits F v 4)

theorem advance (V : GoodTable A H lab) (no : AllBad m t)
    {v : Vec} {q : ℕ} (fv : Fr m t v) (a : At A q v) :
    let b := track F lab q v
    let c := track F lab (A.next q (F.d v)) (F.f v)
    b.r≤c.r → b.r=c.r ∧ b.OK ∧ act (tr3 (F.d v).val) b.axis=sm 3 c.axis := by
  have x := V.valid ⟨q,a.1⟩ ⟨bits F v 5,small F v 5⟩
    (legal_ok F V.active no V.safe V.size fv a (by decide))
  dsimp only at x
  rw [(cut F v 4).1,(cut F v 4).2,show bits F v 5%81=bits F v 4 from trunc F v (by decide : 4≤5)] at x
  exact x

include F in
theorem force (V : GoodTable A H lab) (no : AllBad m t) {q : ℕ} {v : Vec} (s : At A q v)
    (f : Fr m t v) : ∃ (x : ℤ) (u : Vec), N u ≤ 1000000 ∧ Fr m t (sm x u) := by
  classical
  let possible (r : ℕ) := ∃ q v, At A q v ∧ Fr m t v ∧ (track F lab q v).r=r
  have ex : ∃ r, possible r := ⟨_,q,v,s,f,rfl⟩
  let n := Nat.find ex
  have walk {p y} (a : At A p y) (h : Fr m t y) (e : (track F lab p y).r=n) :=
    advance F V no h a (by
      rw [e]
      obtain ⟨g,z⟩ := F.full y h
      exact Nat.find_min' ex (show possible (track F lab (A.next p (F.d y)) (F.f y)).r
        from ⟨_,_,a.go V.active _ z,g,rfl⟩))
  let P (y u : Vec) := ∃ p, At A p y ∧ Fr m t y ∧
    (track F lab p y).r=n ∧ (track F lab p y).axis=u
  have go : Carries P := by
    rintro y _ ⟨p,a,h,e,rfl⟩
    obtain ⟨j,_,b⟩ := walk a h e
    obtain ⟨g,z⟩ := F.full y h
    exact ⟨F.d y,_,_,⟨_,a.go V.active _ z,g,j.symm.trans e,rfl⟩,z,b⟩
  obtain ⟨p,y,a,h,e⟩ := Nat.find_spec ex
  have ok := (walk a h e).2.1
  have eq := parallel go (show P y (track F lab p y).axis from ⟨_,a,h,e,rfl⟩) ok.1
  exact ⟨_,_,ok.2,eq ▸ h⟩

#print axioms force
end Fan.Sieve.Runs
namespace Fan.Sieve.Runs
theorem GoodTable.cone {A : Atlas} {H : ℕ} {lab : ℕ → ℕ → Mark}
    (V : GoodTable A H lab) {n : ℕ} {t : ℤ} (three : Three)
    (hn : n%16=10) (ht : Shift t) (large : 25000000≤n)
    (start : ∀ v, Fr (6*(n:ℤ)-t^2) t v → ∃ q, At A q v) : Cone n t := by
  by_contra fail
  let m := 6*(n:ℤ)-t^2
  have hm : 4000000 < m ∧ ¬16 ∣ m := by
    unfold m;rcases ht with rfl|rfl|rfl <;> norm_num <;> omega
  have ht3 : t%3≠0 := by rcases ht with rfl|rfl|rfl <;> decide
  have no := all_bad hn ht fail
  obtain ⟨i,j,k,f⟩ := existence three hn ht
  obtain ⟨q,hq⟩ := start ⟨i,j,k⟩ f
  obtain ⟨x,u,ok,g⟩ := force (Bound.generate _ _ ht3) V no hq f
  have eq : m=(x.natAbs:ℤ)^2*N u := by
    rw [Int.natCast_natAbs,sq_abs]
    change 6*(n:ℤ)-t^2=_
    rw [← g.norm];simp only [sm,N,dot];ring
  have hd : ¬4 ∣ x.natAbs := by
    rintro ⟨k,hk⟩
    apply hm.2
    exact ⟨(k:ℤ)^2*N u,by rw [eq,hk];push_cast;ring⟩
  have big : 2<x.natAbs := by
    by_contra! h
    rcases (show x.natAbs=0 ∨ x.natAbs=1 ∨ x.natAbs=2 by omega) with e|e|e <;>
      rw [e] at eq <;> norm_num at eq <;> omega
  obtain ⟨p,hp,ho,hx⟩ : ∃ p : ℕ, p%2=1 ∧ p≠1 ∧ p∣x.natAbs := by
    by_cases y : x.natAbs%2=1
    · exact ⟨_,y,by omega,dvd_refl _⟩
    exact ⟨x.natAbs/2,by omega,by omega,2,by omega⟩
  have hx' : (p:ℤ)∣(x.natAbs:ℤ) := by exact_mod_cast hx
  apply fail
  apply square_factor three hn ht hp ho
  change (p:ℤ)^2∣m
  rw [eq]
  exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hx' 2) _

#print axioms GoodTable.cone
end Fan.Sieve.Runs

namespace Fan.Sieve.P7
def R1 : Mat := ⟨⟨-6,-2,-3⟩,⟨-2,-3,6⟩,⟨-3,6,2⟩⟩
def R2 : Mat := ⟨⟨-6,-2,3⟩,⟨-2,-3,-6⟩,⟨3,-6,2⟩⟩
def R3 : Mat := ⟨⟨-3,-2,-6⟩,⟨-2,-6,3⟩,⟨-6,3,2⟩⟩
def R4 : Mat := ⟨⟨-3,-2,6⟩,⟨-2,-6,-3⟩,⟨6,-3,2⟩⟩
def R5 : Mat := ⟨⟨-2,3,-6⟩,⟨6,-2,-3⟩,⟨-3,-6,-2⟩⟩
def R6 : Mat := ⟨⟨-2,3,6⟩,⟨6,-2,3⟩,⟨3,6,-2⟩⟩
def R7 : Mat := ⟨⟨-2,6,-3⟩,⟨3,-2,-6⟩,⟨-6,-3,-2⟩⟩
def R8 : Mat := ⟨⟨-2,6,3⟩,⟨3,-2,6⟩,⟨6,3,-2⟩⟩
def keys : List Entry := [
⟨⟨-1,3,0⟩,R1,R2,(fun i => if i.val=0 then 12 else if i.val=1 then 11 else 7),(fun i => if i.val=0 then 5 else if i.val=1 then 2 else 1)⟩,
⟨⟨2,-9,2⟩,R1,R3,(fun i => if i.val=0 then 8 else if i.val=1 then 8 else 8),(fun i => if i.val=0 then 3 else if i.val=1 then 3 else 3)⟩,
⟨⟨-6,15,2⟩,R1,R4,(fun i => if i.val=0 then 9 else if i.val=1 then 0 else 10),(fun i => if i.val=0 then 2 else if i.val=1 then 5 else 6)⟩,
⟨⟨21,-30,-22⟩,R1,R5,(fun i => if i.val=0 then 11 else if i.val=1 then 7 else 12),(fun i => if i.val=0 then 3 else if i.val=1 then 5 else 4)⟩,
⟨⟨-3,42,-22⟩,R1,R6,(fun i => if i.val=0 then 7 else if i.val=1 then 12 else 11),(fun i => if i.val=0 then 1 else if i.val=1 then 5 else 2)⟩,
⟨⟨6,-3,-10⟩,R1,R7,(fun i => if i.val=0 then 0 else if i.val=1 then 10 else 9),(fun i => if i.val=0 then 1 else if i.val=1 then 4 else 6)⟩,
⟨⟨3,6,-10⟩,R1,R8,(fun i => if i.val=0 then 10 else if i.val=1 then 9 else 0),(fun i => if i.val=0 then 3 else if i.val=1 then 1 else 6)⟩,
⟨⟨6,-15,2⟩,R2,R3,(fun i => if i.val=0 then 21 else if i.val=1 then 20 else 13),(fun i => if i.val=0 then 2 else if i.val=1 then 6 else 4)⟩,
⟨⟨-2,9,2⟩,R2,R4,(fun i => if i.val=0 then 24 else if i.val=1 then 5 else 15),(fun i => if i.val=0 then 5 else if i.val=1 then 4 else 2)⟩,
⟨⟨3,-42,-22⟩,R2,R5,(fun i => if i.val=0 then 27 else if i.val=1 then 16 else 17),(fun i => if i.val=0 then 4 else if i.val=1 then 3 else 5)⟩,
⟨⟨-21,30,-22⟩,R2,R6,(fun i => if i.val=0 then 17 else if i.val=1 then 27 else 16),(fun i => if i.val=0 then 3 else if i.val=1 then 1 else 6)⟩,
⟨⟨-3,-6,-10⟩,R2,R7,(fun i => if i.val=0 then 6 else if i.val=1 then 25 else 14),(fun i => if i.val=0 then 4 else if i.val=1 then 2 else 2)⟩,
⟨⟨-6,3,-10⟩,R2,R8,(fun i => if i.val=0 then 26 else if i.val=1 then 23 else 1),(fun i => if i.val=0 then 4 else if i.val=1 then 4 else 4)⟩,
⟨⟨-2,3,0⟩,R3,R4,(fun i => if i.val=0 then 18 else if i.val=1 then 2 else 19),(fun i => if i.val=0 then 4 else if i.val=1 then 3 else 3)⟩,
⟨⟨30,-6,-13⟩,R3,R5,(fun i => if i.val=0 then 20 else if i.val=1 then 13 else 21),(fun i => if i.val=0 then 6 else if i.val=1 then 4 else 2)⟩,
⟨⟨6,30,-13⟩,R3,R6,(fun i => if i.val=0 then 13 else if i.val=1 then 21 else 20),(fun i => if i.val=0 then 3 else if i.val=1 then 5 else 1)⟩,
⟨⟨42,3,-22⟩,R3,R7,(fun i => if i.val=0 then 2 else if i.val=1 then 19 else 18),(fun i => if i.val=0 then 1 else if i.val=1 then 1 else 6)⟩,
⟨⟨30,21,-22⟩,R3,R8,(fun i => if i.val=0 then 19 else if i.val=1 then 18 else 2),(fun i => if i.val=0 then 5 else if i.val=1 then 2 else 5)⟩,
⟨⟨-6,-30,-13⟩,R4,R5,(fun i => if i.val=0 then 23 else if i.val=1 then 1 else 26),(fun i => if i.val=0 then 1 else if i.val=1 then 1 else 1)⟩,
⟨⟨-30,6,-13⟩,R4,R6,(fun i => if i.val=0 then 14 else if i.val=1 then 6 else 25),(fun i => if i.val=0 then 4 else if i.val=1 then 1 else 4)⟩,
⟨⟨-30,-21,-22⟩,R4,R7,(fun i => if i.val=0 then 3 else if i.val=1 then 4 else 22),(fun i => if i.val=0 then 3 else if i.val=1 then 6 else 2)⟩,
⟨⟨-42,-3,-22⟩,R4,R8,(fun i => if i.val=0 then 22 else if i.val=1 then 3 else 4),(fun i => if i.val=0 then 1 else if i.val=1 then 5 else 3)⟩,
⟨⟨3,2,0⟩,R5,R6,(fun i => if i.val=0 then 16 else if i.val=1 then 17 else 27),(fun i => if i.val=0 then 5 else if i.val=1 then 6 else 2)⟩,
⟨⟨9,2,-2⟩,R5,R7,(fun i => if i.val=0 then 5 else if i.val=1 then 15 else 24),(fun i => if i.val=0 then 4 else if i.val=1 then 2 else 5)⟩,
⟨⟨15,6,-2⟩,R5,R8,(fun i => if i.val=0 then 25 else if i.val=1 then 14 else 6),(fun i => if i.val=0 then 4 else if i.val=1 then 4 else 1)⟩,
⟨⟨-15,-6,-2⟩,R6,R7,(fun i => if i.val=0 then 1 else if i.val=1 then 26 else 23),(fun i => if i.val=0 then 6 else if i.val=1 then 6 else 6)⟩,
⟨⟨-9,-2,-2⟩,R6,R8,(fun i => if i.val=0 then 15 else if i.val=1 then 24 else 5),(fun i => if i.val=0 then 2 else if i.val=1 then 5 else 4)⟩,
⟨⟨3,1,0⟩,R7,R8,(fun i => if i.val=0 then 4 else if i.val=1 then 22 else 3),(fun i => if i.val=0 then 3 else if i.val=1 then 1 else 5)⟩]
def atlas : Atlas := ⟨7,28,fun q => keys.getD q ⟨⟨-1,3,0⟩,R1,R2,(fun i => if i.val=0 then 12 else if i.val=1 then 11 else 7),(fun i => if i.val=0 then 5 else if i.val=1 then 2 else 1)⟩⟩


set_option maxHeartbeats 1000000 in
set_option maxRecDepth 8192 in
theorem verified : Sound atlas := by
  refine ⟨by decide,by decide,?_⟩
  decide +kernel
def word : ℕ := 0x34400460000000000e102e300000165000000000000000000c201a40000000000a101860000000002c200000000026401c30000000000010246000000000000000001e103620023032100000000030601040000000001220223028400850000000001c60000000000000000026100020000034100e2004502e600000000000002450000000001e200000364000001630000000000c4000001a100000026030503220101000000000185000000000000000000a202c4028100000083012400000226000000000000024401e3000000000366000000a3000000000184000002c600e30000034502e20000004400000304000000220105000003230000000002650000000001c20000000300000000016100c60000000001a500810222000000000285012600000000000000c101660000000001a2000001c50000000002620000000403240000010200250000030300000043000002e50342000000e40000000001830000000000a4000002c10000000001e40243000000000361012102820000000002250086000000a50000000000000000018202c30000010603250302002100000000000000c3000000000164000001a6000001e500000000024200000363000002e1004200e50346000000000266000000000000000001c100050221000001230084000002860000010303010000000003260024000001e60000000000000000024103650000000001c4026300000000000600000000018100a60000000002c500c50000000000000000016201a302e400e6000000000041034300000000008202830224012500000000000002020143006402a5000000000061000002a3020400000146000002a10142000000000065020600000201006200000000014502a6000001410000020302a4000000660000000002a2006301440205000000000000000000000000000000000000
end Fan.Sieve.P7


namespace Fan.Sieve.P7

def Split (m : ℤ) := m%7=3 ∨ m%7=5 ∨ m%7=6

instance (m : ℤ) : Decidable (Split m) := by unfold Split;infer_instance

def code (x y z : ℕ) := (word >>> (16*((x*7+y)*7+z))) % 65536

def tagged (x y z : ℕ) :=
  let i := code x y z
  let w : Vec := ⟨x,y,z⟩
  Split (N w) →
    i/32 < atlas.size ∧ Dvd 7 (sub w (sm (i%32:ℕ) (atlas.key (i/32)).dir))

instance (x y z : ℕ) : Decidable (tagged x y z) := by
  unfold tagged
  dsimp only
  infer_instance

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem tags : ∀ x y z : Fin 7, tagged x.val y.val z.val := by decide +kernel

theorem initial {v : Vec} {m t : ℤ} (sp : Split m) (f : Fr m t v) :
    ∃ q : ℕ, At atlas q v := by
  let r (a : ℤ) : Fin 7 := ⟨(a%7).toNat,by omega⟩
  let w : Vec := ⟨(r v.x).val,(r v.y).val,(r v.z).val⟩
  have modr (a : ℤ) : ((r a).val:ℤ)=a%7 := by unfold r;dsimp;omega
  have hr : N w%7=m%7 := by
    have h : N v=m := by rw [← f.norm];simp only [N,dot];ring
    rw [← h]
    simp only [w,N,dot,modr]
    simp only [Int.add_emod,Int.mul_emod,Int.emod_emod]
  have hs : Split (N w) := by unfold Split;rw [hr];exact sp
  have H := tags (r v.x) (r v.y) (r v.z) hs
  refine ⟨_,H.1,?_⟩
  have g : Along 7 v w := by
    refine ⟨1,?_⟩
    simp only [Dvd,sub,sm,one_mul,w,modr]
    omega
  exact g.trans ⟨_,H.2⟩
end Fan.Sieve.P7

namespace Fan.Sieve.P7
open Runs
def cv0 : Cover := ⟨(.split 12 (.split 1 (.stop 0 322 965 0) (.split 3 (.stop 1600 513 2 6214) (.split 5 (.stop 0 327 968 0) (.split 7 (.stop 3456 2241 194 3079) (.split 11 (.stop 0 73 330 0) (.stop 193 323 327 193)))))) (.stop 512 1 1091 1861)),
(.split 17 (.stop 64 1 1604 134) (.stop 1 2244 1862 1)),
(.split 4 (.split 3 (.stop 128 193 1282 387) (.stop 896 385 4419 9796)) (.stop 2 837 1735 2)),
(.split 9 (.split 1 (.stop 128 257 1282 643) (.stop 320 1 1283 3524)) (.stop 3 837 1735 3)),
(.split 1 (.stop 0 513 834 451) (.stop 1 1218 69 1)),
(.split 6 (.stop 0 961 898 515) (.split 5 (.stop 448 129 14723 10244) (.stop 128 578 3527 128))),
(.split 3 (.stop 0 513 770 515) (.stop 448 2177 2179 16069)),
(.split 17 (.stop 0 2241 642 3) (.stop 896 385 29507 13380))⟩
set_option maxHeartbeats 2000000 in
theorem ban0 : Guard atlas (2^Runs.index 0 1 1) := guard_of_cover (C:=cv0) (by decide) (by decide) (by decide +kernel)
def cv1 : Cover := ⟨(.split 12 (.split 1 (.stop 0 322 965 0) (.split 24 (.stop 0 3012 1095 0) (.split 19 (.stop 2176 65 1732 5767) (.stop 0 257 963 37582)))) (.stop 512 1 1091 1861)),
(.split 17 (.stop 64 1 1604 134) (.stop 1 2244 1862 1)),
(.split 4 (.split 3 (.stop 128 193 1282 387) (.stop 896 385 4419 9796)) (.stop 2 837 1735 2)),
(.split 9 (.split 1 (.stop 256 321 1989 256) (.stop 320 1 1283 3524)) (.stop 1 836 1734 1)),
(.split 1 (.stop 0 513 834 451) (.stop 1 1218 69 1)),
(.split 5 (.stop 0 513 770 515) (.stop 448 2177 2179 16069)),
(.split 3 (.stop 0 513 770 515) (.stop 448 2177 2179 16069)),
(.split 6 (.stop 0 513 386 132) (.stop 320 1 1283 3524))⟩
set_option maxHeartbeats 2000000 in
theorem ban1 : Guard atlas (2^Runs.index 1 1 1) := guard_of_cover (C:=cv1) (by decide) (by decide) (by decide +kernel)
def cv2 : Cover := ⟨(.split 11 (.split 7 (.stop 0 962 325 0) (.split 19 (.stop 0 1092 3015 0) (.split 24 (.stop 1728 1409 130 7111) (.stop 896 1 322 37579)))) (.stop 512 1 1858 1092)),
(.split 21 (.stop 192 3329 130 197) (.stop 1 2243 1863 1)),
(.split 4 (.split 3 (.stop 128 193 1282 387) (.stop 896 385 4419 9796)) (.stop 2 837 1735 2)),
(.split 9 (.split 1 (.stop 256 321 1989 256) (.stop 320 1 1283 3524)) (.stop 1 836 1734 1)),
(.split 1 (.stop 0 513 834 451) (.stop 1 1218 69 1)),
(.split 5 (.stop 0 513 770 515) (.stop 448 2177 2179 16069)),
(.split 3 (.stop 0 513 770 515) (.stop 448 2177 2179 16069)),
(.split 6 (.stop 0 513 386 132) (.stop 320 1 1283 3524))⟩
set_option maxHeartbeats 2000000 in
theorem ban2 : Guard atlas (2^Runs.index 1 1 2) := guard_of_cover (C:=cv2) (by decide) (by decide) (by decide +kernel)
def cv3 : Cover := ⟨(.split 12 (.split 24 (.stop 64 1281 130 1668) (.split 0 (.stop 3968 1089 195 49670) (.stop 20608 4097 18754 595785))) (.stop 512 1 1091 1861)),
(.split 17 (.stop 64 1 1604 134) (.stop 1 2244 1862 1)),
(.split 4 (.split 3 (.stop 128 193 1282 387) (.stop 896 385 4419 9796)) (.stop 2 837 1735 2)),
(.split 5 (.split 0 (.split 1 (.split 9 (.stop 0 453 1095 0) (.stop 704 1602 2436 1797)) (.stop 1280 257 1090 12485)) (.stop 320 577 6211 320)) (.stop 0 641 6210 6212)),
(.split 1 (.stop 0 513 834 451) (.stop 1 1218 69 1)),
(.split 8 (.stop 0 321 386 132) (.stop 384 897 4419 9796)),
(.split 3 (.stop 0 513 770 515) (.stop 448 2177 2179 16069)),
(.split 17 (.stop 0 2241 642 3) (.stop 896 385 29507 13380))⟩
set_option maxHeartbeats 2000000 in
theorem ban3 : Guard atlas (2^Runs.index 4 1 1) := guard_of_cover (C:=cv3) (by decide) (by decide) (by decide +kernel)
def cv4 : Cover := ⟨(.split 11 (.split 24 (.stop 0 129 322 516) (.split 7 (.stop 0 327 585 0) (.stop 0 641 581 18760))) (.stop 512 1 1858 1092)),
(.split 14 (.stop 64 321 326 64) (.split 8 (.stop 704 129 642 3782) (.stop 4544 12993 3076 28165))),
(.split 4 (.split 3 (.stop 128 193 1282 387) (.stop 896 385 4419 9796)) (.stop 2 837 1735 2)),
(.split 11 (.stop 128 385 258 707) (.split 19 (.split 17 (.stop 64 65 2 515) (.stop 896 385 4420 29509)) (.stop 128 1346 9350 37575))),
(.split 1 (.stop 0 513 834 451) (.stop 1 1218 69 1)),
(.split 12 (.stop 0 65 130 4) (.stop 512 1025 1091 4164)),
(.split 3 (.stop 0 513 770 515) (.stop 448 2177 2179 16069)),
(.split 11 (.stop 0 513 258 3) (.stop 0 579 452 0))⟩
set_option maxHeartbeats 2000000 in
theorem ban4 : Guard atlas (2^Runs.index 5 1 2) := guard_of_cover (C:=cv4) (by decide) (by decide) (by decide +kernel)
def cv5 : Cover := ⟨(.split 11 (.split 9 (.split 12 (.stop 0 65 966 0) (.stop 193 322 3397 193)) (.stop 448 898 2691 12484)) (.stop 512 1 1858 1092)),
(.split 14 (.stop 64 321 326 64) (.split 7 (.stop 704 129 1154 2246) (.stop 0 641 3077 9351))),
(.split 4 (.split 3 (.stop 128 193 1282 387) (.stop 896 385 4419 9796)) (.stop 2 837 1735 2)),
(.split 7 (.split 24 (.split 9 (.stop 0 451 1093 0) (.stop 9344 1473 4354 6212)) (.stop 128 1346 9349 37574)) (.stop 320 1025 3075 9348)),
(.split 1 (.stop 0 513 834 451) (.stop 1 1218 69 1)),
(.split 12 (.stop 0 65 130 4) (.stop 512 1025 1091 4164)),
(.split 3 (.stop 0 513 770 515) (.stop 448 2177 2179 16069)),
(.split 11 (.stop 0 513 258 3) (.stop 0 579 452 0))⟩
set_option maxHeartbeats 2000000 in
theorem ban5 : Guard atlas (2^Runs.index 6 1 2) := guard_of_cover (C:=cv5) (by decide) (by decide) (by decide +kernel)
def cv6 : Cover := ⟨(.split 12 (.split 9 (.split 11 (.stop 0 65 963 0) (.stop 193 322 3398 193)) (.stop 2176 1409 450 12484)) (.stop 512 1 1091 1861)),
(.split 14 (.stop 192 321 1090 192) (.split 6 (.stop 128 129 194 1674) (.stop 0 641 3074 9352))),
(.split 6 (.split 0 (.split 9 (.stop 0 452 1094 0) (.stop 1152 3203 18756 15941)) (.stop 320 1 1283 3524)) (.stop 0 641 6210 6212)),
(.split 4 (.split 2 (.stop 128 193 1282 387) (.stop 896 385 4419 9796)) (.stop 3 837 1735 3)),
(.split 2 (.stop 0 513 770 515) (.stop 448 2177 2179 16069)),
(.split 1 (.stop 0 961 898 515) (.split 0 (.stop 448 129 14723 10244) (.stop 128 578 3527 128))),
(.split 0 (.stop 0 513 834 451) (.stop 1 1218 69 1)),
(.split 7 (.stop 0 321 386 132) (.stop 384 897 4419 9796))⟩
set_option maxHeartbeats 2000000 in
theorem ban6 : Guard atlas (2^Runs.index 9 1 1) := guard_of_cover (C:=cv6) (by decide) (by decide) (by decide +kernel)
def cv7 : Cover := ⟨(.split 11 (.split 5 (.stop 0 579 325 0) (.split 12 (.stop 0 67 327 0) (.stop 256 1665 1091 2372))) (.stop 512 1 1858 1092)),
(.split 14 (.stop 64 321 326 64) (.split 16 (.stop 64 129 1028 3398) (.stop 2048 65 3971 37578))),
(.split 6 (.split 0 (.split 9 (.stop 0 452 1094 0) (.stop 1152 3203 18756 15941)) (.stop 320 1 1283 3524)) (.stop 0 641 6210 6212)),
(.split 4 (.split 2 (.stop 128 193 1282 387) (.stop 896 385 4419 9796)) (.stop 3 837 1735 3)),
(.split 2 (.stop 0 513 770 515) (.stop 448 2177 2179 16069)),
(.split 12 (.stop 0 65 130 4) (.stop 512 1025 1091 4164)),
(.split 0 (.stop 0 513 834 451) (.stop 1 1218 69 1)),
(.split 7 (.stop 0 321 386 132) (.stop 384 897 4419 9796))⟩
set_option maxHeartbeats 2000000 in
theorem ban7 : Guard atlas (2^Runs.index 9 1 2) := guard_of_cover (C:=cv7) (by decide) (by decide) (by decide +kernel)
def cv8 : Cover := ⟨(.split 11 (.split 9 (.split 17 (.stop 64 513 2 1668) (.stop 512 1 21061 6086)) (.stop 1024 1281 2499 12484)) (.stop 512 1 1858 1092)),
(.split 14 (.stop 64 321 326 64) (.split 16 (.stop 64 129 1028 3398) (.stop 2048 65 3971 37578))),
(.split 22 (.split 0 (.stop 128 129 1410 2691) (.stop 320 1 1283 3524)) (.stop 896 7553 85954 169285)),
(.split 4 (.split 2 (.stop 128 193 1282 387) (.stop 896 385 4419 9796)) (.stop 3 837 1735 3)),
(.split 2 (.stop 0 513 770 515) (.stop 448 2177 2179 16069)),
(.split 8 (.stop 0 321 386 132) (.stop 384 897 4419 9796)),
(.split 0 (.stop 0 513 834 451) (.stop 1 1218 69 1)),
(.split 11 (.stop 0 513 258 3) (.stop 0 579 452 0))⟩
set_option maxHeartbeats 2000000 in
theorem ban8 : Guard atlas (2^Runs.index 10 1 2) := guard_of_cover (C:=cv8) (by decide) (by decide) (by decide +kernel)
def cv9 : Cover := ⟨(.split 11 (.split 24 (.stop 0 129 322 516) (.split 1 (.stop 34880 1153 16516 645063) (.stop 9536 3393 6212 9536))) (.stop 512 1 1858 1092)),
(.split 14 (.stop 64 321 326 64) (.split 8 (.stop 704 129 642 3782) (.stop 4544 12993 3076 28165))),
(.split 8 (.split 0 (.split 9 (.stop 0 451 1093 0) (.stop 448 3073 1411 6212)) (.stop 320 1 1283 3524)) (.stop 320 1025 3075 9348)),
(.split 4 (.split 2 (.stop 128 193 1282 387) (.stop 896 385 4419 9796)) (.stop 3 837 1735 3)),
(.split 2 (.stop 0 513 770 515) (.stop 448 2177 2179 16069)),
(.split 12 (.stop 0 65 130 4) (.stop 512 1025 1091 4164)),
(.split 0 (.stop 0 513 834 451) (.stop 1 1218 69 1)),
(.split 11 (.stop 0 513 258 3) (.stop 0 579 452 0))⟩
set_option maxHeartbeats 2000000 in
theorem ban9 : Guard atlas (2^Runs.index 11 1 2) := guard_of_cover (C:=cv9) (by decide) (by decide) (by decide +kernel)
def cv10 : Cover := ⟨(.split 11 (.split 2 (.stop 0 962 325 0) (.split 0 (.stop 1600 513 2 6213) (.split 6 (.stop 7552 1473 3523 6661) (.split 12 (.stop 0 71 331 0) (.stop 193 323 325 193))))) (.stop 512 1 1858 1092)),
(.split 16 (.stop 192 3329 130 197) (.stop 1 2243 1863 1)),
(.split 9 (.split 2 (.stop 128 257 642 1283) (.stop 320 1 3523 1284)) (.stop 0 836 1734 0)),
(.split 4 (.split 0 (.stop 128 193 386 1283) (.stop 896 385 9795 4420)) (.stop 1 836 1734 1)),
(.split 16 (.stop 0 2241 642 3) (.stop 896 385 29507 13380)),
(.split 0 (.stop 0 513 770 515) (.stop 448 2177 2179 16069)),
(.split 7 (.stop 0 961 898 515) (.split 8 (.stop 448 129 14723 10244) (.stop 128 578 3527 128))),
(.split 1 (.stop 0 513 386 132) (.stop 320 1 1283 3524))⟩
set_option maxHeartbeats 2000000 in
theorem ban10 : Guard atlas (2^Runs.index 13 1 2) := guard_of_cover (C:=cv10) (by decide) (by decide) (by decide +kernel)
def cv11 : Cover := ⟨(.split 12 (.split 9 (.split 11 (.stop 0 65 963 0) (.stop 193 322 3398 193)) (.stop 2176 1409 450 12484)) (.stop 512 1 1091 1861)),
(.split 14 (.stop 192 321 1090 192) (.split 6 (.stop 128 129 194 1674) (.stop 0 641 3074 9352))),
(.split 6 (.split 24 (.split 9 (.stop 0 452 1094 0) (.stop 1472 2817 10883 6212)) (.stop 1088 386 42949 44294)) (.stop 0 641 6210 6212)),
(.split 4 (.split 0 (.stop 128 193 386 1283) (.stop 896 385 9795 4420)) (.stop 1 836 1734 1)),
(.split 12 (.stop 0 513 258 3) (.stop 0 579 452 0)),
(.split 0 (.stop 0 513 770 515) (.stop 448 2177 2179 16069)),
(.split 11 (.stop 0 65 130 4) (.stop 512 1025 1091 4164)),
(.split 1 (.stop 0 513 386 132) (.stop 320 1 1283 3524))⟩
set_option maxHeartbeats 2000000 in
theorem ban11 : Guard atlas (2^Runs.index 14 1 1) := guard_of_cover (C:=cv11) (by decide) (by decide) (by decide +kernel)
def cv12 : Cover := ⟨(.split 12 (.split 24 (.stop 64 1281 130 1668) (.split 6 (.stop 0 582 328 0) (.stop 0 641 578 18761))) (.stop 512 1 1091 1861)),
(.split 14 (.stop 192 321 1090 192) (.split 5 (.stop 704 321 1027 5511) (.stop 4544 12993 28162 3075))),
(.split 12 (.stop 0 129 2 195) (.split 19 (.split 16 (.stop 64 65 2 515) (.stop 896 385 4420 29510)) (.stop 1088 386 42950 44295))),
(.split 4 (.split 0 (.stop 128 193 386 1283) (.stop 896 385 9795 4420)) (.stop 1 836 1734 1)),
(.split 12 (.stop 0 513 258 3) (.stop 0 579 452 0)),
(.split 0 (.stop 0 513 770 515) (.stop 448 2177 2179 16069)),
(.split 11 (.stop 0 65 130 4) (.stop 512 1025 1091 4164)),
(.split 1 (.stop 0 513 386 132) (.stop 320 1 1283 3524))⟩
set_option maxHeartbeats 2000000 in
theorem ban12 : Guard atlas (2^Runs.index 15 1 1) := guard_of_cover (C:=cv12) (by decide) (by decide) (by decide +kernel)
def cv13 : Cover := ⟨(.split 11 (.split 24 (.stop 0 129 322 516) (.split 0 (.stop 69824 2305 13828 868167) (.stop 44864 115521 18436 24325))) (.stop 512 1 1858 1092)),
(.split 16 (.stop 192 3329 130 197) (.stop 1 2243 1863 1)),
(.split 8 (.split 2 (.split 9 (.stop 0 451 1093 0) (.stop 1152 897 12484 12229)) (.stop 320 1 3523 1284)) (.stop 320 1025 3075 9348)),
(.split 4 (.split 0 (.stop 128 193 386 1283) (.stop 896 385 9795 4420)) (.stop 1 836 1734 1)),
(.split 16 (.stop 0 2241 642 3) (.stop 896 385 29507 13380)),
(.split 0 (.stop 0 513 770 515) (.stop 448 2177 2179 16069)),
(.split 5 (.stop 0 321 386 132) (.stop 384 897 4419 9796)),
(.split 1 (.stop 0 513 386 132) (.stop 320 1 1283 3524))⟩
set_option maxHeartbeats 2000000 in
theorem ban13 : Guard atlas (2^Runs.index 16 1 2) := guard_of_cover (C:=cv13) (by decide) (by decide) (by decide +kernel)
def cv14 : Cover := ⟨(.split 12 (.split 24 (.stop 64 1281 130 1668) (.split 1 (.stop 0 69 966 0) (.stop 7296 20993 16962 416585))) (.stop 512 1 1091 1861)),
(.split 14 (.stop 192 321 1090 192) (.split 5 (.stop 704 321 1027 5511) (.stop 4544 12993 28162 3075))),
(.split 4 (.split 1 (.stop 128 193 386 1283) (.stop 896 385 9795 4420)) (.stop 0 836 1734 0)),
(.split 5 (.split 2 (.split 3 (.split 9 (.stop 0 66 1223 0) (.stop 896 449 3586 6212)) (.stop 1280 257 1090 12484)) (.stop 320 577 6212 320)) (.stop 0 641 6210 6212)),
(.split 12 (.stop 0 513 258 3) (.stop 0 579 452 0)),
(.split 0 (.stop 0 513 386 132) (.stop 320 1 1283 3524)),
(.split 11 (.stop 0 65 130 4) (.stop 512 1025 1091 4164)),
(.split 1 (.stop 0 513 770 515) (.stop 448 2177 2179 16069))⟩
set_option maxHeartbeats 2000000 in
theorem ban14 : Guard atlas (2^Runs.index 19 1 1) := guard_of_cover (C:=cv14) (by decide) (by decide) (by decide +kernel)
def cv15 : Cover := ⟨(.split 12 (.split 9 (.split 16 (.stop 64 513 2 1669) (.stop 4352 1793 42948 120902)) (.stop 1408 1025 2370 12484)) (.stop 512 1 1091 1861)),
(.split 14 (.stop 192 321 1090 192) (.split 16 (.stop 192 257 2 963) (.stop 1 2246 1867 1))),
(.split 4 (.split 1 (.stop 128 193 386 1283) (.stop 896 385 9795 4420)) (.stop 0 836 1734 0)),
(.split 21 (.split 3 (.stop 128 129 2690 1411) (.stop 320 1 3523 1284)) (.stop 896 7553 85955 169284)),
(.split 12 (.stop 0 513 258 3) (.stop 0 579 452 0)),
(.split 0 (.stop 0 513 386 132) (.stop 320 1 1283 3524)),
(.split 5 (.stop 0 321 386 132) (.stop 384 897 4419 9796)),
(.split 1 (.stop 0 513 770 515) (.stop 448 2177 2179 16069))⟩
set_option maxHeartbeats 2000000 in
theorem ban15 : Guard atlas (2^Runs.index 20 1 1) := guard_of_cover (C:=cv15) (by decide) (by decide) (by decide +kernel)
def cv16 : Cover := ⟨(.split 12 (.split 8 (.stop 0 322 580 0) (.split 11 (.stop 0 67 324 0) (.stop 256 1665 1091 2372))) (.stop 512 1 1091 1861)),
(.split 14 (.stop 192 321 1090 192) (.split 16 (.stop 192 257 2 963) (.stop 1 2246 1867 1))),
(.split 4 (.split 1 (.stop 128 193 386 1283) (.stop 896 385 9795 4420)) (.stop 0 836 1734 0)),
(.split 7 (.split 2 (.split 3 (.split 9 (.stop 0 452 1094 0) (.stop 256 1 196 453)) (.stop 1280 257 1090 12484)) (.stop 320 577 6212 320)) (.stop 320 1025 3075 9348)),
(.split 6 (.stop 0 321 386 132) (.stop 384 897 4419 9796)),
(.split 0 (.stop 0 513 386 132) (.stop 320 1 1283 3524)),
(.split 11 (.stop 0 65 130 4) (.stop 512 1025 1091 4164)),
(.split 1 (.stop 0 513 770 515) (.stop 448 2177 2179 16069))⟩
set_option maxHeartbeats 2000000 in
theorem ban16 : Guard atlas (2^Runs.index 21 1 1) := guard_of_cover (C:=cv16) (by decide) (by decide) (by decide +kernel)
def cv17 : Cover := ⟨(.split 11 (.split 9 (.split 12 (.stop 0 65 966 0) (.stop 193 322 3397 193)) (.stop 448 898 2691 12484)) (.stop 512 1 1858 1092)),
(.split 14 (.stop 64 321 326 64) (.split 7 (.stop 704 129 1154 2246) (.stop 0 641 3077 9351))),
(.split 4 (.split 1 (.stop 128 193 386 1283) (.stop 896 385 9795 4420)) (.stop 0 836 1734 0)),
(.split 7 (.split 2 (.split 3 (.split 9 (.stop 0 452 1094 0) (.stop 256 1 196 453)) (.stop 1280 257 1090 12484)) (.stop 320 577 6212 320)) (.stop 320 1025 3075 9348)),
(.split 6 (.stop 0 321 386 132) (.stop 384 897 4419 9796)),
(.split 0 (.stop 0 513 386 132) (.stop 320 1 1283 3524)),
(.split 2 (.stop 0 961 898 515) (.split 3 (.stop 448 129 14723 10244) (.stop 128 578 3527 128))),
(.split 1 (.stop 0 513 770 515) (.stop 448 2177 2179 16069))⟩
set_option maxHeartbeats 2000000 in
theorem ban17 : Guard atlas (2^Runs.index 21 1 2) := guard_of_cover (C:=cv17) (by decide) (by decide) (by decide +kernel)
def cv18 : Cover := ⟨(.split 37 (.split 24 (.stop 640 129 706 4547) (.split 8 (.stop 18368 129 3458 37577) (.split 2 (.stop 40256 10241 5510 176906) (.stop 576 5121 7555 1223)))) (.stop 8576 2945 830530 193475)),
(.split 36 (.stop 192 257 642 10435) (.stop 11840 1025 326531 451525)),
(.split 12 (.stop 0 129 2 3) (.stop 0 67 452 0)),
(.split 11 (.stop 128 193 450 131) (.stop 0 66 453 0)),
(.split 1 (.stop 0 513 834 451) (.stop 1 1218 69 1)),
(.split 26 (.stop 0 1409 898 387) (.stop 2624 257 25859 9157)),
(.split 3 (.stop 0 513 770 515) (.stop 448 2177 2179 16069)),
(.split 24 (.stop 0 2241 2434 1667) (.stop 384 2691 45637 56391))⟩
set_option maxHeartbeats 2000000 in
theorem ban18 : Guard atlas (2^Runs.index 0 2 6) := guard_of_cover (C:=cv18) (by decide) (by decide) (by decide +kernel)
def cv19 : Cover := ⟨(.split 11 (.split 27 (.stop 0 1 707 132) (.split 12 (.stop 0 67 327 0) (.stop 1 66 452 1))) (.stop 512 1 1858 1092)),
(.split 14 (.stop 64 321 326 64) (.split 21 (.stop 64 129 1028 3398) (.stop 2048 65 3971 37578))),
(.split 4 (.split 3 (.stop 128 193 1282 387) (.stop 896 385 4419 9796)) (.stop 2 837 1735 2)),
(.split 26 (.stop 128 1537 258 707) (.stop 320 1 2819 1668)),
(.split 1 (.stop 0 513 834 451) (.stop 1 1218 69 1)),
(.split 12 (.stop 0 65 130 4) (.stop 512 1025 1091 4164)),
(.split 3 (.stop 0 513 770 515) (.stop 448 2177 2179 16069)),
(.split 11 (.stop 0 513 258 3) (.stop 0 579 452 0))⟩
set_option maxHeartbeats 2000000 in
theorem ban19 : Guard atlas (2^Runs.index 0 2 2) := guard_of_cover (C:=cv19) (by decide) (by decide) (by decide +kernel)
def cv20 : Cover := ⟨(.split 11 (.split 34 (.split 27 (.stop 512 65 2434 5123) (.split 31 (.stop 64 1 514 67) (.split 7 (.stop 1664 965 18758 1664) (.stop 128 1281 66 6215)))) (.stop 896 1 322 112840)) (.stop 512 1 1858 1092)),
(.split 14 (.stop 64 321 326 64) (.split 21 (.stop 64 129 1028 3398) (.stop 2048 65 3971 37578))),
(.split 4 (.split 3 (.stop 128 193 1282 387) (.stop 896 385 4419 9796)) (.stop 2 837 1735 2)),
(.split 9 (.split 1 (.stop 128 257 1282 643) (.stop 320 1 1283 3524)) (.stop 3 837 1735 3)),
(.split 1 (.stop 0 513 834 451) (.stop 1 1218 69 1)),
(.split 12 (.stop 0 65 130 4) (.stop 512 1025 1091 4164)),
(.split 3 (.stop 0 513 770 515) (.stop 448 2177 2179 16069)),
(.split 11 (.stop 0 513 258 3) (.stop 0 579 452 0))⟩
set_option maxHeartbeats 2000000 in
theorem ban20 : Guard atlas (2^Runs.index 0 2 5) := guard_of_cover (C:=cv20) (by decide) (by decide) (by decide +kernel)
def cv21 : Cover := ⟨(.split 1 (.stop 0 321 964 0) (.split 21 (.stop 11584 6529 1410 190789) (.split 3 (.stop 58688 6273 5762 15299) (.split 8 (.stop 10176 2753 2178 1156) (.split 16 (.stop 6656 513 8258 4868) (.split 2 (.stop 192 65 74 192) (.stop 11776 2305 3138 18756))))))),
(.split 31 (.stop 0 2689 2882 3) (.split 37 (.stop 12096 3649 22403 336904) (.stop 512 6337 6211 512))),
(.split 12 (.stop 0 129 2 3) (.stop 0 67 452 0)),
(.split 11 (.stop 128 193 450 131) (.stop 0 66 453 0)),
(.split 1 (.stop 0 513 834 451) (.stop 1 1218 69 1)),
(.split 5 (.stop 0 513 770 515) (.stop 448 2177 2179 16069)),
(.split 3 (.stop 0 513 770 515) (.stop 448 2177 2179 16069)),
(.split 6 (.stop 0 513 386 132) (.stop 320 1 1283 3524))⟩
set_option maxHeartbeats 2000000 in
theorem ban21 : Guard atlas (2^Runs.index 1 2 0) := guard_of_cover (C:=cv21) (by decide) (by decide) (by decide +kernel)
def cv22 : Cover := ⟨(.split 31 (.split 3 (.stop 1792 65 3714 7556) (.split 26 (.stop 832 129 386 4420) (.split 5 (.split 6 (.stop 4480 13697 834 94920) (.stop 0 1281 1858 12488)) (.stop 448 2177 1731 260)))) (.stop 512 1 18370 63301)),
(.split 32 (.stop 192 641 9730 964) (.stop 11840 1025 451522 326532)),
(.split 12 (.stop 0 129 2 3) (.stop 0 67 452 0)),
(.split 11 (.stop 128 193 450 131) (.stop 0 66 453 0)),
(.split 1 (.stop 0 513 834 451) (.stop 1 1218 69 1)),
(.split 5 (.stop 0 513 770 515) (.stop 448 2177 2179 16069)),
(.split 3 (.stop 0 513 770 515) (.stop 448 2177 2179 16069)),
(.split 6 (.stop 0 513 386 132) (.stop 320 1 1283 3524))⟩
set_option maxHeartbeats 2000000 in
theorem ban22 : Guard atlas (2^Runs.index 1 2 3) := guard_of_cover (C:=cv22) (by decide) (by decide) (by decide +kernel)
def cv23 : Cover := ⟨(.split 32 (.split 5 (.stop 2752 1 3714 16963) (.split 27 (.stop 2624 1 3074 16966) (.split 0 (.stop 124352 18305 25474 13125) (.split 2 (.stop 2624 1537 2 6218) (.stop 512 63873 12036 50565))))) (.stop 8576 2945 830530 193475)),
(.split 31 (.stop 192 257 642 10435) (.stop 11840 1025 326531 451525)),
(.split 12 (.stop 0 129 2 3) (.stop 0 67 452 0)),
(.split 11 (.stop 128 193 450 131) (.stop 0 66 453 0)),
(.split 1 (.stop 0 513 834 451) (.stop 1 1218 69 1)),
(.split 5 (.stop 0 513 770 515) (.stop 448 2177 2179 16069)),
(.split 3 (.stop 0 513 770 515) (.stop 448 2177 2179 16069)),
(.split 6 (.stop 0 513 386 132) (.stop 320 1 1283 3524))⟩
set_option maxHeartbeats 2000000 in
theorem ban23 : Guard atlas (2^Runs.index 1 2 6) := guard_of_cover (C:=cv23) (by decide) (by decide) (by decide +kernel)
def cv24 : Cover := ⟨(.split 12 (.split 26 (.stop 64 257 130 1668) (.split 11 (.stop 0 67 324 0) (.stop 1 66 452 1))) (.stop 512 1 1091 1861)),
(.split 22 (.stop 64 1 1604 134) (.stop 1 2244 1862 1)),
(.split 27 (.stop 0 129 386 195) (.stop 896 1 10306 5700)),
(.split 31 (.split 1 (.stop 1152 257 14210 11651) (.stop 320 1 1283 3524)) (.stop 21632 769 56386 2201412)),
(.split 1 (.stop 0 513 834 451) (.stop 1 1218 69 1)),
(.split 5 (.stop 0 513 386 132) (.stop 320 1 1283 3524)),
(.split 3 (.stop 0 513 770 515) (.stop 448 2177 2179 16069)),
(.split 6 (.stop 0 513 770 515) (.stop 448 2177 2179 16069))⟩
set_option maxHeartbeats 2000000 in
theorem ban24 : Guard atlas (2^Runs.index 2 2 1) := guard_of_cover (C:=cv24) (by decide) (by decide) (by decide +kernel)
def cv25 : Cover := ⟨(.split 11 (.split 27 (.stop 0 1 707 132) (.split 12 (.stop 0 67 327 0) (.stop 1 66 452 1))) (.stop 512 1 1858 1092)),
(.split 14 (.stop 64 321 326 64) (.split 32 (.stop 192 449 899 2692) (.stop 21824 3137 33538 1342599))),
(.split 4 (.split 3 (.stop 128 193 1282 387) (.stop 896 385 4419 9796)) (.stop 2 837 1735 2)),
(.split 26 (.stop 128 1537 258 707) (.stop 320 1 2819 1668)),
(.split 1 (.stop 0 513 834 451) (.stop 1 1218 69 1)),
(.split 5 (.stop 0 513 386 132) (.stop 320 1 1283 3524)),
(.split 3 (.stop 0 513 770 515) (.stop 448 2177 2179 16069)),
(.split 6 (.stop 0 513 770 515) (.stop 448 2177 2179 16069))⟩
set_option maxHeartbeats 2000000 in
theorem ban25 : Guard atlas (2^Runs.index 2 2 2) := guard_of_cover (C:=cv25) (by decide) (by decide) (by decide +kernel)
def cv26 : Cover := ⟨(.split 12 (.split 9 (.split 11 (.stop 0 65 963 0) (.stop 193 322 3398 193)) (.stop 2176 1409 450 12484)) (.stop 512 1 1091 1861)),
(.split 17 (.stop 64 1 1604 134) (.stop 1 2244 1862 1)),
(.split 34 (.split 3 (.stop 128 1 2882 67) (.stop 896 385 4419 9796)) (.stop 896 1 322 112838)),
(.split 31 (.stop 128 1793 8834 899) (.stop 128 2177 21442 206917)),
(.split 1 (.stop 0 513 834 451) (.stop 1 1218 69 1)),
(.split 29 (.stop 0 897 1090 707) (.stop 512 385 6853 8007)),
(.split 3 (.stop 0 513 770 515) (.stop 448 2177 2179 16069)),
(.split 7 (.stop 0 321 386 132) (.stop 384 897 4419 9796))⟩
set_option maxHeartbeats 2000000 in
theorem ban26 : Guard atlas (2^Runs.index 3 2 4) := guard_of_cover (C:=cv26) (by decide) (by decide) (by decide +kernel)
def cv27 : Cover := ⟨(.split 12 (.split 39 (.stop 0 3009 3394 0) (.stop 448 5250 6019 1016007)) (.stop 512 1 1091 1861)),
(.split 17 (.stop 64 1 1604 134) (.stop 1 2244 1862 1)),
(.split 4 (.split 3 (.stop 128 193 1282 387) (.stop 896 385 4419 9796)) (.stop 2 837 1735 2)),
(.split 21 (.stop 128 1217 1346 4355) (.split 0 (.split 39 (.stop 64 322 323 64) (.stop 66176 5761 1451460 3370696)) (.stop 320 577 6212 320))),
(.split 1 (.stop 0 513 834 451) (.stop 1 1218 69 1)),
(.split 26 (.stop 0 449 898 387) (.stop 128 769 10306 1092)),
(.split 3 (.stop 0 513 770 515) (.stop 448 2177 2179 16069)),
(.split 7 (.stop 0 321 386 132) (.stop 384 897 4419 9796))⟩
set_option maxHeartbeats 2000000 in
theorem ban27 : Guard atlas (2^Runs.index 3 2 7) := guard_of_cover (C:=cv27) (by decide) (by decide) (by decide +kernel)
def cv28 : Cover := ⟨(.split 11 (.split 27 (.stop 0 1 707 132) (.split 9 (.stop 0 67 580 0) (.stop 12544 1281 8900 46538))) (.stop 512 1 1858 1092)),
(.split 14 (.stop 64 321 326 64) (.split 31 (.stop 192 641 6340 12038) (.stop 512 4417 87299 338631))),
(.split 4 (.split 3 (.stop 128 193 1282 387) (.stop 896 385 4419 9796)) (.stop 2 837 1735 2)),
(.split 26 (.stop 128 1537 258 707) (.stop 320 1 2819 1668)),
(.split 1 (.stop 0 513 834 451) (.stop 1 1218 69 1)),
(.split 12 (.stop 0 65 130 4) (.stop 512 1025 1091 4164)),
(.split 3 (.stop 0 513 770 515) (.stop 448 2177 2179 16069)),
(.split 7 (.stop 0 321 386 132) (.stop 384 897 4419 9796))⟩
set_option maxHeartbeats 2000000 in
theorem ban28 : Guard atlas (2^Runs.index 3 2 2) := guard_of_cover (C:=cv28) (by decide) (by decide) (by decide +kernel)
def cv29 : Cover := ⟨(.split 11 (.split 5 (.stop 0 579 325 0) (.split 12 (.stop 0 67 327 0) (.stop 256 1665 1091 2372))) (.stop 512 1 1858 1092)),
(.split 14 (.stop 64 321 326 64) (.split 26 (.stop 64 65 3 518) (.stop 0 581 1482 0))),
(.split 4 (.split 3 (.stop 128 193 1282 387) (.stop 896 385 4419 9796)) (.stop 2 837 1735 2)),
(.split 11 (.stop 128 385 258 707) (.split 19 (.split 17 (.stop 64 65 2 515) (.stop 896 385 4420 29509)) (.stop 128 1346 9350 37575))),
(.split 1 (.stop 0 513 834 451) (.stop 1 1218 69 1)),
(.split 12 (.stop 0 65 130 4) (.stop 512 1025 1091 4164)),
(.split 3 (.stop 0 513 770 515) (.stop 448 2177 2179 16069)),
(.split 7 (.stop 0 321 386 132) (.stop 384 897 4419 9796))⟩
set_option maxHeartbeats 2000000 in
theorem ban29 : Guard atlas (2^Runs.index 3 2 8) := guard_of_cover (C:=cv29) (by decide) (by decide) (by decide +kernel)
def cv30 : Cover := ⟨(.split 32 (.split 34 (.stop 2752 129 28162 169283) (.split 39 (.stop 6208 769 2435 1732) (.split 1 (.stop 0 330 973 0) (.stop 377792 89793 40834 387)))) (.stop 8576 2945 830530 193475)),
(.split 31 (.stop 192 257 642 10435) (.stop 11840 1025 326531 451525)),
(.split 12 (.stop 0 129 2 3) (.stop 0 67 452 0)),
(.split 11 (.stop 128 193 450 131) (.stop 0 66 453 0)),
(.split 1 (.stop 0 513 834 451) (.stop 1 1218 69 1)),
(.split 8 (.stop 0 321 386 132) (.stop 384 897 4419 9796)),
(.split 3 (.stop 0 513 770 515) (.stop 448 2177 2179 16069)),
(.split 39 (.stop 0 8577 7042 4355) (.stop 512 385 56389 48327))⟩
set_option maxHeartbeats 2000000 in
theorem ban30 : Guard atlas (2^Runs.index 4 2 6) := guard_of_cover (C:=cv30) (by decide) (by decide) (by decide +kernel)
def cv31 : Cover := ⟨(.split 11 (.split 27 (.stop 0 1 707 132) (.split 9 (.stop 5120 1857 66 16647) (.stop 1024 1281 2499 12486))) (.stop 512 1 1858 1092)),
(.split 14 (.stop 64 321 326 64) (.split 39 (.stop 192 897 1666 4553) (.stop 384 1539 65799 181385))),
(.split 4 (.split 3 (.stop 128 193 1282 387) (.stop 896 385 4419 9796)) (.stop 2 837 1735 2)),
(.split 26 (.stop 128 1537 258 707) (.stop 320 1 2819 1668)),
(.split 1 (.stop 0 513 834 451) (.stop 1 1218 69 1)),
(.split 8 (.stop 0 321 386 132) (.stop 384 897 4419 9796)),
(.split 3 (.stop 0 513 770 515) (.stop 448 2177 2179 16069)),
(.split 11 (.stop 0 513 258 3) (.stop 0 579 452 0))⟩
set_option maxHeartbeats 2000000 in
theorem ban31 : Guard atlas (2^Runs.index 4 2 2) := guard_of_cover (C:=cv31) (by decide) (by decide) (by decide +kernel)
def cv32 : Cover := ⟨(.split 7 (.stop 0 322 580 0) (.split 3 (.stop 2880 129 642 19397) (.split 9 (.stop 14272 1089 10242 2435) (.split 2 (.stop 6208 1281 4355 3143) (.stop 5120 577 3780 7561))))),
(.split 37 (.stop 192 6017 5506 11334) (.split 8 (.stop 22464 193 64771 109700) (.stop 513 67 4548 513))),
(.split 12 (.stop 0 129 2 3) (.stop 0 67 452 0)),
(.split 11 (.stop 128 193 450 131) (.stop 0 66 453 0)),
(.split 1 (.stop 0 513 834 451) (.stop 1 1218 69 1)),
(.split 39 (.stop 0 11841 7426 132) (.stop 2176 26755 2056261 2765894)),
(.split 3 (.stop 0 513 770 515) (.stop 448 2177 2179 16069)),
(.split 31 (.stop 0 6721 5378 1156) (.stop 2816 769 94019 244548))⟩
set_option maxHeartbeats 2000000 in
theorem ban32 : Guard atlas (2^Runs.index 5 2 0) := guard_of_cover (C:=cv32) (by decide) (by decide) (by decide +kernel)
def cv33 : Cover := ⟨(.split 32 (.split 27 (.stop 576 1 1090 2821) (.split 0 (.stop 13760 513 7170 118596) (.split 2 (.stop 2624 1537 2 6216) (.stop 512 63873 12036 50565)))) (.stop 128 1153 27587 102469)),
(.split 36 (.stop 192 257 642 10435) (.stop 11840 1025 326531 451525)),
(.split 12 (.stop 0 129 2 3) (.stop 0 67 452 0)),
(.split 11 (.stop 128 193 450 131) (.stop 0 66 453 0)),
(.split 1 (.stop 0 513 834 451) (.stop 1 1218 69 1)),
(.split 26 (.stop 0 1409 898 387) (.stop 2624 257 25859 9157)),
(.split 3 (.stop 0 513 770 515) (.stop 448 2177 2179 16069)),
(.split 0 (.stop 0 961 898 515) (.split 1 (.stop 448 129 14723 10244) (.stop 128 578 3527 128)))⟩
set_option maxHeartbeats 2000000 in
theorem ban33 : Guard atlas (2^Runs.index 5 2 6) := guard_of_cover (C:=cv33) (by decide) (by decide) (by decide +kernel)
def cv34 : Cover := ⟨(.split 12 (.split 9 (.split 3 (.stop 0 65 1605 0) (.stop 512 13825 7106 34883)) (.stop 1408 1025 2370 12484)) (.stop 512 1 1091 1861)),
(.split 17 (.stop 64 1 1604 134) (.stop 1 2244 1862 1)),
(.split 4 (.split 3 (.stop 128 193 1282 387) (.stop 896 385 4419 9796)) (.stop 2 837 1735 2)),
(.split 21 (.split 1 (.stop 0 1 962 323) (.stop 320 1 1283 3524)) (.stop 896 7553 85955 169284)),
(.split 1 (.stop 0 513 834 451) (.stop 1 1218 69 1)),
(.split 29 (.stop 0 897 1090 707) (.stop 512 385 6853 8007)),
(.split 3 (.stop 0 513 770 515) (.stop 448 2177 2179 16069)),
(.split 17 (.stop 0 2241 642 3) (.stop 896 385 29507 13380))⟩
set_option maxHeartbeats 2000000 in
theorem ban34 : Guard atlas (2^Runs.index 5 2 4) := guard_of_cover (C:=cv34) (by decide) (by decide) (by decide +kernel)
def cv35 : Cover := ⟨(.split 12 (.split 26 (.stop 64 257 130 1668) (.split 11 (.stop 0 67 324 0) (.stop 1 66 452 1))) (.stop 512 1 1091 1861)),
(.split 14 (.stop 192 321 1090 192) (.split 31 (.stop 192 2177 1410 451) (.stop 16448 3137 33540 1076488))),
(.split 27 (.stop 0 129 386 195) (.stop 896 1 10306 5700)),
(.split 4 (.split 2 (.stop 128 193 1282 387) (.stop 896 385 4419 9796)) (.stop 3 837 1735 3)),
(.split 2 (.stop 0 513 770 515) (.stop 448 2177 2179 16069)),
(.split 5 (.stop 0 513 770 515) (.stop 448 2177 2179 16069)),
(.split 0 (.stop 0 513 834 451) (.stop 1 1218 69 1)),
(.split 6 (.stop 0 513 386 132) (.stop 320 1 1283 3524))⟩
set_option maxHeartbeats 2000000 in
theorem ban35 : Guard atlas (2^Runs.index 7 2 1) := guard_of_cover (C:=cv35) (by decide) (by decide) (by decide +kernel)
def cv36 : Cover := ⟨(.split 11 (.split 27 (.stop 0 1 707 132) (.split 12 (.stop 0 67 327 0) (.stop 1 66 452 1))) (.stop 512 1 1858 1092)),
(.split 21 (.stop 192 3329 130 197) (.stop 1 2243 1863 1)),
(.split 31 (.split 32 (.stop 3456 1153 165250 205571) (.stop 1152 129 7106 507973)) (.stop 128 833 64450 12035)),
(.split 26 (.stop 128 1537 258 707) (.stop 320 1 2819 1668)),
(.split 2 (.stop 0 513 770 515) (.stop 448 2177 2179 16069)),
(.split 5 (.stop 0 513 770 515) (.stop 448 2177 2179 16069)),
(.split 0 (.stop 0 513 834 451) (.stop 1 1218 69 1)),
(.split 6 (.stop 0 513 386 132) (.stop 320 1 1283 3524))⟩
set_option maxHeartbeats 2000000 in
theorem ban36 : Guard atlas (2^Runs.index 7 2 2) := guard_of_cover (C:=cv36) (by decide) (by decide) (by decide +kernel)
def cv37 : Cover := ⟨(.split 29 (.split 36 (.stop 128 1217 2242 8579) (.split 2 (.stop 128 67 1863 128) (.split 24 (.split 21 (.stop 192 129 194 3079) (.split 8 (.stop 0 970 331 0) (.split 27 (.stop 69824 60417 49028 182727) (.stop 3968 257 5122 132)))) (.stop 259 1477 70 259)))) (.stop 256 1025 451 20678)),
(.split 29 (.stop 192 129 514 1478) (.split 16 (.stop 128 129 194 5125) (.stop 0 641 3074 28170))),
(.split 12 (.stop 0 129 2 3) (.stop 0 67 452 0)),
(.split 11 (.stop 128 193 450 131) (.stop 0 66 453 0)),
(.split 2 (.stop 0 513 770 515) (.stop 448 2177 2179 16069)),
(.split 5 (.stop 0 513 386 132) (.stop 320 1 1283 3524)),
(.split 0 (.stop 0 513 834 451) (.stop 1 1218 69 1)),
(.split 6 (.stop 0 513 770 515) (.stop 448 2177 2179 16069))⟩
set_option maxHeartbeats 2000000 in
theorem ban37 : Guard atlas (2^Runs.index 8 2 3) := guard_of_cover (C:=cv37) (by decide) (by decide) (by decide +kernel)
def cv38 : Cover := ⟨(.split 29 (.split 37 (.stop 128 257 11458 8005) (.split 6 (.stop 128 67 1860 128) (.split 19 (.split 17 (.stop 1664 449 322 28168) (.split 0 (.stop 0 330 971 0) (.split 26 (.stop 69824 60417 49028 182727) (.stop 3968 257 5122 132)))) (.stop 256 1477 70 256)))) (.stop 128 257 1346 20677)),
(.split 29 (.stop 192 897 514 709) (.split 22 (.stop 704 513 258 4552) (.stop 0 641 3077 28171))),
(.split 12 (.stop 0 129 2 3) (.stop 0 67 452 0)),
(.split 11 (.stop 128 193 450 131) (.stop 0 66 453 0)),
(.split 2 (.stop 0 513 770 515) (.stop 448 2177 2179 16069)),
(.split 5 (.stop 0 513 386 132) (.stop 320 1 1283 3524)),
(.split 0 (.stop 0 513 834 451) (.stop 1 1218 69 1)),
(.split 6 (.stop 0 513 770 515) (.stop 448 2177 2179 16069))⟩
set_option maxHeartbeats 2000000 in
theorem ban38 : Guard atlas (2^Runs.index 8 2 6) := guard_of_cover (C:=cv38) (by decide) (by decide) (by decide +kernel)
def cv39 : Cover := ⟨(.split 12 (.split 26 (.stop 64 257 130 1668) (.split 11 (.stop 0 67 324 0) (.stop 1 66 452 1))) (.stop 512 1 1091 1861)),
(.split 14 (.stop 192 321 1090 192) (.split 16 (.stop 192 257 2 963) (.stop 1 2246 1867 1))),
(.split 27 (.stop 0 129 386 195) (.stop 896 1 10306 5700)),
(.split 4 (.split 2 (.stop 128 193 1282 387) (.stop 896 385 4419 9796)) (.stop 3 837 1735 3)),
(.split 2 (.stop 0 513 770 515) (.stop 448 2177 2179 16069)),
(.split 5 (.stop 0 513 386 132) (.stop 320 1 1283 3524)),
(.split 0 (.stop 0 513 834 451) (.stop 1 1218 69 1)),
(.split 6 (.stop 0 513 770 515) (.stop 448 2177 2179 16069))⟩
set_option maxHeartbeats 2000000 in
theorem ban39 : Guard atlas (2^Runs.index 8 2 1) := guard_of_cover (C:=cv39) (by decide) (by decide) (by decide +kernel)
def cv40 : Cover := ⟨(.split 39 (.split 12 (.stop 896 65 3397 896) (.stop 512 1 1092 1862)) (.stop 768 15363 733764 1016006)),
(.split 14 (.stop 192 321 1090 192) (.split 16 (.stop 192 257 2 963) (.stop 1 2246 1867 1))),
(.split 9 (.split 0 (.stop 256 321 1989 256) (.stop 320 1 1283 3524)) (.stop 0 836 1734 0)),
(.split 4 (.split 2 (.stop 128 193 1282 387) (.stop 896 385 4419 9796)) (.stop 3 837 1735 3)),
(.split 2 (.stop 0 513 770 515) (.stop 448 2177 2179 16069)),
(.split 5 (.stop 0 513 386 132) (.stop 320 1 1283 3524)),
(.split 0 (.stop 0 513 834 451) (.stop 1 1218 69 1)),
(.split 6 (.stop 0 513 770 515) (.stop 448 2177 2179 16069))⟩
set_option maxHeartbeats 2000000 in
theorem ban40 : Guard atlas (2^Runs.index 8 2 4) := guard_of_cover (C:=cv40) (by decide) (by decide) (by decide +kernel)
def cv41 : Cover := ⟨(.split 11 (.split 27 (.stop 0 1 707 132) (.split 12 (.stop 0 67 327 0) (.stop 1 66 452 1))) (.stop 512 1 1858 1092)),
(.split 14 (.stop 64 321 326 64) (.split 16 (.stop 64 129 1028 3398) (.stop 2048 65 3971 37578))),
(.split 9 (.split 0 (.stop 256 321 1989 256) (.stop 320 1 1283 3524)) (.stop 0 836 1734 0)),
(.split 26 (.stop 128 1537 258 707) (.stop 320 1 2819 1668)),
(.split 2 (.stop 0 513 770 515) (.stop 448 2177 2179 16069)),
(.split 5 (.stop 0 513 386 132) (.stop 320 1 1283 3524)),
(.split 0 (.stop 0 513 834 451) (.stop 1 1218 69 1)),
(.split 6 (.stop 0 513 770 515) (.stop 448 2177 2179 16069))⟩
set_option maxHeartbeats 2000000 in
theorem ban41 : Guard atlas (2^Runs.index 8 2 2) := guard_of_cover (C:=cv41) (by decide) (by decide) (by decide +kernel)
def cv42 : Cover := ⟨(.split 39 (.split 11 (.stop 896 65 3394 896) (.stop 512 1 1859 1093)) (.stop 5120 769 435397 209607)),
(.split 14 (.stop 64 321 326 64) (.split 16 (.stop 64 129 1028 3398) (.stop 2048 65 3971 37578))),
(.split 9 (.split 0 (.stop 256 321 1989 256) (.stop 320 1 1283 3524)) (.stop 0 836 1734 0)),
(.split 4 (.split 2 (.stop 128 193 1282 387) (.stop 896 385 4419 9796)) (.stop 3 837 1735 3)),
(.split 2 (.stop 0 513 770 515) (.stop 448 2177 2179 16069)),
(.split 5 (.stop 0 513 386 132) (.stop 320 1 1283 3524)),
(.split 0 (.stop 0 513 834 451) (.stop 1 1218 69 1)),
(.split 6 (.stop 0 513 770 515) (.stop 448 2177 2179 16069))⟩
set_option maxHeartbeats 2000000 in
theorem ban42 : Guard atlas (2^Runs.index 8 2 8) := guard_of_cover (C:=cv42) (by decide) (by decide) (by decide +kernel)
def cv43 : Cover := ⟨(.split 36 (.split 21 (.stop 4224 1409 17026 7427) (.split 1 (.split 5 (.stop 0 582 328 0) (.stop 10304 22785 9346 6788)) (.stop 2048 129 835 18760))) (.stop 128 8321 451523 959556)),
(.split 29 (.stop 192 897 514 709) (.split 6 (.stop 2240 129 642 11466) (.stop 13760 39105 3076 28165))),
(.split 12 (.stop 0 129 2 3) (.stop 0 67 452 0)),
(.split 11 (.stop 128 193 450 131) (.stop 0 66 453 0)),
(.split 2 (.stop 0 513 770 515) (.stop 448 2177 2179 16069)),
(.split 26 (.stop 0 1409 898 387) (.stop 2624 257 25859 9157)),
(.split 0 (.stop 0 513 834 451) (.stop 1 1218 69 1)),
(.split 7 (.stop 0 321 386 132) (.stop 384 897 4419 9796))⟩
set_option maxHeartbeats 2000000 in
theorem ban43 : Guard atlas (2^Runs.index 9 2 6) := guard_of_cover (C:=cv43) (by decide) (by decide) (by decide +kernel)
def cv44 : Cover := ⟨(.split 36 (.split 6 (.stop 0 578 324 0) (.split 1 (.stop 10240 65 5314 38917) (.split 9 (.stop 3072 1345 66 15625) (.split 24 (.stop 64 325 326 64) (.stop 384 2691 8005 6474))))) (.stop 6848 4417 729730 132995)),
(.split 29 (.stop 192 897 514 709) (.split 5 (.stop 27584 3969 6979 104202) (.stop 2816 25345 31301 269641))),
(.split 12 (.stop 0 129 2 3) (.stop 0 67 452 0)),
(.split 11 (.stop 128 193 450 131) (.stop 0 66 453 0)),
(.split 2 (.stop 0 513 770 515) (.stop 448 2177 2179 16069)),
(.split 8 (.stop 0 321 386 132) (.stop 384 897 4419 9796)),
(.split 0 (.stop 0 513 834 451) (.stop 1 1218 69 1)),
(.split 24 (.stop 0 2241 2434 1667) (.stop 384 2691 45637 56391))⟩
set_option maxHeartbeats 2000000 in
theorem ban44 : Guard atlas (2^Runs.index 10 2 6) := guard_of_cover (C:=cv44) (by decide) (by decide) (by decide +kernel)
def cv45 : Cover := ⟨(.split 39 (.split 8 (.split 26 (.stop 128 193 3141 902) (.stop 13568 769 27586 74823)) (.stop 512 6657 962 18755)) (.stop 1152 385 10179 1016005)),
(.split 14 (.stop 192 321 1090 192) (.split 5 (.stop 704 321 1027 5511) (.stop 4544 12993 28162 3075))),
(.split 27 (.stop 0 129 386 195) (.stop 896 1 10306 5700)),
(.split 4 (.split 2 (.stop 128 193 1282 387) (.stop 896 385 4419 9796)) (.stop 3 837 1735 3)),
(.split 2 (.stop 0 513 770 515) (.stop 448 2177 2179 16069)),
(.split 8 (.stop 0 321 386 132) (.stop 384 897 4419 9796)),
(.split 0 (.stop 0 513 834 451) (.stop 1 1218 69 1)),
(.split 26 (.stop 0 513 834 195) (.stop 704 257 10306 516))⟩
set_option maxHeartbeats 2000000 in
theorem ban45 : Guard atlas (2^Runs.index 10 2 1) := guard_of_cover (C:=cv45) (by decide) (by decide) (by decide +kernel)
def cv46 : Cover := ⟨(.split 31 (.split 21 (.stop 256 65 1474 6661) (.split 1 (.split 9 (.stop 0 65 1221 0) (.stop 384 2562 3524 36681)) (.stop 2048 129 835 18760))) (.stop 128 14209 790210 846660)),
(.split 29 (.stop 192 129 514 1478) (.split 8 (.stop 6848 7233 3715 100745) (.stop 2816 25345 31298 269638))),
(.split 12 (.stop 0 129 2 3) (.stop 0 67 452 0)),
(.split 11 (.stop 128 193 450 131) (.stop 0 66 453 0)),
(.split 2 (.stop 0 513 770 515) (.stop 448 2177 2179 16069)),
(.split 32 (.stop 0 5825 2050 1155) (.stop 24704 12929 1862723 330564)),
(.split 0 (.stop 0 513 834 451) (.stop 1 1218 69 1)),
(.split 24 (.stop 0 2241 2434 1667) (.stop 384 2691 45637 56391))⟩
set_option maxHeartbeats 2000000 in
theorem ban46 : Guard atlas (2^Runs.index 11 2 3) := guard_of_cover (C:=cv46) (by decide) (by decide) (by decide +kernel)
def cv47 : Cover := ⟨(.split 12 (.split 26 (.stop 64 257 130 1668) (.split 9 (.stop 5120 1857 66 16644) (.stop 1408 1025 2370 12486))) (.stop 512 1 1091 1861)),
(.split 14 (.stop 192 321 1090 192) (.split 31 (.stop 192 2177 1410 451) (.stop 16448 3137 33540 1076488))),
(.split 27 (.stop 0 129 386 195) (.stop 896 1 10306 5700)),
(.split 4 (.split 2 (.stop 128 193 1282 387) (.stop 896 385 4419 9796)) (.stop 3 837 1735 3)),
(.split 2 (.stop 0 513 770 515) (.stop 448 2177 2179 16069)),
(.split 19 (.split 1 (.stop 896 961 23555 17796) (.split 0 (.stop 0 5505 4867 62213) (.stop 128 578 3528 128))) (.stop 896 897 450 37575)),
(.split 0 (.stop 0 513 834 451) (.stop 1 1218 69 1)),
(.split 26 (.stop 0 513 834 195) (.stop 704 257 10306 516))⟩
set_option maxHeartbeats 2000000 in
theorem ban47 : Guard atlas (2^Runs.index 11 2 1) := guard_of_cover (C:=cv47) (by decide) (by decide) (by decide +kernel)
def cv48 : Cover := ⟨(.split 37 (.split 27 (.split 9 (.split 2 (.stop 0 65 1607 0) (.stop 6400 26369 28610 11587)) (.stop 1152 8961 1603 12484)) (.stop 448 65 2 5123)) (.stop 3584 8705 225730 846659)),
(.split 29 (.stop 192 129 514 1478) (.split 7 (.stop 2240 321 1027 16649) (.stop 13760 39105 28162 3075))),
(.split 12 (.stop 0 129 2 3) (.stop 0 67 452 0)),
(.split 11 (.stop 128 193 450 131) (.stop 0 66 453 0)),
(.split 2 (.stop 0 513 770 515) (.stop 448 2177 2179 16069)),
(.split 1 (.stop 0 961 898 515) (.split 0 (.stop 448 129 14723 10244) (.stop 128 578 3527 128))),
(.split 0 (.stop 0 513 834 451) (.stop 1 1218 69 1)),
(.split 16 (.stop 0 1025 1410 260) (.stop 2816 5761 56386 99396))⟩
set_option maxHeartbeats 2000000 in
theorem ban48 : Guard atlas (2^Runs.index 12 2 3) := guard_of_cover (C:=cv48) (by decide) (by decide) (by decide +kernel)
def cv49 : Cover := ⟨(.split 8 (.stop 0 321 579 0) (.split 21 (.stop 13376 4225 30850 79684) (.split 1 (.split 9 (.stop 7104 5633 66 57735) (.stop 195 836 8009 195)) (.stop 20864 129 835 18757)))),
(.split 29 (.stop 192 897 514 709) (.split 22 (.stop 704 513 258 4552) (.stop 0 641 3077 28171))),
(.split 12 (.stop 0 129 2 3) (.stop 0 67 452 0)),
(.split 11 (.stop 128 193 450 131) (.stop 0 66 453 0)),
(.split 2 (.stop 0 513 770 515) (.stop 448 2177 2179 16069)),
(.split 26 (.stop 0 1409 898 387) (.stop 2624 257 25859 9157)),
(.split 0 (.stop 0 513 834 451) (.stop 1 1218 69 1)),
(.split 16 (.stop 0 1025 1410 260) (.stop 2816 5761 56386 99396))⟩
set_option maxHeartbeats 2000000 in
theorem ban49 : Guard atlas (2^Runs.index 12 2 6) := guard_of_cover (C:=cv49) (by decide) (by decide) (by decide +kernel)
def cv50 : Cover := ⟨(.split 12 (.split 26 (.stop 64 257 130 1668) (.split 9 (.stop 0 67 583 0) (.stop 384 8579 5316 36679))) (.stop 512 1 1091 1861)),
(.split 14 (.stop 192 321 1090 192) (.split 31 (.stop 192 2177 1410 451) (.stop 16448 3137 33540 1076488))),
(.split 27 (.stop 0 129 386 195) (.stop 896 1 10306 5700)),
(.split 4 (.split 2 (.stop 128 193 1282 387) (.stop 896 385 4419 9796)) (.stop 3 837 1735 3)),
(.split 2 (.stop 0 513 770 515) (.stop 448 2177 2179 16069)),
(.split 1 (.stop 0 961 898 515) (.split 0 (.stop 448 129 14723 10244) (.stop 128 578 3527 128))),
(.split 0 (.stop 0 513 834 451) (.stop 1 1218 69 1)),
(.split 26 (.stop 0 513 834 195) (.stop 704 257 10306 516))⟩
set_option maxHeartbeats 2000000 in
theorem ban50 : Guard atlas (2^Runs.index 12 2 1) := guard_of_cover (C:=cv50) (by decide) (by decide) (by decide +kernel)
def cv51 : Cover := ⟨(.split 11 (.split 9 (.split 2 (.stop 0 65 1606 0) (.stop 64 1729 2178 5764)) (.stop 448 898 2691 12484)) (.stop 512 1 1858 1092)),
(.split 14 (.stop 64 321 326 64) (.split 7 (.stop 704 129 1154 2246) (.stop 0 641 3077 9351))),
(.split 17 (.stop 128 1345 1218 4356) (.split 36 (.stop 6208 1217 10754 189444) (.stop 128 4417 6658 145092))),
(.split 26 (.stop 128 1537 258 707) (.stop 320 1 2819 1668)),
(.split 2 (.stop 0 513 770 515) (.stop 448 2177 2179 16069)),
(.split 12 (.stop 0 65 130 4) (.stop 512 1025 1091 4164)),
(.split 0 (.stop 0 513 834 451) (.stop 1 1218 69 1)),
(.split 11 (.stop 0 513 258 3) (.stop 0 579 452 0))⟩
set_option maxHeartbeats 2000000 in
theorem ban51 : Guard atlas (2^Runs.index 12 2 2) := guard_of_cover (C:=cv51) (by decide) (by decide) (by decide +kernel)
def cv52 : Cover := ⟨(.split 31 (.split 24 (.stop 1792 513 3010 9156) (.split 5 (.stop 5696 129 1027 18758) (.split 1 (.stop 40256 10241 5507 176905) (.stop 576 5121 7555 1220)))) (.stop 512 1 18370 63301)),
(.split 32 (.stop 192 641 9730 964) (.stop 11840 1025 451522 326532)),
(.split 12 (.stop 0 129 2 3) (.stop 0 67 452 0)),
(.split 11 (.stop 128 193 450 131) (.stop 0 66 453 0)),
(.split 24 (.stop 0 2241 2434 1667) (.stop 3200 2177 53701 112839)),
(.split 0 (.stop 0 513 770 515) (.stop 448 2177 2179 16069)),
(.split 27 (.stop 0 1409 898 387) (.stop 2624 257 25859 9157)),
(.split 1 (.stop 0 513 386 132) (.stop 320 1 1283 3524))⟩
set_option maxHeartbeats 2000000 in
theorem ban52 : Guard atlas (2^Runs.index 13 2 3) := guard_of_cover (C:=cv52) (by decide) (by decide) (by decide +kernel)
def cv53 : Cover := ⟨(.split 12 (.split 26 (.stop 64 257 130 1668) (.split 11 (.stop 0 67 324 0) (.stop 1 66 452 1))) (.stop 512 1 1091 1861)),
(.split 14 (.stop 192 321 1090 192) (.split 16 (.stop 192 257 2 963) (.stop 1 2246 1867 1))),
(.split 27 (.stop 0 129 386 195) (.stop 896 1 10306 5700)),
(.split 4 (.split 0 (.stop 128 193 386 1283) (.stop 896 385 9795 4420)) (.stop 1 836 1734 1)),
(.split 12 (.stop 0 513 258 3) (.stop 0 579 452 0)),
(.split 0 (.stop 0 513 770 515) (.stop 448 2177 2179 16069)),
(.split 11 (.stop 0 65 130 4) (.stop 512 1025 1091 4164)),
(.split 1 (.stop 0 513 386 132) (.stop 320 1 1283 3524))⟩
set_option maxHeartbeats 2000000 in
theorem ban53 : Guard atlas (2^Runs.index 13 2 1) := guard_of_cover (C:=cv53) (by decide) (by decide) (by decide +kernel)
def cv54 : Cover := ⟨(.split 12 (.split 34 (.split 26 (.stop 1088 1 7234 15493) (.split 32 (.stop 64 1 514 67) (.split 5 (.stop 31040 1281 258 1989) (.stop 1088 5505 258 25031)))) (.stop 1472 385 4482 507975)) (.stop 512 1 1091 1861)),
(.split 14 (.stop 192 321 1090 192) (.split 16 (.stop 192 257 2 963) (.stop 1 2246 1867 1))),
(.split 9 (.split 2 (.stop 128 257 642 1283) (.stop 320 1 3523 1284)) (.stop 0 836 1734 0)),
(.split 4 (.split 0 (.stop 128 193 386 1283) (.stop 896 385 9795 4420)) (.stop 1 836 1734 1)),
(.split 12 (.stop 0 513 258 3) (.stop 0 579 452 0)),
(.split 0 (.stop 0 513 770 515) (.stop 448 2177 2179 16069)),
(.split 11 (.stop 0 65 130 4) (.stop 512 1025 1091 4164)),
(.split 1 (.stop 0 513 386 132) (.stop 320 1 1283 3524))⟩
set_option maxHeartbeats 2000000 in
theorem ban54 : Guard atlas (2^Runs.index 13 2 7) := guard_of_cover (C:=cv54) (by decide) (by decide) (by decide +kernel)
def cv55 : Cover := ⟨(.split 6 (.stop 0 577 323 0) (.split 0 (.stop 2880 129 642 19396) (.split 9 (.stop 14272 1089 10242 2435) (.split 1 (.stop 12480 3969 4738 967) (.stop 5120 577 3779 7561))))),
(.split 36 (.stop 0 2689 2882 3) (.split 5 (.stop 36416 833 72451 114824) (.stop 513 67 4551 513))),
(.split 12 (.stop 0 129 2 3) (.stop 0 67 452 0)),
(.split 11 (.stop 128 193 450 131) (.stop 0 66 453 0)),
(.split 32 (.stop 0 6721 5378 1156) (.stop 2816 769 94019 244548)),
(.split 0 (.stop 0 513 770 515) (.stop 448 2177 2179 16069)),
(.split 39 (.stop 0 11841 7426 132) (.stop 6272 2177 483781 790214)),
(.split 1 (.stop 0 513 386 132) (.stop 320 1 1283 3524))⟩
set_option maxHeartbeats 2000000 in
theorem ban55 : Guard atlas (2^Runs.index 15 2 0) := guard_of_cover (C:=cv55) (by decide) (by decide) (by decide +kernel)
def cv56 : Cover := ⟨(.split 31 (.split 34 (.stop 1792 705 28162 84612) (.split 2 (.stop 0 966 329 0) (.split 0 (.stop 1600 513 2 6217) (.split 6 (.stop 0 586 332 0) (.stop 768 2625 5251 454))))) (.stop 512 1 18370 63301)),
(.split 32 (.stop 192 641 9730 964) (.stop 11840 1025 451522 326532)),
(.split 12 (.stop 0 129 2 3) (.stop 0 67 452 0)),
(.split 11 (.stop 128 193 450 131) (.stop 0 66 453 0)),
(.split 3 (.stop 0 961 898 515) (.split 2 (.stop 448 129 14723 10244) (.stop 128 578 3527 128))),
(.split 0 (.stop 0 513 770 515) (.stop 448 2177 2179 16069)),
(.split 27 (.stop 0 1409 898 387) (.stop 2624 257 25859 9157)),
(.split 1 (.stop 0 513 386 132) (.stop 320 1 1283 3524))⟩
set_option maxHeartbeats 2000000 in
theorem ban56 : Guard atlas (2^Runs.index 15 2 3) := guard_of_cover (C:=cv56) (by decide) (by decide) (by decide +kernel)
def cv57 : Cover := ⟨(.split 11 (.split 9 (.split 0 (.stop 0 65 1604 0) (.stop 512 13825 7106 34883)) (.stop 1024 1281 2499 12484)) (.stop 512 1 1858 1092)),
(.split 16 (.stop 192 3329 130 197) (.stop 1 2243 1863 1)),
(.split 22 (.split 2 (.stop 0 1 322 963) (.stop 320 1 3523 1284)) (.stop 896 7553 85954 169285)),
(.split 4 (.split 0 (.stop 128 193 386 1283) (.stop 896 385 9795 4420)) (.stop 1 836 1734 1)),
(.split 16 (.stop 0 2241 642 3) (.stop 896 385 29507 13380)),
(.split 0 (.stop 0 513 770 515) (.stop 448 2177 2179 16069)),
(.split 29 (.stop 0 897 1090 707) (.stop 384 2883 13765 28167)),
(.split 1 (.stop 0 513 386 132) (.stop 320 1 1283 3524))⟩
set_option maxHeartbeats 2000000 in
theorem ban57 : Guard atlas (2^Runs.index 15 2 8) := guard_of_cover (C:=cv57) (by decide) (by decide) (by decide +kernel)
def cv58 : Cover := ⟨(.split 31 (.split 34 (.stop 1792 705 28162 84612) (.split 39 (.stop 6208 897 3266 771) (.split 1 (.stop 1249856 37121 116996 11225035) (.stop 385 69 14283 385)))) (.stop 512 1 18370 63301)),
(.split 32 (.stop 192 641 9730 964) (.stop 11840 1025 451522 326532)),
(.split 12 (.stop 0 129 2 3) (.stop 0 67 452 0)),
(.split 11 (.stop 128 193 450 131) (.stop 0 66 453 0)),
(.split 39 (.stop 0 8577 7042 4355) (.stop 384 2883 197509 96711)),
(.split 0 (.stop 0 513 770 515) (.stop 448 2177 2179 16069)),
(.split 5 (.stop 0 321 386 132) (.stop 384 897 4419 9796)),
(.split 1 (.stop 0 513 386 132) (.stop 320 1 1283 3524))⟩
set_option maxHeartbeats 2000000 in
theorem ban58 : Guard atlas (2^Runs.index 16 2 3) := guard_of_cover (C:=cv58) (by decide) (by decide) (by decide +kernel)
def cv59 : Cover := ⟨(.split 12 (.split 26 (.stop 64 257 130 1668) (.split 9 (.stop 5120 1857 66 16644) (.stop 1408 1025 2370 12486))) (.stop 512 1 1091 1861)),
(.split 14 (.stop 192 321 1090 192) (.split 39 (.stop 0 705 514 5130) (.stop 3200 2177 53700 338632))),
(.split 27 (.stop 0 129 386 195) (.stop 896 1 10306 5700)),
(.split 4 (.split 0 (.stop 128 193 386 1283) (.stop 896 385 9795 4420)) (.stop 1 836 1734 1)),
(.split 12 (.stop 0 513 258 3) (.stop 0 579 452 0)),
(.split 0 (.stop 0 513 770 515) (.stop 448 2177 2179 16069)),
(.split 5 (.stop 0 321 386 132) (.stop 384 897 4419 9796)),
(.split 1 (.stop 0 513 386 132) (.stop 320 1 1283 3524))⟩
set_option maxHeartbeats 2000000 in
theorem ban59 : Guard atlas (2^Runs.index 16 2 1) := guard_of_cover (C:=cv59) (by decide) (by decide) (by decide +kernel)
def cv60 : Cover := ⟨(.split 12 (.split 26 (.stop 64 257 130 1668) (.split 9 (.stop 0 67 583 0) (.stop 384 8579 5316 36679))) (.stop 512 1 1091 1861)),
(.split 14 (.stop 192 321 1090 192) (.split 34 (.stop 0 705 514 5130) (.stop 3200 2177 53700 338632))),
(.split 27 (.stop 0 129 386 195) (.stop 896 1 10306 5700)),
(.split 4 (.split 0 (.stop 128 193 386 1283) (.stop 896 385 9795 4420)) (.stop 1 836 1734 1)),
(.split 6 (.stop 0 321 386 132) (.stop 384 897 4419 9796)),
(.split 0 (.stop 0 513 770 515) (.stop 448 2177 2179 16069)),
(.split 11 (.stop 0 65 130 4) (.stop 512 1025 1091 4164)),
(.split 1 (.stop 0 513 386 132) (.stop 320 1 1283 3524))⟩
set_option maxHeartbeats 2000000 in
theorem ban60 : Guard atlas (2^Runs.index 17 2 1) := guard_of_cover (C:=cv60) (by decide) (by decide) (by decide +kernel)
def cv61 : Cover := ⟨(.split 12 (.split 8 (.stop 0 322 580 0) (.split 11 (.stop 0 67 324 0) (.stop 256 1665 1091 2372))) (.stop 512 1 1091 1861)),
(.split 14 (.stop 192 321 1090 192) (.split 27 (.stop 64 385 259 2247) (.stop 0 578 1483 0))),
(.split 12 (.stop 0 129 2 195) (.split 19 (.split 16 (.stop 64 65 2 515) (.stop 896 385 4420 29510)) (.stop 1088 386 42950 44295))),
(.split 4 (.split 0 (.stop 128 193 386 1283) (.stop 896 385 9795 4420)) (.stop 1 836 1734 1)),
(.split 6 (.stop 0 321 386 132) (.stop 384 897 4419 9796)),
(.split 0 (.stop 0 513 770 515) (.stop 448 2177 2179 16069)),
(.split 11 (.stop 0 65 130 4) (.stop 512 1025 1091 4164)),
(.split 1 (.stop 0 513 386 132) (.stop 320 1 1283 3524))⟩
set_option maxHeartbeats 2000000 in
theorem ban61 : Guard atlas (2^Runs.index 17 2 4) := guard_of_cover (C:=cv61) (by decide) (by decide) (by decide +kernel)
def cv62 : Cover := ⟨(.split 11 (.split 39 (.stop 0 3009 3397 0) (.stop 5504 5761 450 1016006)) (.stop 512 1 1858 1092)),
(.split 21 (.stop 192 3329 130 197) (.stop 1 2243 1863 1)),
(.split 17 (.stop 128 1345 1218 4356) (.split 3 (.split 39 (.stop 64 322 323 64) (.stop 5760 119427 2394948 5048007)) (.stop 320 577 6213 320))),
(.split 4 (.split 0 (.stop 128 193 386 1283) (.stop 896 385 9795 4420)) (.stop 1 836 1734 1)),
(.split 6 (.stop 0 321 386 132) (.stop 384 897 4419 9796)),
(.split 0 (.stop 0 513 770 515) (.stop 448 2177 2179 16069)),
(.split 27 (.stop 0 449 898 387) (.stop 128 769 10306 1092)),
(.split 1 (.stop 0 513 386 132) (.stop 320 1 1283 3524))⟩
set_option maxHeartbeats 2000000 in
theorem ban62 : Guard atlas (2^Runs.index 17 2 5) := guard_of_cover (C:=cv62) (by decide) (by decide) (by decide +kernel)
def cv63 : Cover := ⟨(.split 11 (.split 9 (.split 12 (.stop 0 65 966 0) (.stop 193 322 3397 193)) (.stop 448 898 2691 12484)) (.stop 512 1 1858 1092)),
(.split 21 (.stop 192 3329 130 197) (.stop 1 2243 1863 1)),
(.split 32 (.stop 0 3009 450 259) (.stop 128 2177 21443 206916)),
(.split 34 (.split 0 (.stop 128 1 66 2883) (.stop 896 385 9795 4420)) (.stop 0 257 963 112839)),
(.split 6 (.stop 0 321 386 132) (.stop 384 897 4419 9796)),
(.split 0 (.stop 0 513 770 515) (.stop 448 2177 2179 16069)),
(.split 29 (.stop 0 897 1090 707) (.stop 384 2883 13765 28167)),
(.split 1 (.stop 0 513 386 132) (.stop 320 1 1283 3524))⟩
set_option maxHeartbeats 2000000 in
theorem ban63 : Guard atlas (2^Runs.index 17 2 8) := guard_of_cover (C:=cv63) (by decide) (by decide) (by decide +kernel)
def cv64 : Cover := ⟨(.split 5 (.stop 0 578 324 0) (.split 17 (.stop 1408 705 2754 5635) (.split 1 (.stop 960 1 2 6213) (.split 9 (.stop 14272 1089 10242 2437) (.stop 1280 4353 1474 1735))))),
(.split 29 (.stop 192 129 514 1478) (.split 16 (.stop 128 129 194 5125) (.stop 0 641 3074 28170))),
(.split 12 (.stop 0 129 2 3) (.stop 0 67 452 0)),
(.split 11 (.stop 128 193 450 131) (.stop 0 66 453 0)),
(.split 19 (.stop 0 2241 2434 1667) (.stop 3200 2177 53701 112839)),
(.split 0 (.stop 0 513 386 132) (.stop 320 1 1283 3524)),
(.split 27 (.stop 0 1409 898 387) (.stop 2624 257 25859 9157)),
(.split 1 (.stop 0 513 770 515) (.stop 448 2177 2179 16069))⟩
set_option maxHeartbeats 2000000 in
theorem ban64 : Guard atlas (2^Runs.index 18 2 3) := guard_of_cover (C:=cv64) (by decide) (by decide) (by decide +kernel)
def cv65 : Cover := ⟨(.split 31 (.split 26 (.split 9 (.split 1 (.stop 0 65 1604 0) (.stop 6400 26369 28610 11587)) (.stop 384 1153 10178 12484)) (.stop 448 65 2 5126)) (.stop 128 8321 451523 959556)),
(.split 29 (.stop 192 897 514 709) (.split 6 (.stop 2240 129 642 11466) (.stop 13760 39105 3076 28165))),
(.split 12 (.stop 0 129 2 3) (.stop 0 67 452 0)),
(.split 11 (.stop 128 193 450 131) (.stop 0 66 453 0)),
(.split 19 (.stop 0 2241 2434 1667) (.stop 3200 2177 53701 112839)),
(.split 0 (.stop 0 513 386 132) (.stop 320 1 1283 3524)),
(.split 2 (.stop 0 961 898 515) (.split 3 (.stop 448 129 14723 10244) (.stop 128 578 3527 128))),
(.split 1 (.stop 0 513 770 515) (.stop 448 2177 2179 16069))⟩
set_option maxHeartbeats 2000000 in
theorem ban65 : Guard atlas (2^Runs.index 18 2 6) := guard_of_cover (C:=cv65) (by decide) (by decide) (by decide +kernel)
def cv66 : Cover := ⟨(.split 12 (.split 9 (.split 1 (.stop 0 65 1603 0) (.stop 1088 4417 8450 17414)) (.stop 2176 1409 450 12484)) (.stop 512 1 1091 1861)),
(.split 14 (.stop 192 321 1090 192) (.split 6 (.stop 128 129 194 1674) (.stop 0 641 3074 9352))),
(.split 27 (.stop 0 129 386 195) (.stop 896 1 10306 5700)),
(.split 21 (.stop 128 1217 1346 4355) (.split 32 (.stop 6208 1217 10754 189443) (.stop 128 4417 6658 145093))),
(.split 12 (.stop 0 513 258 3) (.stop 0 579 452 0)),
(.split 0 (.stop 0 513 386 132) (.stop 320 1 1283 3524)),
(.split 11 (.stop 0 65 130 4) (.stop 512 1025 1091 4164)),
(.split 1 (.stop 0 513 770 515) (.stop 448 2177 2179 16069))⟩
set_option maxHeartbeats 2000000 in
theorem ban66 : Guard atlas (2^Runs.index 18 2 1) := guard_of_cover (C:=cv66) (by decide) (by decide) (by decide +kernel)
def cv67 : Cover := ⟨(.split 11 (.split 27 (.stop 0 1 707 132) (.split 9 (.stop 0 67 580 0) (.stop 12544 1281 8900 46538))) (.stop 512 1 1858 1092)),
(.split 14 (.stop 64 321 326 64) (.split 32 (.stop 192 449 899 2692) (.stop 21824 3137 33538 1342599))),
(.split 4 (.split 1 (.stop 128 193 386 1283) (.stop 896 385 9795 4420)) (.stop 0 836 1734 0)),
(.split 26 (.stop 128 1537 258 707) (.stop 320 1 2819 1668)),
(.split 27 (.stop 0 513 834 195) (.stop 704 257 10306 516)),
(.split 0 (.stop 0 513 386 132) (.stop 320 1 1283 3524)),
(.split 2 (.stop 0 961 898 515) (.split 3 (.stop 448 129 14723 10244) (.stop 128 578 3527 128))),
(.split 1 (.stop 0 513 770 515) (.stop 448 2177 2179 16069))⟩
set_option maxHeartbeats 2000000 in
theorem ban67 : Guard atlas (2^Runs.index 18 2 2) := guard_of_cover (C:=cv67) (by decide) (by decide) (by decide +kernel)
def cv68 : Cover := ⟨(.split 31 (.split 6 (.stop 0 578 324 0) (.split 24 (.split 9 (.stop 128 65 3784 128) (.stop 1280 7425 4420 104778)) (.stop 9344 3841 2114 37573))) (.stop 6848 4417 729730 132995)),
(.split 29 (.stop 192 897 514 709) (.split 5 (.stop 27584 3969 6979 104202) (.stop 2816 25345 31301 269641))),
(.split 12 (.stop 0 129 2 3) (.stop 0 67 452 0)),
(.split 11 (.stop 128 193 450 131) (.stop 0 66 453 0)),
(.split 24 (.stop 0 2241 2434 1667) (.stop 3200 2177 53701 112839)),
(.split 0 (.stop 0 513 386 132) (.stop 320 1 1283 3524)),
(.split 31 (.stop 0 5825 2050 1155) (.stop 24704 12929 1862723 330564)),
(.split 1 (.stop 0 513 770 515) (.stop 448 2177 2179 16069))⟩
set_option maxHeartbeats 2000000 in
theorem ban68 : Guard atlas (2^Runs.index 19 2 6) := guard_of_cover (C:=cv68) (by decide) (by decide) (by decide +kernel)
def cv69 : Cover := ⟨(.split 11 (.split 27 (.stop 0 1 707 132) (.split 9 (.stop 5120 1857 66 16647) (.stop 1024 1281 2499 12486))) (.stop 512 1 1858 1092)),
(.split 14 (.stop 64 321 326 64) (.split 37 (.stop 192 449 899 2692) (.stop 21824 3137 33538 1342599))),
(.split 4 (.split 1 (.stop 128 193 386 1283) (.stop 896 385 9795 4420)) (.stop 0 836 1734 0)),
(.split 26 (.stop 128 1537 258 707) (.stop 320 1 2819 1668)),
(.split 27 (.stop 0 513 834 195) (.stop 704 257 10306 516)),
(.split 0 (.stop 0 513 386 132) (.stop 320 1 1283 3524)),
(.split 24 (.split 2 (.stop 896 961 23555 17796) (.split 3 (.stop 0 5505 4867 62213) (.stop 128 578 3528 128))) (.stop 128 897 450 37572)),
(.split 1 (.stop 0 513 770 515) (.stop 448 2177 2179 16069))⟩
set_option maxHeartbeats 2000000 in
theorem ban69 : Guard atlas (2^Runs.index 19 2 2) := guard_of_cover (C:=cv69) (by decide) (by decide) (by decide +kernel)
def cv70 : Cover := ⟨(.split 31 (.split 26 (.stop 3456 1 16066 17220) (.split 32 (.split 7 (.stop 0 326 584 0) (.split 9 (.stop 2816 2817 1090 3077) (.split 24 (.stop 128 457 10318 128) (.stop 3200 2177 16070 7624)))) (.stop 512 385 835 72520))) (.stop 128 14209 790210 846660)),
(.split 29 (.stop 192 129 514 1478) (.split 8 (.stop 6848 7233 3715 100745) (.stop 2816 25345 31298 269638))),
(.split 12 (.stop 0 129 2 3) (.stop 0 67 452 0)),
(.split 11 (.stop 128 193 450 131) (.stop 0 66 453 0)),
(.split 24 (.stop 0 2241 2434 1667) (.stop 3200 2177 53701 112839)),
(.split 0 (.stop 0 513 386 132) (.stop 320 1 1283 3524)),
(.split 5 (.stop 0 321 386 132) (.stop 384 897 4419 9796)),
(.split 1 (.stop 0 513 770 515) (.stop 448 2177 2179 16069))⟩
set_option maxHeartbeats 2000000 in
theorem ban70 : Guard atlas (2^Runs.index 20 2 3) := guard_of_cover (C:=cv70) (by decide) (by decide) (by decide +kernel)
def cv71 : Cover := ⟨(.split 39 (.split 5 (.split 27 (.stop 128 193 899 3140) (.stop 13568 769 27586 74820)) (.stop 512 6657 962 18758)) (.stop 8960 1153 1602 1016006)),
(.split 14 (.stop 64 321 326 64) (.split 8 (.stop 704 129 642 3782) (.stop 4544 12993 3076 28165))),
(.split 4 (.split 1 (.stop 128 193 386 1283) (.stop 896 385 9795 4420)) (.stop 0 836 1734 0)),
(.split 26 (.stop 128 1537 258 707) (.stop 320 1 2819 1668)),
(.split 27 (.stop 0 513 834 195) (.stop 704 257 10306 516)),
(.split 0 (.stop 0 513 386 132) (.stop 320 1 1283 3524)),
(.split 5 (.stop 0 321 386 132) (.stop 384 897 4419 9796)),
(.split 1 (.stop 0 513 770 515) (.stop 448 2177 2179 16069))⟩
set_option maxHeartbeats 2000000 in
theorem ban71 : Guard atlas (2^Runs.index 20 2 2) := guard_of_cover (C:=cv71) (by decide) (by decide) (by decide +kernel)
def cv72 : Cover := ⟨(.split 37 (.split 17 (.stop 256 1 130 2819) (.split 1 (.stop 960 1 2 6212) (.split 8 (.stop 0 326 584 0) (.stop 3392 7553 3075 3269)))) (.stop 3584 8705 225730 846659)),
(.split 29 (.stop 192 129 514 1478) (.split 7 (.stop 2240 321 1027 16649) (.stop 13760 39105 28162 3075))),
(.split 12 (.stop 0 129 2 3) (.stop 0 67 452 0)),
(.split 11 (.stop 128 193 450 131) (.stop 0 66 453 0)),
(.split 6 (.stop 0 321 386 132) (.stop 384 897 4419 9796)),
(.split 0 (.stop 0 513 386 132) (.stop 320 1 1283 3524)),
(.split 27 (.stop 0 1409 898 387) (.stop 2624 257 25859 9157)),
(.split 1 (.stop 0 513 770 515) (.stop 448 2177 2179 16069))⟩
set_option maxHeartbeats 2000000 in
theorem ban72 : Guard atlas (2^Runs.index 21 2 3) := guard_of_cover (C:=cv72) (by decide) (by decide) (by decide +kernel)
def cv73 : Cover := ⟨(.split 12 (.split 4 (.split 11 (.stop 0 65 963 0) (.stop 193 322 3398 193)) (.stop 2176 1409 450 12484)) (.stop 512 1 1091 1861)),
(.split 14 (.stop 192 321 1090 192) (.split 1 (.stop 128 129 194 1674) (.stop 0 641 3074 9352))),
(.split 34 (.split 27 (.stop 704 385 29314 14339) (.split 31 (.stop 64 1 514 67) (.stop 17792 385 73411 2394952))) (.stop 896 1 322 112838)),
(.split 31 (.stop 128 1793 8834 899) (.stop 128 2177 21442 206917)),
(.split 12 (.stop 0 513 258 3) (.stop 0 579 452 0)),
(.split 8 (.stop 0 321 386 132) (.stop 384 897 4419 9796)),
(.split 11 (.stop 0 65 130 4) (.stop 512 1025 1091 4164)),
(.split 2 (.stop 0 321 386 132) (.stop 384 897 4419 9796))⟩
set_option maxHeartbeats 2000000 in
theorem ban73 : Guard atlas (2^Runs.index 22 2 4) := guard_of_cover (C:=cv73) (by decide) (by decide) (by decide +kernel)
def cv74 : Cover := ⟨(.split 31 (.split 20 (.stop 256 129 1282 8579) (.split 32 (.split 0 (.stop 0 582 328 0) (.stop 6848 87297 9346 33028)) (.stop 512 385 323 72520))) (.stop 128 14209 790210 846660)),
(.split 29 (.stop 192 129 514 1478) (.split 8 (.stop 6848 7233 3715 100745) (.stop 2816 25345 31298 269638))),
(.split 12 (.stop 0 129 2 3) (.stop 0 67 452 0)),
(.split 11 (.stop 128 193 450 131) (.stop 0 66 453 0)),
(.split 22 (.stop 0 1025 1410 260) (.stop 2816 5761 56386 99396)),
(.split 32 (.stop 0 5825 2050 1155) (.stop 24704 12929 1862723 330564)),
(.split 5 (.stop 0 321 386 132) (.stop 384 897 4419 9796)),
(.split 2 (.stop 0 321 386 132) (.stop 384 897 4419 9796))⟩
set_option maxHeartbeats 2000000 in
theorem ban74 : Guard atlas (2^Runs.index 23 2 3) := guard_of_cover (C:=cv74) (by decide) (by decide) (by decide +kernel)
def cv75 : Cover := ⟨(.split 1 (.stop 0 577 323 0) (.split 32 (.stop 832 1793 1282 35779) (.split 37 (.stop 10176 2753 2178 32772) (.split 3 (.split 4 (.stop 8320 3009 194 59531) (.stop 20480 52353 84803 12488)) (.stop 7296 24705 2242 68937))))),
(.split 0 (.stop 192 897 386 1094) (.split 8 (.stop 2496 193 7427 12420) (.stop 512 6337 6211 512))),
(.split 12 (.stop 0 129 2 3) (.stop 0 67 452 0)),
(.split 11 (.stop 128 193 450 131) (.stop 0 66 453 0)),
(.split 37 (.stop 0 6721 5378 1156) (.stop 2816 769 94019 244548)),
(.split 3 (.stop 0 321 386 132) (.stop 384 897 4419 9796)),
(.split 5 (.stop 0 321 386 132) (.stop 384 897 4419 9796)),
(.split 31 (.stop 0 6721 5378 1156) (.stop 2816 769 94019 244548))⟩
set_option maxHeartbeats 2000000 in
theorem ban75 : Guard atlas (2^Runs.index 25 2 0) := guard_of_cover (C:=cv75) (by decide) (by decide) (by decide +kernel)
def cv76 : Cover := ⟨(.split 39 (.split 3 (.split 26 (.stop 128 193 3141 902) (.stop 13568 769 27586 74823)) (.stop 512 6657 962 18755)) (.stop 1152 385 10179 1016005)),
(.split 14 (.stop 192 321 1090 192) (.split 0 (.stop 704 321 1027 5511) (.stop 4544 12993 28162 3075))),
(.split 27 (.stop 0 129 386 195) (.stop 896 1 10306 5700)),
(.split 0 (.split 4 (.stop 0 451 1093 0) (.split 16 (.split 19 (.stop 0 1097 1866 0) (.split 32 (.stop 2688 3265 141067 119564) (.stop 0 69 454 0))) (.stop 320 4417 2820 11269))) (.stop 0 641 6210 6212)),
(.split 12 (.stop 0 513 258 3) (.stop 0 579 452 0)),
(.split 3 (.stop 0 321 386 132) (.stop 384 897 4419 9796)),
(.split 5 (.stop 0 321 386 132) (.stop 384 897 4419 9796)),
(.split 26 (.stop 0 513 834 195) (.stop 704 257 10306 516))⟩
set_option maxHeartbeats 2000000 in
theorem ban76 : Guard atlas (2^Runs.index 25 2 1) := guard_of_cover (C:=cv76) (by decide) (by decide) (by decide +kernel)
def cv77 : Cover := ⟨(.split 39 (.split 3 (.stop 4352 449 11266 1475) (.split 9 (.stop 384 450 8004 384) (.stop 2 69 1736 2))) (.stop 8960 1153 1602 1016006)),
(.split 14 (.stop 64 321 326 64) (.split 8 (.stop 704 129 642 3782) (.stop 4544 12993 3076 28165))),
(.split 8 (.split 9 (.stop 0 450 1092 0) (.split 22 (.split 24 (.stop 0 1865 1098 0) (.split 31 (.stop 256 3265 127627 84620) (.stop 0 66 454 0))) (.stop 320 4417 11266 2819))) (.stop 320 1025 3075 9348)),
(.split 26 (.stop 128 1537 258 707) (.stop 320 1 2819 1668)),
(.split 27 (.stop 0 513 834 195) (.stop 704 257 10306 516)),
(.split 3 (.stop 0 321 386 132) (.stop 384 897 4419 9796)),
(.split 5 (.stop 0 321 386 132) (.stop 384 897 4419 9796)),
(.split 11 (.stop 0 513 258 3) (.stop 0 579 452 0))⟩
set_option maxHeartbeats 2000000 in
theorem ban77 : Guard atlas (2^Runs.index 25 2 2) := guard_of_cover (C:=cv77) (by decide) (by decide) (by decide +kernel)
def cv78 : Cover := ⟨(.split 31 (.split 1 (.stop 0 578 324 0) (.split 6 (.stop 20544 2945 12930 34885) (.split 4 (.stop 384 450 8009 384) (.stop 1 69 1739 1)))) (.stop 6848 4417 729730 132995)),
(.split 29 (.stop 192 897 514 709) (.split 0 (.stop 27584 3969 6979 104202) (.stop 2816 25345 31301 269641))),
(.split 12 (.stop 0 129 2 3) (.stop 0 67 452 0)),
(.split 11 (.stop 128 193 450 131) (.stop 0 66 453 0)),
(.split 6 (.stop 0 321 386 132) (.stop 384 897 4419 9796)),
(.split 3 (.stop 0 321 386 132) (.stop 384 897 4419 9796)),
(.split 31 (.stop 0 5825 2050 1155) (.stop 24704 12929 1862723 330564)),
(.split 21 (.stop 0 1025 1410 260) (.stop 2816 5761 56386 99396))⟩
set_option maxHeartbeats 2000000 in
theorem ban78 : Guard atlas (2^Runs.index 26 2 6) := guard_of_cover (C:=cv78) (by decide) (by decide) (by decide +kernel)
def cv79 : Cover := ⟨(.split 11 (.split 9 (.split 12 (.stop 0 65 966 0) (.stop 193 322 3397 193)) (.stop 448 898 2691 12484)) (.stop 512 1 1858 1092)),
(.split 14 (.stop 64 321 326 64) (.split 3 (.stop 704 129 642 3782) (.stop 4544 12993 3076 28165))),
(.split 32 (.stop 0 3009 450 259) (.stop 128 2177 21443 206916)),
(.split 34 (.split 26 (.stop 704 385 14338 29315) (.split 32 (.stop 64 1 514 67) (.stop 17792 385 73411 2394951))) (.stop 0 257 963 112839)),
(.split 6 (.stop 0 321 386 132) (.stop 384 897 4419 9796)),
(.split 12 (.stop 0 65 130 4) (.stop 512 1025 1091 4164)),
(.split 0 (.stop 0 321 386 132) (.stop 384 897 4419 9796)),
(.split 11 (.stop 0 513 258 3) (.stop 0 579 452 0))⟩
set_option maxHeartbeats 2000000 in
theorem ban79 : Guard atlas (2^Runs.index 27 2 8) := guard_of_cover (C:=cv79) (by decide) (by decide) (by decide +kernel)
def cv80 : Cover := ⟨(.split 36 (.stop 0 1 2627 2948) (.split 21 (.stop 25472 5313 194 60422) (.split 51 (.stop 3520 385 25986 491848) (.stop 3776 12929 45443 5225415)))),
(.split 29 (.stop 192 129 514 1478) (.split 42 (.stop 64 385 259 6857) (.stop 0 578 4550 0))),
(.split 12 (.stop 0 129 2 3) (.stop 0 67 452 0)),
(.split 11 (.stop 128 193 450 131) (.stop 0 66 453 0)),
(.split 1 (.stop 0 513 834 451) (.stop 1 1218 69 1)),
(.split 6 (.stop 0 961 898 515) (.split 5 (.stop 448 129 14723 10244) (.stop 128 578 3527 128))),
(.split 3 (.stop 0 513 770 515) (.stop 448 2177 2179 16069)),
(.split 24 (.stop 0 2241 2434 1667) (.stop 384 2691 45637 56391))⟩
set_option maxHeartbeats 2000000 in
theorem ban80 : Guard atlas (2^Runs.index 0 3 12) := guard_of_cover (C:=cv80) (by decide) (by decide) (by decide +kernel)
def cv81 : Cover := ⟨(.split 42 (.split 16 (.stop 1408 961 19138 2819) (.split 24 (.stop 8064 193 4291 122631) (.stop 25344 1281 30404 580552))) (.stop 3200 641 3394 134724)),
(.split 44 (.stop 192 2433 1282 3011) (.split 5 (.stop 3392 3969 2 100166) (.stop 7424 1409 3074 102537))),
(.split 12 (.stop 0 129 2 3) (.stop 0 67 452 0)),
(.split 11 (.stop 128 193 450 131) (.stop 0 66 453 0)),
(.split 1 (.stop 0 513 834 451) (.stop 1 1218 69 1)),
(.split 5 (.stop 0 513 386 132) (.stop 320 1 1283 3524)),
(.split 3 (.stop 0 513 770 515) (.stop 448 2177 2179 16069)),
(.split 6 (.stop 0 513 770 515) (.stop 448 2177 2179 16069))⟩
set_option maxHeartbeats 2000000 in
theorem ban81 : Guard atlas (2^Runs.index 2 3 9) := guard_of_cover (C:=cv81) (by decide) (by decide) (by decide +kernel)
def cv82 : Cover := ⟨(.split 12 (.split 9 (.split 11 (.stop 0 65 963 0) (.stop 193 322 3398 193)) (.stop 2176 1409 450 12484)) (.stop 512 1 1091 1861)),
(.split 17 (.stop 64 1 1604 134) (.stop 1 2244 1862 1)),
(.split 27 (.stop 0 129 386 195) (.stop 896 1 10306 5700)),
(.split 21 (.stop 128 1217 1346 4355) (.split 36 (.stop 192 1 13187 15300) (.stop 6656 51329 154499 641028))),
(.split 1 (.stop 0 513 834 451) (.stop 1 1218 69 1)),
(.split 46 (.stop 0 23489 18178 11907) (.stop 2816 16385 3120707 2298181)),
(.split 3 (.stop 0 513 770 515) (.stop 448 2177 2179 16069)),
(.split 7 (.stop 0 321 386 132) (.stop 384 897 4419 9796))⟩
set_option maxHeartbeats 2000000 in
theorem ban82 : Guard atlas (2^Runs.index 3 3 1) := guard_of_cover (C:=cv82) (by decide) (by decide) (by decide +kernel)
def cv83 : Cover := ⟨(.split 11 (.split 5 (.stop 0 579 325 0) (.split 12 (.stop 0 67 327 0) (.stop 256 1665 1091 2372))) (.stop 512 1 1858 1092)),
(.split 14 (.stop 64 321 326 64) (.split 52 (.stop 192 1921 15044 60422) (.stop 128 2497 108803 241866))),
(.split 4 (.split 3 (.stop 128 193 1282 387) (.stop 896 385 4419 9796)) (.stop 2 837 1735 2)),
(.split 11 (.stop 128 385 258 707) (.split 19 (.split 17 (.stop 64 65 2 515) (.stop 896 385 4420 29509)) (.stop 128 1346 9350 37575))),
(.split 1 (.stop 0 513 834 451) (.stop 1 1218 69 1)),
(.split 12 (.stop 0 65 130 4) (.stop 512 1025 1091 4164)),
(.split 3 (.stop 0 513 770 515) (.stop 448 2177 2179 16069)),
(.split 7 (.stop 0 321 386 132) (.stop 384 897 4419 9796))⟩
set_option maxHeartbeats 2000000 in
theorem ban83 : Guard atlas (2^Runs.index 3 3 23) := guard_of_cover (C:=cv83) (by decide) (by decide) (by decide +kernel)
def cv84 : Cover := ⟨(.split 11 (.split 54 (.stop 64 4737 25859 13189) (.split 9 (.stop 62144 897 2 835) (.stop 1024 1281 2499 12488))) (.stop 512 1 1858 1092)),
(.split 14 (.stop 64 321 326 64) (.split 52 (.stop 64 897 7556 12233) (.stop 1856 385 141061 653127))),
(.split 4 (.split 3 (.stop 128 193 1282 387) (.stop 896 385 4419 9796)) (.stop 2 837 1735 2)),
(.split 5 (.split 34 (.stop 192 897 12930 21891) (.stop 0 769 963 20676)) (.stop 0 641 6210 6212)),
(.split 1 (.stop 0 513 834 451) (.stop 1 1218 69 1)),
(.split 8 (.stop 0 321 386 132) (.stop 384 897 4419 9796)),
(.split 3 (.stop 0 513 770 515) (.stop 448 2177 2179 16069)),
(.split 11 (.stop 0 513 258 3) (.stop 0 579 452 0))⟩
set_option maxHeartbeats 2000000 in
theorem ban84 : Guard atlas (2^Runs.index 4 3 23) := guard_of_cover (C:=cv84) (by decide) (by decide) (by decide +kernel)
def cv85 : Cover := ⟨(.split 31 (.stop 0 1 2627 2948) (.split 26 (.stop 59968 3073 2 362819) (.split 51 (.stop 448 1 8706 72520) (.stop 4736 25025 106114 6531783)))),
(.split 29 (.stop 192 129 514 1478) (.split 7 (.stop 2240 321 1027 16649) (.stop 13760 39105 28162 3075))),
(.split 12 (.stop 0 129 2 3) (.stop 0 67 452 0)),
(.split 11 (.stop 128 193 450 131) (.stop 0 66 453 0)),
(.split 1 (.stop 0 513 834 451) (.stop 1 1218 69 1)),
(.split 51 (.split 54 (.stop 9664 13569 7027714 3846467) (.split 8 (.stop 5362496 2817 165891 22925895) (.stop 1984 55937 16069 2905224))) (.stop 11264 22337 6241475 7197060)),
(.split 3 (.stop 0 513 770 515) (.stop 448 2177 2179 16069)),
(.split 21 (.stop 0 1025 1410 260) (.stop 2816 5761 56386 99396))⟩
set_option maxHeartbeats 2000000 in
theorem ban85 : Guard atlas (2^Runs.index 6 3 12) := guard_of_cover (C:=cv85) (by decide) (by decide) (by decide +kernel)
def cv86 : Cover := ⟨(.split 12 (.split 26 (.stop 64 257 130 1668) (.split 9 (.stop 0 67 583 0) (.stop 384 8579 5316 36679))) (.stop 512 1 1091 1861)),
(.split 17 (.stop 64 1 1604 134) (.stop 1 2244 1862 1)),
(.split 27 (.stop 0 129 386 195) (.stop 896 1 10306 5700)),
(.split 7 (.split 36 (.stop 0 1 3778 4419) (.stop 128 1153 26434 89795)) (.stop 320 1025 3075 9348)),
(.split 1 (.stop 0 513 834 451) (.stop 1 1218 69 1)),
(.split 12 (.stop 0 257 130 4) (.split 41 (.stop 0 193 66 515) (.split 47 (.stop 384 14273 258 419846) (.stop 7424 1409 923268 2286087)))),
(.split 3 (.stop 0 513 770 515) (.stop 448 2177 2179 16069)),
(.split 17 (.stop 0 2241 642 3) (.stop 896 385 29507 13380))⟩
set_option maxHeartbeats 2000000 in
theorem ban86 : Guard atlas (2^Runs.index 6 3 1) := guard_of_cover (C:=cv86) (by decide) (by decide) (by decide +kernel)
def cv87 : Cover := ⟨(.split 41 (.split 17 (.stop 640 385 898 9541) (.split 24 (.stop 8064 193 4291 122628) (.stop 1280 55171 63556 1282121))) (.stop 3200 641 134723 3397)),
(.split 44 (.stop 192 1281 1666 3780) (.split 3 (.stop 29312 257 31172 758535) (.stop 7424 1409 3077 102534))),
(.split 12 (.stop 0 129 2 3) (.stop 0 67 452 0)),
(.split 11 (.stop 128 193 450 131) (.stop 0 66 453 0)),
(.split 2 (.stop 0 513 770 515) (.stop 448 2177 2179 16069)),
(.split 5 (.stop 0 513 770 515) (.stop 448 2177 2179 16069)),
(.split 0 (.stop 0 513 834 451) (.stop 1 1218 69 1)),
(.split 6 (.stop 0 513 386 132) (.stop 320 1 1283 3524))⟩
set_option maxHeartbeats 2000000 in
theorem ban87 : Guard atlas (2^Runs.index 7 3 18) := guard_of_cover (C:=cv87) (by decide) (by decide) (by decide +kernel)
def cv88 : Cover := ⟨(.split 41 (.split 7 (.split 9 (.stop 9216 5441 834 73861) (.split 1 (.stop 31680 10753 21250 16582) (.stop 640 1 834 6219))) (.stop 384 17025 5314 111939)) (.stop 3200 641 134723 3397)),
(.split 44 (.stop 192 1281 1666 3780) (.split 3 (.stop 29312 257 31172 758535) (.stop 7424 1409 3077 102534))),
(.split 12 (.stop 0 129 2 3) (.stop 0 67 452 0)),
(.split 11 (.stop 128 193 450 131) (.stop 0 66 453 0)),
(.split 2 (.stop 0 513 770 515) (.stop 448 2177 2179 16069)),
(.split 36 (.stop 0 257 4354 3843) (.stop 512 4417 1048258 447491)),
(.split 0 (.stop 0 513 834 451) (.stop 1 1218 69 1)),
(.split 7 (.stop 0 321 386 132) (.stop 384 897 4419 9796))⟩
set_option maxHeartbeats 2000000 in
theorem ban88 : Guard atlas (2^Runs.index 9 3 18) := guard_of_cover (C:=cv88) (by decide) (by decide) (by decide +kernel)
def cv89 : Cover := ⟨(.split 41 (.stop 0 769 130 1796) (.split 24 (.split 5 (.stop 0 581 327 0) (.split 3 (.stop 13632 1793 10242 1219) (.stop 1088 321 772 9351))) (.stop 2176 79875 63556 991816))),
(.split 29 (.stop 192 129 514 1478) (.split 52 (.stop 1728 16385 3074 103622) (.stop 512 4417 87300 1016010))),
(.split 12 (.stop 0 129 2 3) (.stop 0 67 452 0)),
(.split 11 (.stop 128 193 450 131) (.stop 0 66 453 0)),
(.split 2 (.stop 0 513 770 515) (.stop 448 2177 2179 16069)),
(.split 41 (.stop 0 1409 2626 963) (.stop 3200 1153 169282 20675)),
(.split 0 (.stop 0 513 834 451) (.stop 1 1218 69 1)),
(.split 7 (.stop 0 321 386 132) (.stop 384 897 4419 9796))⟩
set_option maxHeartbeats 2000000 in
theorem ban89 : Guard atlas (2^Runs.index 9 3 3) := guard_of_cover (C:=cv89) (by decide) (by decide) (by decide +kernel)
def cv90 : Cover := ⟨(.split 46 (.stop 0 5761 10754 1155) (.split 7 (.split 0 (.stop 0 325 966 0) (.split 2 (.stop 1600 513 2 6217) (.split 9 (.stop 1344 1153 386 2117) (.stop 6656 2689 8258 12485)))) (.stop 60416 1107585 10498 41347))),
(.split 29 (.stop 192 129 514 1478) (.split 42 (.stop 64 385 259 6857) (.stop 0 578 4550 0))),
(.split 12 (.stop 0 129 2 3) (.stop 0 67 452 0)),
(.split 11 (.stop 128 193 450 131) (.stop 0 66 453 0)),
(.split 2 (.stop 0 513 770 515) (.stop 448 2177 2179 16069)),
(.split 1 (.stop 0 961 898 515) (.split 0 (.stop 448 129 14723 10244) (.stop 128 578 3527 128))),
(.split 0 (.stop 0 513 834 451) (.stop 1 1218 69 1)),
(.split 7 (.stop 0 321 386 132) (.stop 384 897 4419 9796))⟩
set_option maxHeartbeats 2000000 in
theorem ban90 : Guard atlas (2^Runs.index 9 3 12) := guard_of_cover (C:=cv90) (by decide) (by decide) (by decide +kernel)
def cv91 : Cover := ⟨(.split 41 (.split 8 (.split 3 (.stop 5376 1153 962 16902) (.split 9 (.stop 832 129 642 2629) (.split 24 (.stop 3072 321 4164 46985) (.stop 2176 7171 27205 228430)))) (.stop 1280 21761 7106 129859)) (.stop 3200 641 134723 3397)),
(.split 44 (.stop 192 1281 1666 3780) (.split 3 (.stop 29312 257 31172 758535) (.stop 7424 1409 3077 102534))),
(.split 12 (.stop 0 129 2 3) (.stop 0 67 452 0)),
(.split 11 (.stop 128 193 450 131) (.stop 0 66 453 0)),
(.split 2 (.stop 0 513 770 515) (.stop 448 2177 2179 16069)),
(.split 8 (.stop 0 321 386 132) (.stop 384 897 4419 9796)),
(.split 0 (.stop 0 513 834 451) (.stop 1 1218 69 1)),
(.split 24 (.stop 0 2241 2434 1667) (.stop 384 2691 45637 56391))⟩
set_option maxHeartbeats 2000000 in
theorem ban91 : Guard atlas (2^Runs.index 10 3 18) := guard_of_cover (C:=cv91) (by decide) (by decide) (by decide +kernel)
def cv92 : Cover := ⟨(.split 39 (.split 12 (.stop 896 65 3397 896) (.stop 512 1 1092 1862)) (.stop 768 15363 733764 1016006)),
(.split 14 (.stop 192 321 1090 192) (.split 5 (.stop 704 321 1027 5511) (.stop 4544 12993 28162 3075))),
(.split 42 (.stop 128 641 2 4740) (.stop 320 1 5122 13763)),
(.split 52 (.stop 128 16385 31106 17027) (.stop 8576 385 1096642 1411141)),
(.split 2 (.stop 0 513 770 515) (.stop 448 2177 2179 16069)),
(.split 8 (.stop 0 321 386 132) (.stop 384 897 4419 9796)),
(.split 0 (.stop 0 513 834 451) (.stop 1 1218 69 1)),
(.split 36 (.split 39 (.stop 256 1473 44291 84612) (.split 47 (.stop 2688 3265 358791 423304) (.stop 0 69 454 0))) (.stop 896 7553 1524034 1274051))⟩
set_option maxHeartbeats 2000000 in
theorem ban92 : Guard atlas (2^Runs.index 10 3 4) := guard_of_cover (C:=cv92) (by decide) (by decide) (by decide +kernel)
def cv93 : Cover := ⟨(.split 42 (.split 5 (.split 9 (.stop 5376 321 834 29059) (.split 1 (.stop 3520 385 2563 36680) (.stop 3136 1089 6210 3136))) (.stop 1280 21761 7106 129862)) (.stop 3200 641 3394 134724)),
(.split 44 (.stop 192 2433 1282 3011) (.split 8 (.stop 17216 20097 2562 646214) (.stop 1664 6401 3074 59529))),
(.split 12 (.stop 0 129 2 3) (.stop 0 67 452 0)),
(.split 11 (.stop 128 193 450 131) (.stop 0 66 453 0)),
(.split 2 (.stop 0 513 770 515) (.stop 448 2177 2179 16069)),
(.split 36 (.stop 0 257 4354 3843) (.stop 512 4417 1048258 447491)),
(.split 0 (.stop 0 513 834 451) (.stop 1 1218 69 1)),
(.split 24 (.stop 0 2241 2434 1667) (.stop 384 2691 45637 56391))⟩
set_option maxHeartbeats 2000000 in
theorem ban93 : Guard atlas (2^Runs.index 11 3 9) := guard_of_cover (C:=cv93) (by decide) (by decide) (by decide +kernel)
def cv94 : Cover := ⟨(.split 34 (.split 12 (.stop 896 65 3397 896) (.stop 512 1 1092 1862)) (.stop 768 15363 733764 1016006)),
(.split 41 (.stop 64 1 1604 902) (.stop 2816 193 48322 43142)),
(.split 8 (.split 0 (.split 9 (.stop 0 451 1093 0) (.stop 448 3073 1411 6212)) (.stop 320 1 1283 3524)) (.stop 320 1025 3075 9348)),
(.split 4 (.split 2 (.stop 128 193 1282 387) (.stop 896 385 4419 9796)) (.stop 3 837 1735 3)),
(.split 2 (.stop 0 513 770 515) (.stop 448 2177 2179 16069)),
(.split 29 (.stop 0 897 1090 707) (.stop 512 385 6853 8007)),
(.split 0 (.stop 0 513 834 451) (.stop 1 1218 69 1)),
(.split 41 (.stop 0 2241 642 387) (.stop 512 1025 37955 10308))⟩
set_option maxHeartbeats 2000000 in
theorem ban94 : Guard atlas (2^Runs.index 11 3 13) := guard_of_cover (C:=cv94) (by decide) (by decide) (by decide +kernel)
def cv95 : Cover := ⟨(.split 12 (.split 54 (.stop 64 4737 13186 25860) (.split 9 (.stop 62144 1 770 964) (.stop 1408 1025 2370 12488))) (.stop 512 1 1091 1861)),
(.split 14 (.stop 192 321 1090 192) (.split 51 (.stop 192 16129 2818 36042) (.stop 1856 385 141058 653128))),
(.split 8 (.split 34 (.stop 192 1665 27010 20099) (.stop 2048 257 34500 9157)) (.stop 320 1025 3075 9348)),
(.split 49 (.split 2 (.stop 5120 193 36226 12035) (.stop 896 385 4419 9796)) (.stop 5184 5378 27267 9144518)),
(.split 2 (.stop 0 513 770 515) (.stop 448 2177 2179 16069)),
(.split 26 (.stop 0 449 898 387) (.stop 128 769 10306 1092)),
(.split 0 (.stop 0 513 834 451) (.stop 1 1218 69 1)),
(.split 51 (.stop 0 23105 13698 3332) (.stop 896 7553 1524035 2298180))⟩
set_option maxHeartbeats 2000000 in
theorem ban95 : Guard atlas (2^Runs.index 11 3 16) := guard_of_cover (C:=cv95) (by decide) (by decide) (by decide +kernel)
def cv96 : Cover := ⟨(.split 39 (.split 12 (.stop 896 65 3397 896) (.stop 512 1 1092 1862)) (.stop 768 15363 733764 1016006)),
(.split 14 (.stop 192 321 1090 192) (.split 27 (.stop 64 385 259 2247) (.stop 0 578 1483 0))),
(.split 42 (.stop 128 641 2 4740) (.stop 320 1 5122 13763)),
(.split 4 (.split 2 (.stop 128 193 1282 387) (.stop 896 385 4419 9796)) (.stop 3 837 1735 3)),
(.split 2 (.stop 0 513 770 515) (.stop 448 2177 2179 16069)),
(.split 29 (.stop 0 897 1090 707) (.stop 512 385 6853 8007)),
(.split 0 (.stop 0 513 834 451) (.stop 1 1218 69 1)),
(.split 8 (.split 9 (.stop 256 1473 9347 4868) (.split 47 (.stop 128 3265 23431 41864) (.stop 266432 9857 6094595 3594182))) (.stop 192 385 7106 1283))⟩
set_option maxHeartbeats 2000000 in
theorem ban96 : Guard atlas (2^Runs.index 12 3 4) := guard_of_cover (C:=cv96) (by decide) (by decide) (by decide +kernel)
def cv97 : Cover := ⟨(.split 12 (.split 41 (.split 11 (.stop 0 66 323 0) (.stop 128 641 66 67)) (.stop 704 65 25861 18950)) (.stop 512 1 1091 1861)),
(.split 14 (.stop 192 321 1090 192) (.split 42 (.stop 192 1025 258 451) (.stop 6464 2369 28164 212488))),
(.split 12 (.stop 0 129 2 195) (.split 0 (.split 8 (.stop 0 326 583 0) (.split 19 (.stop 2880 2177 9090 12483) (.stop 256 27715 95748 75206))) (.stop 320 1 1284 3525))),
(.split 4 (.split 2 (.stop 128 193 1282 387) (.stop 896 385 4419 9796)) (.stop 3 837 1735 3)),
(.split 2 (.stop 0 513 770 515) (.stop 448 2177 2179 16069)),
(.split 26 (.stop 0 449 898 387) (.stop 128 769 10306 1092)),
(.split 0 (.stop 0 513 834 451) (.stop 1 1218 69 1)),
(.split 37 (.stop 0 1537 1154 2308) (.stop 320 1025 84611 112836))⟩
set_option maxHeartbeats 2000000 in
theorem ban97 : Guard atlas (2^Runs.index 12 3 7) := guard_of_cover (C:=cv97) (by decide) (by decide) (by decide +kernel)
def cv98 : Cover := ⟨(.split 12 (.split 8 (.stop 0 322 580 0) (.split 11 (.stop 0 67 324 0) (.stop 256 1665 1091 2372))) (.stop 512 1 1091 1861)),
(.split 14 (.stop 192 321 1090 192) (.split 51 (.stop 192 1 1538 28357) (.stop 320 1025 84610 338635))),
(.split 12 (.stop 0 129 2 195) (.split 0 (.split 8 (.stop 0 326 583 0) (.split 19 (.stop 2880 2177 9090 12483) (.stop 256 27715 95748 75206))) (.stop 320 1 1284 3525))),
(.split 49 (.split 2 (.stop 5120 193 36226 12035) (.stop 896 385 4419 9796)) (.stop 5184 5378 27267 9144518)),
(.split 2 (.stop 0 513 770 515) (.stop 448 2177 2179 16069)),
(.split 26 (.stop 0 449 898 387) (.stop 128 769 10306 1092)),
(.split 0 (.stop 0 513 834 451) (.stop 1 1218 69 1)),
(.split 37 (.stop 0 1537 1154 2308) (.stop 320 1025 84611 112836))⟩
set_option maxHeartbeats 2000000 in
theorem ban98 : Guard atlas (2^Runs.index 12 3 16) := guard_of_cover (C:=cv98) (by decide) (by decide) (by decide +kernel)
def cv99 : Cover := ⟨(.split 32 (.stop 0 2881 2690 3) (.split 22 (.stop 25472 5313 194 60419) (.split 52 (.stop 3520 385 25986 491845) (.stop 3776 12929 45443 5225416)))),
(.split 29 (.stop 192 897 514 709) (.split 41 (.stop 64 65 3 1674) (.stop 0 581 4553 0))),
(.split 12 (.stop 0 129 2 3) (.stop 0 67 452 0)),
(.split 11 (.stop 128 193 450 131) (.stop 0 66 453 0)),
(.split 24 (.stop 0 2241 2434 1667) (.stop 3200 2177 53701 112839)),
(.split 0 (.stop 0 513 770 515) (.stop 448 2177 2179 16069)),
(.split 7 (.stop 0 961 898 515) (.split 8 (.stop 448 129 14723 10244) (.stop 128 578 3527 128))),
(.split 1 (.stop 0 513 386 132) (.stop 320 1 1283 3524))⟩
set_option maxHeartbeats 2000000 in
theorem ban99 : Guard atlas (2^Runs.index 13 3 24) := guard_of_cover (C:=cv99) (by decide) (by decide) (by decide +kernel)
def cv100 : Cover := ⟨(.split 31 (.split 26 (.split 9 (.split 49 (.stop 832 53505 3587 241860) (.stop 5120 769 209604 2983623)) (.stop 384 1153 10178 12484)) (.stop 448 65 2 5126)) (.stop 128 8321 451523 959556)),
(.split 29 (.stop 192 897 514 709) (.split 6 (.stop 2240 129 642 11466) (.stop 13760 39105 3076 28165))),
(.split 12 (.stop 0 129 2 3) (.stop 0 67 452 0)),
(.split 11 (.stop 128 193 450 131) (.stop 0 66 453 0)),
(.split 22 (.stop 0 1025 1410 260) (.stop 2816 5761 56386 99396)),
(.split 0 (.stop 0 513 770 515) (.stop 448 2177 2179 16069)),
(.split 47 (.split 49 (.stop 9664 13569 7027714 3846467) (.split 5 (.stop 564416 2817 17922 3032007) (.stop 1984 55937 16066 2905224))) (.stop 11264 22337 6241475 7197060)),
(.split 1 (.stop 0 513 386 132) (.stop 320 1 1283 3524))⟩
set_option maxHeartbeats 2000000 in
theorem ban100 : Guard atlas (2^Runs.index 14 3 24) := guard_of_cover (C:=cv100) (by decide) (by decide) (by decide +kernel)
def cv101 : Cover := ⟨(.split 11 (.split 27 (.stop 0 1 707 132) (.split 9 (.stop 0 67 580 0) (.stop 12544 1281 8900 46538))) (.stop 512 1 1858 1092)),
(.split 16 (.stop 192 3329 130 197) (.stop 1 2243 1863 1)),
(.split 6 (.split 32 (.stop 0 1 4418 3779) (.stop 128 1153 26434 89796)) (.stop 0 641 6210 6212)),
(.split 26 (.stop 128 1537 258 707) (.stop 320 1 2819 1668)),
(.split 16 (.stop 0 2241 642 3) (.stop 896 385 29507 13380)),
(.split 0 (.stop 0 513 770 515) (.stop 448 2177 2179 16069)),
(.split 11 (.stop 0 257 130 4) (.split 42 (.stop 0 193 66 515) (.split 46 (.stop 384 14273 258 419846) (.stop 7424 1409 923268 2286087)))),
(.split 1 (.stop 0 513 386 132) (.stop 320 1 1283 3524))⟩
set_option maxHeartbeats 2000000 in
theorem ban101 : Guard atlas (2^Runs.index 14 3 2) := guard_of_cover (C:=cv101) (by decide) (by decide) (by decide +kernel)
def cv102 : Cover := ⟨(.split 12 (.split 49 (.stop 64 4737 13186 25860) (.split 9 (.stop 62144 1 770 964) (.stop 1408 1025 2370 12488))) (.stop 512 1 1091 1861)),
(.split 14 (.stop 192 321 1090 192) (.split 46 (.stop 192 16129 2818 36042) (.stop 1856 385 141058 653128))),
(.split 8 (.split 39 (.stop 192 897 21890 12931) (.stop 896 1 834 20676)) (.stop 320 1025 3075 9348)),
(.split 4 (.split 0 (.stop 128 193 386 1283) (.stop 896 385 9795 4420)) (.stop 1 836 1734 1)),
(.split 12 (.stop 0 513 258 3) (.stop 0 579 452 0)),
(.split 0 (.stop 0 513 770 515) (.stop 448 2177 2179 16069)),
(.split 5 (.stop 0 321 386 132) (.stop 384 897 4419 9796)),
(.split 1 (.stop 0 513 386 132) (.stop 320 1 1283 3524))⟩
set_option maxHeartbeats 2000000 in
theorem ban102 : Guard atlas (2^Runs.index 16 3 16) := guard_of_cover (C:=cv102) (by decide) (by decide) (by decide +kernel)
def cv103 : Cover := ⟨(.split 12 (.split 8 (.stop 0 322 580 0) (.split 11 (.stop 0 67 324 0) (.stop 256 1665 1091 2372))) (.stop 512 1 1091 1861)),
(.split 14 (.stop 192 321 1090 192) (.split 46 (.stop 192 1 1538 28357) (.stop 320 1025 84610 338635))),
(.split 12 (.stop 0 129 2 195) (.split 19 (.split 16 (.stop 64 65 2 515) (.stop 896 385 4420 29510)) (.stop 1088 386 42950 44295))),
(.split 4 (.split 0 (.stop 128 193 386 1283) (.stop 896 385 9795 4420)) (.stop 1 836 1734 1)),
(.split 6 (.stop 0 321 386 132) (.stop 384 897 4419 9796)),
(.split 0 (.stop 0 513 770 515) (.stop 448 2177 2179 16069)),
(.split 11 (.stop 0 65 130 4) (.stop 512 1025 1091 4164)),
(.split 1 (.stop 0 513 386 132) (.stop 320 1 1283 3524))⟩
set_option maxHeartbeats 2000000 in
theorem ban103 : Guard atlas (2^Runs.index 17 3 16) := guard_of_cover (C:=cv103) (by decide) (by decide) (by decide +kernel)
def cv104 : Cover := ⟨(.split 11 (.split 9 (.split 12 (.stop 0 65 966 0) (.stop 193 322 3397 193)) (.stop 448 898 2691 12484)) (.stop 512 1 1858 1092)),
(.split 21 (.stop 192 3329 130 197) (.stop 1 2243 1863 1)),
(.split 17 (.stop 128 1345 1218 4356) (.split 37 (.stop 192 1 15299 13188) (.stop 6656 51329 154499 641029))),
(.split 26 (.stop 128 1537 258 707) (.stop 320 1 2819 1668)),
(.split 6 (.stop 0 321 386 132) (.stop 384 897 4419 9796)),
(.split 0 (.stop 0 513 770 515) (.stop 448 2177 2179 16069)),
(.split 52 (.stop 0 23489 18178 11907) (.stop 2816 16385 3120707 2298181)),
(.split 1 (.stop 0 513 386 132) (.stop 320 1 1283 3524))⟩
set_option maxHeartbeats 2000000 in
theorem ban104 : Guard atlas (2^Runs.index 17 3 2) := guard_of_cover (C:=cv104) (by decide) (by decide) (by decide +kernel)
def cv105 : Cover := ⟨(.split 11 (.split 42 (.split 12 (.stop 0 66 326 0) (.stop 128 641 66 67)) (.stop 704 65 18947 25860)) (.stop 512 1 1858 1092)),
(.split 14 (.stop 64 321 326 64) (.split 41 (.stop 192 257 130 1348) (.stop 6464 2369 28163 212487))),
(.split 4 (.split 1 (.stop 128 193 386 1283) (.stop 896 385 9795 4420)) (.stop 0 836 1734 0)),
(.split 11 (.stop 128 385 258 707) (.split 2 (.split 3 (.split 5 (.stop 0 583 328 0) (.split 24 (.stop 2880 2177 9090 12483) (.stop 13184 257 46404 37574))) (.stop 1280 257 1090 12485)) (.stop 320 577 6213 320))),
(.split 31 (.stop 0 1537 1154 2308) (.stop 320 1025 84611 112836)),
(.split 0 (.stop 0 513 386 132) (.stop 320 1 1283 3524)),
(.split 27 (.stop 0 449 898 387) (.stop 128 769 10306 1092)),
(.split 1 (.stop 0 513 770 515) (.stop 448 2177 2179 16069))⟩
set_option maxHeartbeats 2000000 in
theorem ban105 : Guard atlas (2^Runs.index 18 3 5) := guard_of_cover (C:=cv105) (by decide) (by decide) (by decide +kernel)
def cv106 : Cover := ⟨(.split 11 (.split 5 (.stop 0 579 325 0) (.split 12 (.stop 0 67 327 0) (.stop 256 1665 1091 2372))) (.stop 512 1 1858 1092)),
(.split 14 (.stop 64 321 326 64) (.split 52 (.stop 192 1921 15044 60422) (.stop 128 2497 108803 241866))),
(.split 49 (.split 1 (.stop 5120 193 12034 36227) (.stop 896 385 9795 4420)) (.stop 22016 10625 5186 9144519)),
(.split 11 (.stop 128 385 258 707) (.split 2 (.split 3 (.split 5 (.stop 0 583 328 0) (.split 24 (.stop 2880 2177 9090 12483) (.stop 13184 257 46404 37574))) (.stop 1280 257 1090 12485)) (.stop 320 577 6213 320))),
(.split 31 (.stop 0 1537 1154 2308) (.stop 320 1025 84611 112836)),
(.split 0 (.stop 0 513 386 132) (.stop 320 1 1283 3524)),
(.split 27 (.stop 0 449 898 387) (.stop 128 769 10306 1092)),
(.split 1 (.stop 0 513 770 515) (.stop 448 2177 2179 16069))⟩
set_option maxHeartbeats 2000000 in
theorem ban106 : Guard atlas (2^Runs.index 18 3 23) := guard_of_cover (C:=cv106) (by decide) (by decide) (by decide +kernel)
def cv107 : Cover := ⟨(.split 39 (.split 11 (.stop 896 65 3394 896) (.stop 512 1 1859 1093)) (.stop 5120 769 435397 209607)),
(.split 14 (.stop 64 321 326 64) (.split 26 (.stop 64 65 3 518) (.stop 0 581 1482 0))),
(.split 4 (.split 1 (.stop 128 193 386 1283) (.stop 896 385 9795 4420)) (.stop 0 836 1734 0)),
(.split 41 (.stop 128 1 642 4739) (.stop 320 1 13762 5123)),
(.split 5 (.split 9 (.stop 256 1473 9347 4868) (.split 46 (.stop 384 9921 163463 113288) (.stop 266432 9857 6094596 3594182))) (.stop 192 385 7106 1283)),
(.split 0 (.stop 0 513 386 132) (.stop 320 1 1283 3524)),
(.split 29 (.stop 0 897 1090 707) (.stop 384 2883 13765 28167)),
(.split 1 (.stop 0 513 770 515) (.stop 448 2177 2179 16069))⟩
set_option maxHeartbeats 2000000 in
theorem ban107 : Guard atlas (2^Runs.index 18 3 8) := guard_of_cover (C:=cv107) (by decide) (by decide) (by decide +kernel)
def cv108 : Cover := ⟨(.split 41 (.split 8 (.split 9 (.stop 5376 321 834 29062) (.split 1 (.stop 6208 641 1412 43847) (.stop 2112 13377 2178 11651))) (.stop 1280 21761 7106 129859)) (.stop 3200 641 134723 3397)),
(.split 44 (.stop 192 1281 1666 3780) (.split 5 (.stop 62144 129 11394 297157) (.stop 1664 6401 3077 59526))),
(.split 12 (.stop 0 129 2 3) (.stop 0 67 452 0)),
(.split 11 (.stop 128 193 450 131) (.stop 0 66 453 0)),
(.split 24 (.stop 0 2241 2434 1667) (.stop 3200 2177 53701 112839)),
(.split 0 (.stop 0 513 386 132) (.stop 320 1 1283 3524)),
(.split 37 (.stop 0 257 4354 3843) (.stop 512 4417 1048258 447491)),
(.split 1 (.stop 0 513 770 515) (.stop 448 2177 2179 16069))⟩
set_option maxHeartbeats 2000000 in
theorem ban108 : Guard atlas (2^Runs.index 19 3 18) := guard_of_cover (C:=cv108) (by decide) (by decide) (by decide +kernel)
def cv109 : Cover := ⟨(.split 11 (.split 54 (.stop 64 4737 25859 13189) (.split 9 (.stop 62144 897 2 835) (.stop 1024 1281 2499 12488))) (.stop 512 1 1858 1092)),
(.split 14 (.stop 64 321 326 64) (.split 52 (.stop 64 897 7556 12233) (.stop 1856 385 141061 653127))),
(.split 49 (.split 1 (.stop 5120 193 12034 36227) (.stop 896 385 9795 4420)) (.stop 22016 10625 5186 9144519)),
(.split 5 (.split 34 (.stop 192 897 12930 21891) (.stop 0 769 963 20676)) (.stop 0 641 6210 6212)),
(.split 52 (.stop 0 23105 13698 3332) (.stop 896 7553 1524035 2298180)),
(.split 0 (.stop 0 513 386 132) (.stop 320 1 1283 3524)),
(.split 27 (.stop 0 449 898 387) (.stop 128 769 10306 1092)),
(.split 1 (.stop 0 513 770 515) (.stop 448 2177 2179 16069))⟩
set_option maxHeartbeats 2000000 in
theorem ban109 : Guard atlas (2^Runs.index 19 3 23) := guard_of_cover (C:=cv109) (by decide) (by decide) (by decide +kernel)
def cv110 : Cover := ⟨(.split 39 (.split 11 (.stop 896 65 3394 896) (.stop 512 1 1859 1093)) (.stop 5120 769 435397 209607)),
(.split 42 (.stop 192 3329 130 1733) (.stop 2816 193 48325 43143)),
(.split 4 (.split 1 (.stop 128 193 386 1283) (.stop 896 385 9795 4420)) (.stop 0 836 1734 0)),
(.split 5 (.split 2 (.split 3 (.split 9 (.stop 0 66 1223 0) (.stop 896 449 3586 6212)) (.stop 1280 257 1090 12484)) (.stop 320 577 6212 320)) (.stop 0 641 6210 6212)),
(.split 42 (.stop 0 2241 642 387) (.stop 512 1025 37955 10308)),
(.split 0 (.stop 0 513 386 132) (.stop 320 1 1283 3524)),
(.split 29 (.stop 0 897 1090 707) (.stop 384 2883 13765 28167)),
(.split 1 (.stop 0 513 770 515) (.stop 448 2177 2179 16069))⟩
set_option maxHeartbeats 2000000 in
theorem ban110 : Guard atlas (2^Runs.index 19 3 26) := guard_of_cover (C:=cv110) (by decide) (by decide) (by decide +kernel)
def cv111 : Cover := ⟨(.split 42 (.split 5 (.split 0 (.stop 5376 1153 962 16899) (.split 9 (.stop 4864 1857 1602 17413) (.split 24 (.stop 3520 4353 514 48332) (.stop 1664 2177 12998 53709)))) (.stop 1280 21761 7106 129862)) (.stop 3200 641 3394 134724)),
(.split 44 (.stop 192 2433 1282 3011) (.split 0 (.stop 3392 3969 2 100166) (.stop 7424 1409 3074 102537))),
(.split 12 (.stop 0 129 2 3) (.stop 0 67 452 0)),
(.split 11 (.stop 128 193 450 131) (.stop 0 66 453 0)),
(.split 24 (.stop 0 2241 2434 1667) (.stop 3200 2177 53701 112839)),
(.split 0 (.stop 0 513 386 132) (.stop 320 1 1283 3524)),
(.split 5 (.stop 0 321 386 132) (.stop 384 897 4419 9796)),
(.split 1 (.stop 0 513 770 515) (.stop 448 2177 2179 16069))⟩
set_option maxHeartbeats 2000000 in
theorem ban111 : Guard atlas (2^Runs.index 20 3 9) := guard_of_cover (C:=cv111) (by decide) (by decide) (by decide +kernel)
def cv112 : Cover := ⟨(.split 34 (.split 11 (.stop 896 65 3394 896) (.stop 512 1 1859 1093)) (.stop 5120 769 435397 209607)),
(.split 14 (.stop 64 321 326 64) (.split 8 (.stop 704 129 642 3782) (.stop 4544 12993 3076 28165))),
(.split 51 (.stop 0 12225 3522 5635) (.stop 8576 385 1096643 1411140)),
(.split 41 (.stop 128 1 642 4739) (.stop 320 1 13762 5123)),
(.split 32 (.split 34 (.stop 256 1473 44291 84612) (.split 46 (.stop 256 3265 382983 253960) (.stop 0 66 454 0))) (.stop 896 7553 1524034 1274051)),
(.split 0 (.stop 0 513 386 132) (.stop 320 1 1283 3524)),
(.split 5 (.stop 0 321 386 132) (.stop 384 897 4419 9796)),
(.split 1 (.stop 0 513 770 515) (.stop 448 2177 2179 16069))⟩
set_option maxHeartbeats 2000000 in
theorem ban112 : Guard atlas (2^Runs.index 20 3 8) := guard_of_cover (C:=cv112) (by decide) (by decide) (by decide +kernel)
def cv113 : Cover := ⟨(.split 42 (.split 6 (.split 9 (.stop 9216 5441 834 73860) (.split 1 (.stop 5312 385 1668 47431) (.stop 2688 13825 9347 8069))) (.stop 384 17025 5314 111942)) (.stop 3200 641 3394 134724)),
(.split 44 (.stop 192 2433 1282 3011) (.split 0 (.stop 3392 3969 2 100166) (.stop 7424 1409 3074 102537))),
(.split 12 (.stop 0 129 2 3) (.stop 0 67 452 0)),
(.split 11 (.stop 128 193 450 131) (.stop 0 66 453 0)),
(.split 6 (.stop 0 321 386 132) (.stop 384 897 4419 9796)),
(.split 0 (.stop 0 513 386 132) (.stop 320 1 1283 3524)),
(.split 37 (.stop 0 257 4354 3843) (.stop 512 4417 1048258 447491)),
(.split 1 (.stop 0 513 770 515) (.stop 448 2177 2179 16069))⟩
set_option maxHeartbeats 2000000 in
theorem ban113 : Guard atlas (2^Runs.index 21 3 9) := guard_of_cover (C:=cv113) (by decide) (by decide) (by decide +kernel)
def cv114 : Cover := ⟨(.split 42 (.stop 0 961 770 963) (.split 19 (.split 8 (.stop 0 324 582 0) (.split 0 (.stop 13632 1793 10242 1219) (.stop 1408 129 580 6216))) (.stop 36480 2177 30404 419271))),
(.split 29 (.stop 192 897 514 709) (.split 51 (.stop 832 385 9092 62151) (.stop 512 4417 87299 1016011))),
(.split 12 (.stop 0 129 2 3) (.stop 0 67 452 0)),
(.split 11 (.stop 128 193 450 131) (.stop 0 66 453 0)),
(.split 6 (.stop 0 321 386 132) (.stop 384 897 4419 9796)),
(.split 0 (.stop 0 513 386 132) (.stop 320 1 1283 3524)),
(.split 42 (.stop 0 1409 2626 963) (.stop 3200 1153 169282 20675)),
(.split 1 (.stop 0 513 770 515) (.stop 448 2177 2179 16069))⟩
set_option maxHeartbeats 2000000 in
theorem ban114 : Guard atlas (2^Runs.index 21 3 6) := guard_of_cover (C:=cv114) (by decide) (by decide) (by decide +kernel)
def cv115 : Cover := ⟨(.split 47 (.stop 0 1153 9539 6980) (.split 6 (.split 3 (.stop 0 965 326 0) (.split 1 (.stop 1600 513 2 6214) (.split 9 (.stop 1344 1153 386 2117) (.stop 2688 5505 9411 12485)))) (.stop 60416 1107585 10498 41347))),
(.split 29 (.stop 192 897 514 709) (.split 41 (.stop 64 65 3 1674) (.stop 0 581 4553 0))),
(.split 12 (.stop 0 129 2 3) (.stop 0 67 452 0)),
(.split 11 (.stop 128 193 450 131) (.stop 0 66 453 0)),
(.split 6 (.stop 0 321 386 132) (.stop 384 897 4419 9796)),
(.split 0 (.stop 0 513 386 132) (.stop 320 1 1283 3524)),
(.split 2 (.stop 0 961 898 515) (.split 3 (.stop 448 129 14723 10244) (.stop 128 578 3527 128))),
(.split 1 (.stop 0 513 770 515) (.stop 448 2177 2179 16069))⟩
set_option maxHeartbeats 2000000 in
theorem ban115 : Guard atlas (2^Runs.index 21 3 24) := guard_of_cover (C:=cv115) (by decide) (by decide) (by decide +kernel)
def cv116 : Cover := ⟨(.split 41 (.split 8 (.split 4 (.split 2 (.stop 320 897 834 11142) (.stop 832 3393 3971 29061)) (.stop 3328 3073 8900 33993)) (.stop 1280 21761 7106 129859)) (.stop 3200 641 134723 3397)),
(.split 44 (.stop 192 1281 1666 3780) (.split 5 (.stop 62144 129 11394 297157) (.stop 1664 6401 3077 59526))),
(.split 12 (.stop 0 129 2 3) (.stop 0 67 452 0)),
(.split 11 (.stop 128 193 450 131) (.stop 0 66 453 0)),
(.split 22 (.stop 0 1025 1410 260) (.stop 2816 5761 56386 99396)),
(.split 8 (.stop 0 321 386 132) (.stop 384 897 4419 9796)),
(.split 47 (.stop 0 21697 11650 6787) (.stop 20864 91777 18506819 8733253)),
(.split 2 (.stop 0 321 386 132) (.stop 384 897 4419 9796))⟩
set_option maxHeartbeats 2000000 in
theorem ban116 : Guard atlas (2^Runs.index 22 3 18) := guard_of_cover (C:=cv116) (by decide) (by decide) (by decide +kernel)
def cv117 : Cover := ⟨(.split 39 (.split 8 (.split 26 (.stop 128 193 3141 902) (.stop 13568 769 27586 74823)) (.stop 512 6657 962 18755)) (.stop 1152 385 10179 1016005)),
(.split 14 (.stop 192 321 1090 192) (.split 1 (.stop 128 129 194 1674) (.stop 0 641 3074 9352))),
(.split 27 (.stop 0 129 386 195) (.stop 896 1 10306 5700)),
(.split 5 (.split 54 (.stop 0 3009 4994 10627) (.stop 6272 2177 1451461 2370758)) (.stop 0 641 6210 6212)),
(.split 12 (.stop 0 513 258 3) (.stop 0 579 452 0)),
(.split 8 (.stop 0 321 386 132) (.stop 384 897 4419 9796)),
(.split 11 (.stop 0 65 130 4) (.stop 512 1025 1091 4164)),
(.split 2 (.stop 0 321 386 132) (.stop 384 897 4419 9796))⟩
set_option maxHeartbeats 2000000 in
theorem ban117 : Guard atlas (2^Runs.index 22 3 1) := guard_of_cover (C:=cv117) (by decide) (by decide) (by decide +kernel)
def cv118 : Cover := ⟨(.split 11 (.split 27 (.stop 0 1 707 132) (.split 4 (.stop 0 67 580 0) (.stop 12544 1281 8900 46538))) (.stop 512 1 1858 1092)),
(.split 14 (.stop 64 321 326 64) (.split 36 (.stop 192 641 6340 12038) (.stop 512 4417 87299 338631))),
(.split 1 (.split 4 (.stop 0 451 1093 0) (.split 19 (.stop 0 1864 1097 0) (.split 31 (.stop 256 3265 127626 84619) (.stop 0 578 10699 0)))) (.stop 0 641 6210 6212)),
(.split 26 (.stop 128 1537 258 707) (.stop 320 1 2819 1668)),
(.split 27 (.stop 0 513 834 195) (.stop 704 257 10306 516)),
(.split 8 (.stop 0 321 386 132) (.stop 384 897 4419 9796)),
(.split 19 (.split 9 (.stop 256 449 9347 4868) (.split 42 (.stop 56384 12801 24707 72773) (.split 51 (.stop 384 14273 258 419849) (.stop 3648 2049 19650 108807)))) (.stop 128 897 450 37572)),
(.split 2 (.stop 0 321 386 132) (.stop 384 897 4419 9796))⟩
set_option maxHeartbeats 2000000 in
theorem ban118 : Guard atlas (2^Runs.index 22 3 2) := guard_of_cover (C:=cv118) (by decide) (by decide) (by decide +kernel)
def cv119 : Cover := ⟨(.split 11 (.split 49 (.stop 64 4737 25859 13189) (.split 9 (.stop 62144 897 2 835) (.stop 1024 1281 2499 12488))) (.stop 512 1 1858 1092)),
(.split 14 (.stop 64 321 326 64) (.split 47 (.stop 64 897 7556 12233) (.stop 1856 385 141061 653127))),
(.split 1 (.split 41 (.stop 0 65 1410 2435) (.stop 896 7553 31042 110531)) (.stop 0 641 6210 6212)),
(.split 5 (.split 39 (.stop 192 897 12930 21891) (.stop 0 769 963 20676)) (.stop 0 641 6210 6212)),
(.split 31 (.stop 0 1537 1154 2308) (.stop 320 1025 84611 112836)),
(.split 8 (.stop 0 321 386 132) (.stop 384 897 4419 9796)),
(.split 27 (.stop 0 449 898 387) (.stop 128 769 10306 1092)),
(.split 2 (.stop 0 321 386 132) (.stop 384 897 4419 9796))⟩
set_option maxHeartbeats 2000000 in
theorem ban119 : Guard atlas (2^Runs.index 22 3 23) := guard_of_cover (C:=cv119) (by decide) (by decide) (by decide +kernel)
def cv120 : Cover := ⟨(.split 11 (.split 0 (.stop 0 579 325 0) (.split 12 (.stop 0 67 327 0) (.stop 256 1665 1091 2372))) (.stop 512 1 1858 1092)),
(.split 14 (.stop 64 321 326 64) (.split 26 (.stop 64 65 3 518) (.stop 0 581 1482 0))),
(.split 51 (.stop 0 2433 9090 1987) (.stop 33536 4033 2019970 8382469)),
(.split 41 (.stop 128 1 642 4739) (.stop 320 1 13762 5123)),
(.split 0 (.split 4 (.stop 256 1473 9347 4868) (.split 44 (.stop 384 1665 20103 16072) (.split 16 (.stop 17216 1 9220 89803) (.stop 3072 1985 10245 48328)))) (.stop 192 385 7106 1283)),
(.split 8 (.stop 0 321 386 132) (.stop 384 897 4419 9796)),
(.split 29 (.stop 0 897 1090 707) (.stop 384 2883 13765 28167)),
(.split 2 (.stop 0 321 386 132) (.stop 384 897 4419 9796))⟩
set_option maxHeartbeats 2000000 in
theorem ban120 : Guard atlas (2^Runs.index 22 3 8) := guard_of_cover (C:=cv120) (by decide) (by decide) (by decide +kernel)
def cv121 : Cover := ⟨(.split 39 (.split 5 (.split 0 (.stop 0 65 1604 0) (.stop 2944 12929 20546 34884)) (.stop 512 6657 962 18758)) (.stop 8960 1153 1602 1016006)),
(.split 14 (.stop 64 321 326 64) (.split 8 (.stop 704 129 642 3782) (.stop 4544 12993 3076 28165))),
(.split 1 (.split 51 (.stop 0 65 12930 9347) (.stop 2816 17665 1157698 4064196)) (.stop 0 641 6210 6212)),
(.split 26 (.stop 128 1537 258 707) (.stop 320 1 2819 1668)),
(.split 27 (.stop 0 513 834 195) (.stop 704 257 10306 516)),
(.split 12 (.stop 0 65 130 4) (.stop 512 1025 1091 4164)),
(.split 5 (.stop 0 321 386 132) (.stop 384 897 4419 9796)),
(.split 2 (.stop 0 321 386 132) (.stop 384 897 4419 9796))⟩
set_option maxHeartbeats 2000000 in
theorem ban121 : Guard atlas (2^Runs.index 23 3 20) := guard_of_cover (C:=cv121) (by decide) (by decide) (by decide +kernel)
def cv122 : Cover := ⟨(.split 11 (.split 19 (.stop 0 129 322 516) (.split 0 (.stop 0 583 329 0) (.stop 1088 13377 3716 901))) (.stop 512 1 1858 1092)),
(.split 14 (.stop 64 321 326 64) (.split 8 (.stop 704 129 642 3782) (.stop 4544 12993 3076 28165))),
(.split 1 (.split 41 (.stop 0 65 1410 2435) (.stop 896 7553 31042 110531)) (.stop 0 641 6210 6212)),
(.split 11 (.stop 128 385 258 707) (.split 24 (.stop 256 705 899 3972) (.split 0 (.stop 0 585 330 0) (.split 41 (.stop 6208 25857 20995 247241) (.stop 13376 3073 93250 20100))))),
(.split 36 (.stop 0 1537 1154 2308) (.stop 320 1025 84611 112836)),
(.split 12 (.stop 0 65 130 4) (.stop 512 1025 1091 4164)),
(.split 5 (.stop 0 321 386 132) (.stop 384 897 4419 9796)),
(.split 2 (.stop 0 321 386 132) (.stop 384 897 4419 9796))⟩
set_option maxHeartbeats 2000000 in
theorem ban122 : Guard atlas (2^Runs.index 23 3 23) := guard_of_cover (C:=cv122) (by decide) (by decide) (by decide +kernel)
def cv123 : Cover := ⟨(.split 37 (.split 0 (.stop 0 579 325 0) (.split 27 (.split 4 (.stop 9344 5313 194 43399) (.split 6 (.stop 12480 9601 8578 17607) (.stop 1 66 1741 1))) (.stop 4160 1153 2819 48325))) (.stop 3584 8705 225730 846659)),
(.split 29 (.stop 192 129 514 1478) (.split 7 (.stop 2240 321 1027 16649) (.stop 13760 39105 28162 3075))),
(.split 12 (.stop 0 129 2 3) (.stop 0 67 452 0)),
(.split 11 (.stop 128 193 450 131) (.stop 0 66 453 0)),
(.split 6 (.stop 0 321 386 132) (.stop 384 897 4419 9796)),
(.split 52 (.stop 0 14209 18562 3331) (.split 14 (.stop 911168 8193 13826 2322371) (.split 0 (.stop 5696 1 9220 9929) (.split 46 (.stop 25024 77697 628930 26119) (.stop 29696 12289 653123 8588109))))),
(.split 27 (.stop 0 1409 898 387) (.stop 2624 257 25859 9157)),
(.split 2 (.stop 0 321 386 132) (.stop 384 897 4419 9796))⟩
set_option maxHeartbeats 2000000 in
theorem ban123 : Guard atlas (2^Runs.index 24 3 21) := guard_of_cover (C:=cv123) (by decide) (by decide) (by decide +kernel)
def cv124 : Cover := ⟨(.split 31 (.split 8 (.stop 0 322 580 0) (.split 26 (.split 4 (.split 2 (.stop 320 1 386 2182) (.split 9 (.stop 384 450 8009 384) (.stop 3 69 1739 3))) (.stop 384 1153 10178 12484)) (.stop 4160 1153 2819 48328))) (.stop 128 8321 451523 959556)),
(.split 29 (.stop 192 897 514 709) (.split 1 (.stop 2240 129 642 11466) (.stop 13760 39105 3076 28165))),
(.split 12 (.stop 0 129 2 3) (.stop 0 67 452 0)),
(.split 11 (.stop 128 193 450 131) (.stop 0 66 453 0)),
(.split 6 (.stop 0 321 386 132) (.stop 384 897 4419 9796)),
(.split 26 (.stop 0 1409 898 387) (.stop 2624 257 25859 9157)),
(.split 51 (.stop 0 14209 18562 3331) (.split 14 (.stop 911168 8193 13826 2322371) (.split 8 (.stop 2240 3585 2 3785) (.split 47 (.stop 25024 77697 628930 26119) (.stop 29696 12289 653123 8588109))))),
(.split 2 (.stop 0 321 386 132) (.stop 384 897 4419 9796))⟩
set_option maxHeartbeats 2000000 in
theorem ban124 : Guard atlas (2^Runs.index 24 3 15) := guard_of_cover (C:=cv124) (by decide) (by decide) (by decide +kernel)
def cv125 : Cover := ⟨(.split 12 (.split 4 (.split 11 (.stop 0 65 963 0) (.stop 193 322 3398 193)) (.stop 2176 1409 450 12484)) (.stop 512 1 1091 1861)),
(.split 14 (.stop 192 321 1090 192) (.split 1 (.stop 128 129 194 1674) (.stop 0 641 3074 9352))),
(.split 27 (.stop 0 129 386 195) (.stop 896 1 10306 5700)),
(.split 7 (.split 54 (.stop 0 3009 13186 2435) (.stop 6272 2177 1451461 2370758)) (.stop 320 1025 3075 9348)),
(.split 6 (.stop 0 321 386 132) (.stop 384 897 4419 9796)),
(.split 51 (.stop 0 23489 18178 11907) (.stop 2816 16385 3120707 2298181)),
(.split 11 (.stop 0 65 130 4) (.stop 512 1025 1091 4164)),
(.split 2 (.stop 0 321 386 132) (.stop 384 897 4419 9796))⟩
set_option maxHeartbeats 2000000 in
theorem ban125 : Guard atlas (2^Runs.index 24 3 1) := guard_of_cover (C:=cv125) (by decide) (by decide) (by decide +kernel)
def cv126 : Cover := ⟨(.split 11 (.split 9 (.split 12 (.stop 0 65 966 0) (.stop 193 322 3397 193)) (.stop 448 898 2691 12484)) (.stop 512 1 1858 1092)),
(.split 14 (.stop 64 321 326 64) (.split 7 (.stop 704 129 1154 2246) (.stop 0 641 3077 9351))),
(.split 1 (.split 54 (.stop 0 3009 2434 13187) (.stop 2176 26755 8297797 6168902)) (.stop 0 641 6210 6212)),
(.split 26 (.stop 128 1537 258 707) (.stop 320 1 2819 1668)),
(.split 6 (.stop 0 321 386 132) (.stop 384 897 4419 9796)),
(.split 12 (.stop 0 65 130 4) (.stop 512 1025 1091 4164)),
(.split 52 (.stop 0 23489 18178 11907) (.stop 2816 16385 3120707 2298181)),
(.split 2 (.stop 0 321 386 132) (.stop 384 897 4419 9796))⟩
set_option maxHeartbeats 2000000 in
theorem ban126 : Guard atlas (2^Runs.index 24 3 2) := guard_of_cover (C:=cv126) (by decide) (by decide) (by decide +kernel)
def cv127 : Cover := ⟨(.split 12 (.split 24 (.stop 64 1281 130 1668) (.split 1 (.stop 0 582 328 0) (.stop 0 641 578 18761))) (.stop 512 1 1091 1861)),
(.split 41 (.stop 64 1 1604 902) (.stop 2816 193 48322 43142)),
(.split 8 (.split 9 (.stop 0 450 1092 0) (.split 34 (.stop 12480 67713 43138 1005255) (.stop 1920 36675 169285 1624841))) (.stop 320 1025 3075 9348)),
(.split 0 (.split 26 (.stop 128 129 578 67) (.stop 512 1025 3395 12612)) (.stop 0 641 6210 6212)),
(.split 12 (.stop 0 513 258 3) (.stop 0 579 452 0)),
(.split 3 (.stop 0 321 386 132) (.stop 384 897 4419 9796)),
(.split 5 (.stop 0 321 386 132) (.stop 384 897 4419 9796)),
(.split 41 (.stop 0 2241 642 387) (.stop 512 1025 37955 10308))⟩
set_option maxHeartbeats 2000000 in
theorem ban127 : Guard atlas (2^Runs.index 25 3 13) := guard_of_cover (C:=cv127) (by decide) (by decide) (by decide +kernel)
def cv128 : Cover := ⟨(.split 12 (.split 24 (.stop 64 1281 130 1668) (.split 1 (.stop 0 582 328 0) (.stop 0 641 578 18761))) (.stop 512 1 1091 1861)),
(.split 14 (.stop 192 321 1090 192) (.split 0 (.stop 704 321 1027 5511) (.stop 4544 12993 28162 3075))),
(.split 8 (.split 39 (.stop 192 897 21890 12931) (.stop 896 1 834 20676)) (.stop 320 1025 3075 9348)),
(.split 0 (.split 39 (.split 42 (.stop 896 449 56963 33924) (.stop 320 1025 514 12037)) (.stop 6272 18625 253956 2124806)) (.stop 0 641 6210 6212)),
(.split 12 (.stop 0 513 258 3) (.stop 0 579 452 0)),
(.split 3 (.stop 0 321 386 132) (.stop 384 897 4419 9796)),
(.split 5 (.stop 0 321 386 132) (.stop 384 897 4419 9796)),
(.split 51 (.stop 0 23105 13698 3332) (.stop 896 7553 1524035 2298180))⟩
set_option maxHeartbeats 2000000 in
theorem ban128 : Guard atlas (2^Runs.index 25 3 16) := guard_of_cover (C:=cv128) (by decide) (by decide) (by decide +kernel)
def cv129 : Cover := ⟨(.split 11 (.split 19 (.stop 0 129 322 516) (.split 3 (.stop 42944 3201 8451 34887) (.stop 384 5697 3973 165704))) (.stop 512 1 1858 1092)),
(.split 14 (.stop 64 321 326 64) (.split 8 (.stop 704 129 642 3782) (.stop 4544 12993 3076 28165))),
(.split 8 (.split 39 (.split 41 (.stop 896 449 33923 56964) (.stop 320 1025 514 12036)) (.stop 49664 257 1016004 2193349)) (.stop 320 1025 3075 9348)),
(.split 0 (.split 39 (.stop 192 897 12930 21891) (.stop 0 769 963 20676)) (.stop 0 641 6210 6212)),
(.split 52 (.stop 0 23105 13698 3332) (.stop 896 7553 1524035 2298180)),
(.split 3 (.stop 0 321 386 132) (.stop 384 897 4419 9796)),
(.split 5 (.stop 0 321 386 132) (.stop 384 897 4419 9796)),
(.split 11 (.stop 0 513 258 3) (.stop 0 579 452 0))⟩
set_option maxHeartbeats 2000000 in
theorem ban129 : Guard atlas (2^Runs.index 25 3 23) := guard_of_cover (C:=cv129) (by decide) (by decide) (by decide +kernel)
def cv130 : Cover := ⟨(.split 11 (.split 19 (.stop 0 129 322 516) (.split 3 (.stop 42944 3201 8451 34887) (.stop 384 5697 3973 165704))) (.stop 512 1 1858 1092)),
(.split 42 (.stop 192 3329 130 1733) (.stop 2816 193 48325 43143)),
(.split 8 (.split 27 (.stop 128 129 66 579) (.stop 512 1025 12611 3396)) (.stop 320 1025 3075 9348)),
(.split 0 (.split 4 (.stop 0 451 1093 0) (.split 39 (.stop 25024 30849 80002 456902) (.stop 14336 1921 84614 624906))) (.stop 0 641 6210 6212)),
(.split 42 (.stop 0 2241 642 387) (.stop 512 1025 37955 10308)),
(.split 3 (.stop 0 321 386 132) (.stop 384 897 4419 9796)),
(.split 5 (.stop 0 321 386 132) (.stop 384 897 4419 9796)),
(.split 11 (.stop 0 513 258 3) (.stop 0 579 452 0))⟩
set_option maxHeartbeats 2000000 in
theorem ban130 : Guard atlas (2^Runs.index 25 3 26) := guard_of_cover (C:=cv130) (by decide) (by decide) (by decide +kernel)
def cv131 : Cover := ⟨(.split 34 (.split 3 (.split 8 (.stop 0 65 1605 0) (.stop 64 1729 2178 5765)) (.stop 512 6657 962 18755)) (.stop 1152 385 10179 1016005)),
(.split 14 (.stop 192 321 1090 192) (.split 0 (.stop 704 321 1027 5511) (.stop 4544 12993 28162 3075))),
(.split 27 (.stop 0 129 386 195) (.stop 896 1 10306 5700)),
(.split 0 (.split 42 (.stop 704 4353 9474 32259) (.stop 34880 2561 82882 748163)) (.stop 0 641 6210 6212)),
(.split 6 (.stop 0 321 386 132) (.stop 384 897 4419 9796)),
(.split 3 (.stop 0 321 386 132) (.stop 384 897 4419 9796)),
(.split 11 (.stop 0 65 130 4) (.stop 512 1025 1091 4164)),
(.split 26 (.stop 0 513 834 195) (.stop 704 257 10306 516))⟩
set_option maxHeartbeats 2000000 in
theorem ban131 : Guard atlas (2^Runs.index 26 3 10) := guard_of_cover (C:=cv131) (by decide) (by decide) (by decide +kernel)
def cv132 : Cover := ⟨(.split 12 (.split 24 (.stop 64 1281 130 1668) (.split 1 (.stop 0 582 328 0) (.stop 0 641 578 18761))) (.stop 512 1 1091 1861)),
(.split 14 (.stop 192 321 1090 192) (.split 0 (.stop 704 321 1027 5511) (.stop 4544 12993 28162 3075))),
(.split 12 (.stop 0 129 2 195) (.split 19 (.stop 256 705 3971 900) (.split 8 (.stop 0 329 586 0) (.split 42 (.stop 6208 25857 20998 247242) (.stop 13376 3073 93250 20103))))),
(.split 0 (.split 49 (.split 42 (.stop 896 65 46595 39684) (.stop 128 641 66 20677)) (.stop 128 1985 770 93252)) (.stop 0 641 6210 6212)),
(.split 6 (.stop 0 321 386 132) (.stop 384 897 4419 9796)),
(.split 3 (.stop 0 321 386 132) (.stop 384 897 4419 9796)),
(.split 11 (.stop 0 65 130 4) (.stop 512 1025 1091 4164)),
(.split 37 (.stop 0 1537 1154 2308) (.stop 320 1025 84611 112836))⟩
set_option maxHeartbeats 2000000 in
theorem ban132 : Guard atlas (2^Runs.index 26 3 16) := guard_of_cover (C:=cv132) (by decide) (by decide) (by decide +kernel)
def cv133 : Cover := ⟨(.split 42 (.split 0 (.split 4 (.stop 5376 321 834 29059) (.split 6 (.stop 7104 3073 7043 88648) (.stop 384 7041 5314 47435))) (.stop 1280 21761 7106 129862)) (.stop 3200 641 3394 134724)),
(.split 44 (.stop 192 2433 1282 3011) (.split 3 (.stop 17216 20097 2562 646214) (.stop 1664 6401 3074 59529))),
(.split 12 (.stop 0 129 2 3) (.stop 0 67 452 0)),
(.split 11 (.stop 128 193 450 131) (.stop 0 66 453 0)),
(.split 6 (.stop 0 321 386 132) (.stop 384 897 4419 9796)),
(.split 46 (.stop 0 21697 11650 6787) (.stop 20864 91777 18506819 8733253)),
(.split 0 (.stop 0 321 386 132) (.stop 384 897 4419 9796)),
(.split 21 (.stop 0 1025 1410 260) (.stop 2816 5761 56386 99396))⟩
set_option maxHeartbeats 2000000 in
theorem ban133 : Guard atlas (2^Runs.index 27 3 9) := guard_of_cover (C:=cv133) (by decide) (by decide) (by decide +kernel)
def cv134 : Cover := ⟨(.split 12 (.split 26 (.stop 64 257 130 1668) (.split 4 (.stop 5120 1857 66 16644) (.stop 1408 1025 2370 12486))) (.stop 512 1 1091 1861)),
(.split 14 (.stop 192 321 1090 192) (.split 37 (.stop 192 2561 1026 3781) (.stop 512 4417 87300 338632))),
(.split 27 (.stop 0 129 386 195) (.stop 896 1 10306 5700)),
(.split 7 (.split 9 (.stop 0 450 1092 0) (.split 24 (.stop 0 1096 1865 0) (.split 32 (.stop 2688 3265 141066 119563) (.stop 0 581 10700 0)))) (.stop 320 1025 3075 9348)),
(.split 6 (.stop 0 321 386 132) (.stop 384 897 4419 9796)),
(.split 24 (.split 4 (.stop 256 449 9347 4868) (.split 41 (.stop 448 385 130 13510) (.split 47 (.stop 384 14273 258 419849) (.stop 3648 2049 19650 108804)))) (.stop 896 897 450 37575)),
(.split 0 (.stop 0 321 386 132) (.stop 384 897 4419 9796)),
(.split 26 (.stop 0 513 834 195) (.stop 704 257 10306 516))⟩
set_option maxHeartbeats 2000000 in
theorem ban134 : Guard atlas (2^Runs.index 27 3 1) := guard_of_cover (C:=cv134) (by decide) (by decide) (by decide +kernel)
def cv135 : Cover := ⟨(.split 12 (.split 4 (.split 0 (.stop 320 1 834 2179) (.split 8 (.stop 0 325 583 0) (.stop 1088 2177 643 3076))) (.stop 1408 1025 2370 12484)) (.stop 512 1 1091 1861)),
(.split 14 (.stop 192 321 1090 192) (.split 27 (.stop 64 385 259 2247) (.stop 0 578 1483 0))),
(.split 42 (.stop 128 641 2 4740) (.stop 320 1 5122 13763)),
(.split 52 (.stop 128 29441 5378 6083) (.stop 33536 4033 2019971 8382468)),
(.split 6 (.stop 0 321 386 132) (.stop 384 897 4419 9796)),
(.split 29 (.stop 0 897 1090 707) (.stop 512 385 6853 8007)),
(.split 0 (.stop 0 321 386 132) (.stop 384 897 4419 9796)),
(.split 8 (.split 9 (.stop 256 1473 9347 4868) (.split 44 (.stop 0 129 135 1864) (.split 22 (.stop 6848 3585 2 34507) (.stop 3072 1985 10242 48327)))) (.stop 192 385 7106 1283))⟩
set_option maxHeartbeats 2000000 in
theorem ban135 : Guard atlas (2^Runs.index 27 3 4) := guard_of_cover (C:=cv135) (by decide) (by decide) (by decide +kernel)
def cv136 : Cover := ⟨(.split 12 (.split 54 (.stop 64 4737 13186 25860) (.split 4 (.stop 62144 1 770 964) (.stop 1408 1025 2370 12488))) (.stop 512 1 1091 1861)),
(.split 14 (.stop 192 321 1090 192) (.split 46 (.stop 192 1 1538 28357) (.stop 320 1025 84610 338635))),
(.split 3 (.split 34 (.stop 192 897 21890 12931) (.stop 896 1 834 20676)) (.stop 320 1025 3075 9348)),
(.split 7 (.split 42 (.stop 0 65 2434 1411) (.stop 896 7553 31042 110532)) (.stop 320 1025 3075 9348)),
(.split 6 (.stop 0 321 386 132) (.stop 384 897 4419 9796)),
(.split 26 (.stop 0 449 898 387) (.stop 128 769 10306 1092)),
(.split 0 (.stop 0 321 386 132) (.stop 384 897 4419 9796)),
(.split 37 (.stop 0 1537 1154 2308) (.stop 320 1025 84611 112836))⟩
set_option maxHeartbeats 2000000 in
theorem ban136 : Guard atlas (2^Runs.index 27 3 16) := guard_of_cover (C:=cv136) (by decide) (by decide) (by decide +kernel)
def cv137 : Cover := ⟨(.split 39 (.split 0 (.split 27 (.stop 128 193 899 3140) (.stop 13568 769 27586 74820)) (.stop 512 6657 962 18758)) (.stop 8960 1153 1602 1016006)),
(.split 14 (.stop 64 321 326 64) (.split 3 (.stop 704 129 642 3782) (.stop 4544 12993 3076 28165))),
(.split 3 (.split 54 (.stop 0 3009 10626 4995) (.stop 2176 26755 8297797 6168902)) (.stop 320 1025 3075 9348)),
(.split 26 (.stop 128 1537 258 707) (.stop 320 1 2819 1668)),
(.split 6 (.stop 0 321 386 132) (.stop 384 897 4419 9796)),
(.split 12 (.stop 0 65 130 4) (.stop 512 1025 1091 4164)),
(.split 0 (.stop 0 321 386 132) (.stop 384 897 4419 9796)),
(.split 11 (.stop 0 513 258 3) (.stop 0 579 452 0))⟩
set_option maxHeartbeats 2000000 in
theorem ban137 : Guard atlas (2^Runs.index 27 3 2) := guard_of_cover (C:=cv137) (by decide) (by decide) (by decide +kernel)
def cv138 : Cover := ⟨(.split 57 (.stop 0 577 2 4803) (.split 12 (.stop 44864 129 1154 165830) (.split 2 (.split 8 (.stop 0 967 328 0) (.split 49 (.stop 7680 1207809 2709443 115975) (.stop 4480 402307 11964612 2878790))) (.stop 512 129 1603 3399)))),
(.split 14 (.stop 64 321 326 64) (.split 56 (.stop 192 1 2562 16070) (.stop 2816 6529 46595 164101))),
(.split 51 (.stop 0 9921 66 9091) (.stop 896 7553 1274051 524100)),
(.split 11 (.stop 128 385 258 707) (.split 19 (.split 17 (.stop 64 65 2 515) (.stop 896 385 4420 29509)) (.stop 128 1346 9350 37575))),
(.split 1 (.stop 0 513 834 451) (.stop 1 1218 69 1)),
(.split 5 (.stop 0 513 386 132) (.stop 320 1 1283 3524)),
(.split 3 (.stop 0 513 770 515) (.stop 448 2177 2179 16069)),
(.split 6 (.stop 0 513 770 515) (.stop 448 2177 2179 16069))⟩
set_option maxHeartbeats 2000000 in
theorem ban138 : Guard atlas (2^Runs.index 2 4 41) := guard_of_cover (C:=cv138) (by decide) (by decide) (by decide +kernel)
def cv139 : Cover := ⟨(.split 31 (.stop 0 1 2627 2948) (.split 26 (.stop 59968 3073 2 362819) (.split 56 (.stop 256 193 1602 5125) (.stop 23936 6529 18373 1399623)))),
(.split 29 (.stop 192 129 514 1478) (.split 7 (.stop 2240 321 1027 16649) (.stop 13760 39105 28162 3075))),
(.split 12 (.stop 0 129 2 3) (.stop 0 67 452 0)),
(.split 11 (.stop 128 193 450 131) (.stop 0 66 453 0)),
(.split 1 (.stop 0 513 834 451) (.stop 1 1218 69 1)),
(.split 56 (.stop 0 10561 5506 1028) (.stop 32384 6785 4261187 3099972)),
(.split 3 (.stop 0 513 770 515) (.stop 448 2177 2179 16069)),
(.split 21 (.stop 0 1025 1410 260) (.stop 2816 5761 56386 99396))⟩
set_option maxHeartbeats 2000000 in
theorem ban139 : Guard atlas (2^Runs.index 6 4 21) := guard_of_cover (C:=cv139) (by decide) (by decide) (by decide +kernel)
def cv140 : Cover := ⟨(.split 56 (.stop 0 1 4738 644) (.split 11 (.stop 44864 129 1154 165827) (.split 6 (.split 0 (.stop 0 327 968 0) (.split 54 (.stop 7680 1207809 2709443 115975) (.stop 262016 4481 7817412 1693382))) (.stop 1088 129 2179 3974)))),
(.split 14 (.stop 192 321 1090 192) (.split 57 (.stop 192 65 2691 16647) (.stop 2816 6529 164098 46596))),
(.split 12 (.stop 0 129 2 195) (.split 19 (.split 16 (.stop 64 65 2 515) (.stop 896 385 4420 29510)) (.stop 1088 386 42950 44295))),
(.split 47 (.stop 128 9473 20738 27395) (.stop 128 8449 1911106 943428)),
(.split 2 (.stop 0 513 770 515) (.stop 448 2177 2179 16069)),
(.split 5 (.stop 0 513 770 515) (.stop 448 2177 2179 16069)),
(.split 0 (.stop 0 513 834 451) (.stop 1 1218 69 1)),
(.split 6 (.stop 0 513 386 132) (.stop 320 1 1283 3524))⟩
set_option maxHeartbeats 2000000 in
theorem ban140 : Guard atlas (2^Runs.index 7 4 79) := guard_of_cover (C:=cv140) (by decide) (by decide) (by decide +kernel)
def cv141 : Cover := ⟨(.split 41 (.stop 0 1025 1218 451) (.split 62 (.split 2 (.stop 351872 1409 4802 2614983) (.split 9 (.stop 97664 897 2243 23685) (.stop 6656 2689 8258 12485))) (.stop 5312 1153 23938 3779078))),
(.split 29 (.stop 192 129 514 1478) (.split 57 (.stop 192 1025 258 451) (.stop 6464 2369 28164 637578))),
(.split 12 (.stop 0 129 2 3) (.stop 0 67 452 0)),
(.split 11 (.stop 128 193 450 131) (.stop 0 66 453 0)),
(.split 2 (.stop 0 513 770 515) (.stop 448 2177 2179 16069)),
(.split 52 (.stop 0 2305 3586 9475) (.stop 19328 40769 6858371 7451077)),
(.split 0 (.stop 0 513 834 451) (.stop 1 1218 69 1)),
(.split 7 (.stop 0 321 386 132) (.stop 384 897 4419 9796))⟩
set_option maxHeartbeats 2000000 in
theorem ban141 : Guard atlas (2^Runs.index 9 4 21) := guard_of_cover (C:=cv141) (by decide) (by decide) (by decide +kernel)
def cv142 : Cover := ⟨(.split 39 (.split 12 (.stop 896 65 3397 896) (.stop 512 1 1092 1862)) (.stop 768 15363 733764 1016006)),
(.split 41 (.stop 64 1 1604 902) (.stop 2816 193 48322 43142)),
(.split 12 (.stop 0 129 2 195) (.split 0 (.split 31 (.split 61 (.stop 98560 867713 274690 3873347) (.stop 2624 1 559811 350725)) (.stop 320 1025 37572 84614)) (.stop 320 1 1284 3525))),
(.split 4 (.split 2 (.stop 128 193 1282 387) (.stop 896 385 4419 9796)) (.stop 3 837 1735 3)),
(.split 2 (.stop 0 513 770 515) (.stop 448 2177 2179 16069)),
(.split 8 (.stop 0 321 386 132) (.stop 384 897 4419 9796)),
(.split 0 (.stop 0 513 834 451) (.stop 1 1218 69 1)),
(.split 41 (.stop 0 2241 642 387) (.stop 512 1025 37955 10308))⟩
set_option maxHeartbeats 2000000 in
theorem ban142 : Guard atlas (2^Runs.index 10 4 67) := guard_of_cover (C:=cv142) (by decide) (by decide) (by decide +kernel)
def cv143 : Cover := ⟨(.split 39 (.split 12 (.stop 896 65 3397 896) (.stop 512 1 1092 1862)) (.stop 768 15363 733764 1016006)),
(.split 66 (.stop 0 1025 12610 12292) (.stop 38144 238337 100082242 38102340)),
(.split 69 (.stop 0 8577 20098 27011) (.stop 7488 20354 33027 27433668)),
(.split 4 (.split 2 (.stop 128 193 1282 387) (.stop 896 385 4419 9796)) (.stop 3 837 1735 3)),
(.split 2 (.stop 0 513 770 515) (.stop 448 2177 2179 16069)),
(.split 8 (.stop 0 321 386 132) (.stop 384 897 4419 9796)),
(.split 0 (.stop 0 513 834 451) (.stop 1 1218 69 1)),
(.split 59 (.stop 0 8577 11650 5507) (.stop 4864 28291 1358148 1606983))⟩
set_option maxHeartbeats 2000000 in
theorem ban143 : Guard atlas (2^Runs.index 10 4 76) := guard_of_cover (C:=cv143) (by decide) (by decide) (by decide +kernel)
def cv144 : Cover := ⟨(.split 31 (.split 61 (.split 5 (.stop 0 580 326 0) (.stop 3200 135553 2882 689860)) (.stop 2048 22273 302914 4572227)) (.stop 128 8321 451523 959556)),
(.split 29 (.stop 192 897 514 709) (.split 6 (.stop 2240 129 642 11466) (.stop 13760 39105 3076 28165))),
(.split 12 (.stop 0 129 2 3) (.stop 0 67 452 0)),
(.split 11 (.stop 128 193 450 131) (.stop 0 66 453 0)),
(.split 22 (.stop 0 1025 1410 260) (.stop 2816 5761 56386 99396)),
(.split 0 (.stop 0 513 770 515) (.stop 448 2177 2179 16069)),
(.split 56 (.stop 0 385 3010 5059) (.stop 128 2177 611650 497603)),
(.split 1 (.stop 0 513 386 132) (.stop 320 1 1283 3524))⟩
set_option maxHeartbeats 2000000 in
theorem ban144 : Guard atlas (2^Runs.index 14 4 15) := guard_of_cover (C:=cv144) (by decide) (by decide) (by decide +kernel)
def cv145 : Cover := ⟨(.split 34 (.split 11 (.stop 896 65 3394 896) (.stop 512 1 1859 1093)) (.stop 5120 769 435397 209607)),
(.split 67 (.stop 0 11201 1026 13699) (.stop 38144 238337 38102339 100082245)),
(.split 4 (.split 1 (.stop 128 193 386 1283) (.stop 896 385 9795 4420)) (.stop 0 836 1734 0)),
(.split 69 (.stop 0 20097 8578 27012) (.stop 25472 27905 7490 27433669)),
(.split 59 (.stop 0 8577 11650 5507) (.stop 5120 4865 974532 165831)),
(.split 0 (.stop 0 513 386 132) (.stop 320 1 1283 3524)),
(.split 5 (.stop 0 321 386 132) (.stop 384 897 4419 9796)),
(.split 1 (.stop 0 513 770 515) (.stop 448 2177 2179 16069))⟩
set_option maxHeartbeats 2000000 in
theorem ban145 : Guard atlas (2^Runs.index 20 4 44) := guard_of_cover (C:=cv145) (by decide) (by decide) (by decide +kernel)
def cv146 : Cover := ⟨(.split 34 (.split 11 (.stop 896 65 3394 896) (.stop 512 1 1859 1093)) (.stop 5120 769 435397 209607)),
(.split 42 (.stop 192 3329 130 1733) (.stop 2816 193 48325 43143)),
(.split 4 (.split 1 (.stop 128 193 386 1283) (.stop 896 385 9795 4420)) (.stop 0 836 1734 0)),
(.split 11 (.stop 128 385 258 707) (.split 2 (.split 3 (.split 32 (.stop 192 1857 258 21896) (.split 67 (.stop 576 4225 1410 10308) (.stop 5312 65 668676 150277))) (.stop 1280 257 1090 12485)) (.stop 320 577 6213 320))),
(.split 42 (.stop 0 2241 642 387) (.stop 512 1025 37955 10308)),
(.split 0 (.stop 0 513 386 132) (.stop 320 1 1283 3524)),
(.split 5 (.stop 0 321 386 132) (.stop 384 897 4419 9796)),
(.split 1 (.stop 0 513 770 515) (.stop 448 2177 2179 16069))⟩
set_option maxHeartbeats 2000000 in
theorem ban146 : Guard atlas (2^Runs.index 20 4 53) := guard_of_cover (C:=cv146) (by decide) (by decide) (by decide +kernel)
def cv147 : Cover := ⟨(.split 42 (.stop 0 449 707 1540) (.split 61 (.split 1 (.stop 351872 1409 4802 2614980) (.split 9 (.stop 97664 897 2243 23685) (.stop 2688 5505 9411 12485))) (.stop 5312 1153 23938 3779077))),
(.split 29 (.stop 192 897 514 709) (.split 56 (.stop 192 257 130 1348) (.stop 6464 2369 28163 637579))),
(.split 12 (.stop 0 129 2 3) (.stop 0 67 452 0)),
(.split 11 (.stop 128 193 450 131) (.stop 0 66 453 0)),
(.split 6 (.stop 0 321 386 132) (.stop 384 897 4419 9796)),
(.split 0 (.stop 0 513 386 132) (.stop 320 1 1283 3524)),
(.split 46 (.stop 0 2305 3586 9475) (.stop 19328 40769 6858371 7451077)),
(.split 1 (.stop 0 513 770 515) (.stop 448 2177 2179 16069))⟩
set_option maxHeartbeats 2000000 in
theorem ban147 : Guard atlas (2^Runs.index 21 4 15) := guard_of_cover (C:=cv147) (by decide) (by decide) (by decide +kernel)
def cv148 : Cover := ⟨(.split 0 (.stop 0 578 324 0) (.split 52 (.split 4 (.stop 146432 5313 7874 1347078) (.stop 138112 9345 8900 2073290)) (.stop 33536 195841 5031875 11539524))),
(.split 51 (.stop 192 11521 33538 23878) (.split 5 (.stop 2298176 23553 34818 10837957) (.split 67 (.stop 790208 21985281 719108 195277769) (.stop 6272 47681 3640835 3725510)))),
(.split 12 (.stop 0 129 2 3) (.stop 0 67 452 0)),
(.split 11 (.stop 128 193 450 131) (.stop 0 66 453 0)),
(.split 22 (.stop 0 1025 1410 260) (.stop 2816 5761 56386 99396)),
(.split 8 (.stop 0 321 386 132) (.stop 384 897 4419 9796)),
(.split 52 (.stop 0 24833 24514 15555) (.stop 5312 61441 10015427 10874245)),
(.split 2 (.stop 0 321 386 132) (.stop 384 897 4419 9796))⟩
set_option maxHeartbeats 2000000 in
theorem ban148 : Guard atlas (2^Runs.index 22 4 0) := guard_of_cover (C:=cv148) (by decide) (by decide) (by decide +kernel)
def cv149 : Cover := ⟨(.split 2 (.stop 0 322 580 0) (.split 54 (.stop 256 1473 6082 9347) (.split 69 (.split 4 (.stop 917504 10177 706 8382472) (.stop 640 322 1347 8)) (.stop 256 257 451 2245)))),
(.split 52 (.stop 0 6017 5826 5251) (.split 3 (.stop 2298176 23553 34818 10837956) (.split 61 (.stop 790208 21985281 719108 195277770) (.stop 69632 769729 50041091 100590279)))),
(.split 12 (.stop 0 129 2 3) (.stop 0 67 452 0)),
(.split 11 (.stop 128 193 450 131) (.stop 0 66 453 0)),
(.split 6 (.stop 0 321 386 132) (.stop 384 897 4419 9796)),
(.split 51 (.stop 0 24833 24514 15555) (.stop 5312 61441 10015427 10874245)),
(.split 0 (.stop 0 321 386 132) (.stop 384 897 4419 9796)),
(.split 21 (.stop 0 1025 1410 260) (.stop 2816 5761 56386 99396))⟩
set_option maxHeartbeats 2000000 in
theorem ban149 : Guard atlas (2^Runs.index 27 4 0) := guard_of_cover (C:=cv149) (by decide) (by decide) (by decide +kernel)
def cv150 : Cover := ⟨(.split 31 (.split 26 (.stop 1984 257 2818 6851) (.split 8 (.stop 27584 3969 16770 180807) (.split 41 (.stop 512 449 1604 32135) (.stop 1280 17857 46595 26821)))) (.stop 128 1153 102466 27588)),
(.split 29 (.stop 192 129 514 1478) (.split 71 (.stop 192 4609 1794 55241) (.stop 128 7937 43138 202116))),
(.split 12 (.stop 0 129 2 3) (.stop 0 67 452 0)),
(.split 11 (.stop 128 193 450 131) (.stop 0 66 453 0)),
(.split 1 (.stop 0 513 834 451) (.stop 1 1218 69 1)),
(.split 8 (.stop 0 321 386 132) (.stop 384 897 4419 9796)),
(.split 3 (.stop 0 513 770 515) (.stop 448 2177 2179 16069)),
(.split 31 (.stop 0 9153 3842 259) (.stop 128 2177 228419 206916))⟩
set_option maxHeartbeats 2000000 in
theorem ban150 : Guard atlas (2^Runs.index 4 5 48) := guard_of_cover (C:=cv150) (by decide) (by decide) (by decide +kernel)
def cv151 : Cover := ⟨(.split 31 (.stop 0 1 2627 2948) (.split 26 (.stop 59968 3073 2 362819) (.split 37 (.split 6 (.stop 5696 705 1282 3075) (.stop 513 836 16074 513)) (.stop 4608 19969 50114 1524039)))),
(.split 29 (.stop 192 129 514 1478) (.split 7 (.stop 2240 321 1027 16649) (.stop 13760 39105 28162 3075))),
(.split 12 (.stop 0 129 2 3) (.stop 0 67 452 0)),
(.split 11 (.stop 128 193 450 131) (.stop 0 66 453 0)),
(.split 1 (.stop 0 513 834 451) (.stop 1 1218 69 1)),
(.split 81 (.stop 0 297089 169090 53763) (.stop 67136 364289 674412419 86655684)),
(.split 3 (.stop 0 513 770 515) (.stop 448 2177 2179 16069)),
(.split 21 (.stop 0 1025 1410 260) (.stop 2816 5761 56386 99396))⟩
set_option maxHeartbeats 2000000 in
theorem ban151 : Guard atlas (2^Runs.index 6 5 48) := guard_of_cover (C:=cv151) (by decide) (by decide) (by decide +kernel)
def cv152 : Cover := ⟨(.split 42 (.split 34 (.stop 0 129 1090 1667) (.split 24 (.split 2 (.stop 31424 16513 1858 310408) (.split 8 (.stop 0 970 331 0) (.split 19 (.stop 1856 10306 839 1856) (.split 71 (.stop 8000 1281 17412 17099) (.stop 240512 10241 4888450 8817926))))) (.stop 256 129 579 199))) (.stop 3200 641 3394 134724)),
(.split 44 (.stop 192 2433 1282 3011) (.split 5 (.stop 3392 3969 2 100166) (.stop 7424 1409 3074 102537))),
(.split 12 (.stop 0 129 2 3) (.stop 0 67 452 0)),
(.split 11 (.stop 128 193 450 131) (.stop 0 66 453 0)),
(.split 2 (.stop 0 513 770 515) (.stop 448 2177 2179 16069)),
(.split 5 (.stop 0 513 386 132) (.stop 320 1 1283 3524)),
(.split 0 (.stop 0 513 834 451) (.stop 1 1218 69 1)),
(.split 6 (.stop 0 513 770 515) (.stop 448 2177 2179 16069))⟩
set_option maxHeartbeats 2000000 in
theorem ban152 : Guard atlas (2^Runs.index 8 5 198) := guard_of_cover (C:=cv152) (by decide) (by decide) (by decide +kernel)
def cv153 : Cover := ⟨(.split 41 (.split 39 (.stop 1408 1473 10882 55235) (.split 19 (.split 6 (.stop 3200 129 67 9351) (.split 0 (.stop 0 330 971 0) (.split 24 (.stop 1856 10306 840 1856) (.split 72 (.stop 10688 21441 3970 21772) (.stop 240512 10241 4888453 8817926))))) (.stop 256 257 450 196))) (.stop 3200 641 134723 3397)),
(.split 44 (.stop 192 1281 1666 3780) (.split 3 (.stop 29312 257 31172 758535) (.stop 7424 1409 3077 102534))),
(.split 12 (.stop 0 129 2 3) (.stop 0 67 452 0)),
(.split 11 (.stop 128 193 450 131) (.stop 0 66 453 0)),
(.split 2 (.stop 0 513 770 515) (.stop 448 2177 2179 16069)),
(.split 5 (.stop 0 513 386 132) (.stop 320 1 1283 3524)),
(.split 0 (.stop 0 513 834 451) (.stop 1 1218 69 1)),
(.split 6 (.stop 0 513 770 515) (.stop 448 2177 2179 16069))⟩
set_option maxHeartbeats 2000000 in
theorem ban153 : Guard atlas (2^Runs.index 8 5 153) := guard_of_cover (C:=cv153) (by decide) (by decide) (by decide +kernel)
def cv154 : Cover := ⟨(.split 61 (.stop 0 11137 578 29571) (.split 8 (.stop 48734720 85569 442562 74862084) (.split 6 (.stop 0 581 327 0) (.split 1 (.stop 10240 65 5314 38920) (.stop 320 577 837 320))))),
(.split 51 (.stop 192 11521 33538 23878) (.split 81 (.stop 72640 41665 89816195 62067972) (.split 5 (.stop 900740672 828801 2124162 5608673226) (.stop 357632 1019457 6211 51461)))),
(.split 12 (.stop 0 129 2 3) (.stop 0 67 452 0)),
(.split 11 (.stop 128 193 450 131) (.stop 0 66 453 0)),
(.split 2 (.stop 0 513 770 515) (.stop 448 2177 2179 16069)),
(.split 8 (.stop 0 321 386 132) (.stop 384 897 4419 9796)),
(.split 0 (.stop 0 513 834 451) (.stop 1 1218 69 1)),
(.split 24 (.stop 0 2241 2434 1667) (.stop 384 2691 45637 56391))⟩
set_option maxHeartbeats 2000000 in
theorem ban154 : Guard atlas (2^Runs.index 10 5 0) := guard_of_cover (C:=cv154) (by decide) (by decide) (by decide +kernel)
def cv155 : Cover := ⟨(.split 64 (.split 12 (.split 24 (.stop 3584 21057 2 25859) (.split 6 (.stop 0 583 329 0) (.stop 0 641 578 18762))) (.stop 118400 25473 578 269508)) (.stop 4736 21761 21314 27433671)),
(.split 64 (.stop 0 5505 14339 8774) (.stop 11328 24578 130179 82301125)),
(.split 12 (.stop 0 129 2 195) (.split 0 (.split 52 (.stop 4032 25857 119106 385670) (.split 82 (.stop 448 769 66 181381) (.stop 25664 257 211331 5038788))) (.stop 320 1 1284 3525))),
(.split 4 (.split 2 (.stop 128 193 1282 387) (.stop 896 385 4419 9796)) (.stop 3 837 1735 3)),
(.split 2 (.stop 0 513 770 515) (.stop 448 2177 2179 16069)),
(.split 8 (.stop 0 321 386 132) (.stop 384 897 4419 9796)),
(.split 0 (.stop 0 513 834 451) (.stop 1 1218 69 1)),
(.split 41 (.stop 0 2241 1794 1539) (.stop 320 1 15490 18947))⟩
set_option maxHeartbeats 2000000 in
theorem ban155 : Guard atlas (2^Runs.index 10 5 196) := guard_of_cover (C:=cv155) (by decide) (by decide) (by decide +kernel)
def cv156 : Cover := ⟨(.split 12 (.split 52 (.split 66 (.stop 2560 2369 48898 2006149) (.stop 4352 11521 76738 7371588)) (.stop 128 1153 64450 217670)) (.stop 512 1 1091 1861)),
(.split 14 (.stop 192 321 1090 192) (.split 71 (.stop 192 23425 258 77127) (.stop 1280 257 176194 466507))),
(.split 61 (.stop 0 17025 31746 16387) (.stop 228608 4865 75478978 132160837)),
(.split 4 (.split 2 (.stop 128 193 1282 387) (.stop 896 385 4419 9796)) (.stop 3 837 1735 3)),
(.split 2 (.stop 0 513 770 515) (.stop 448 2177 2179 16069)),
(.split 26 (.stop 0 449 898 387) (.stop 128 769 10306 1092)),
(.split 0 (.stop 0 513 834 451) (.stop 1 1218 69 1)),
(.split 54 (.stop 0 32769 25090 12803) (.stop 27008 1409 5709253 3048135))⟩
set_option maxHeartbeats 2000000 in
theorem ban156 : Guard atlas (2^Runs.index 11 5 25) := guard_of_cover (C:=cv156) (by decide) (by decide) (by decide +kernel)
def cv157 : Cover := ⟨(.split 31 (.split 84 (.split 7 (.stop 79424 1153 31426 761987) (.stop 192 10689 2 134788)) (.stop 127616 14785 3330 370355270)) (.stop 128 8321 451523 959556)),
(.split 29 (.stop 192 897 514 709) (.split 6 (.stop 2240 129 642 11466) (.stop 13760 39105 3076 28165))),
(.split 12 (.stop 0 129 2 3) (.stop 0 67 452 0)),
(.split 11 (.stop 128 193 450 131) (.stop 0 66 453 0)),
(.split 22 (.stop 0 1025 1410 260) (.stop 2816 5761 56386 99396)),
(.split 0 (.stop 0 513 770 515) (.stop 448 2177 2179 16069)),
(.split 82 (.stop 0 297089 169090 53763) (.stop 67136 364289 674412419 86655684)),
(.split 1 (.stop 0 513 386 132) (.stop 320 1 1283 3524))⟩
set_option maxHeartbeats 2000000 in
theorem ban157 : Guard atlas (2^Runs.index 14 5 69) := guard_of_cover (C:=cv157) (by decide) (by decide) (by decide +kernel)
def cv158 : Cover := ⟨(.split 32 (.split 27 (.stop 576 1 1090 2821) (.split 5 (.stop 27584 3969 16770 180804) (.split 42 (.stop 512 449 1604 32136) (.stop 1280 17857 46595 26821)))) (.stop 128 1153 27587 102469)),
(.split 29 (.stop 192 897 514 709) (.split 71 (.stop 0 193 131 9736) (.stop 1472 193 15492 29317))),
(.split 12 (.stop 0 129 2 3) (.stop 0 67 452 0)),
(.split 11 (.stop 128 193 450 131) (.stop 0 66 453 0)),
(.split 32 (.stop 0 9153 3842 259) (.stop 128 2177 228419 206916)),
(.split 0 (.stop 0 513 770 515) (.stop 448 2177 2179 16069)),
(.split 5 (.stop 0 321 386 132) (.stop 384 897 4419 9796)),
(.split 1 (.stop 0 513 386 132) (.stop 320 1 1283 3524))⟩
set_option maxHeartbeats 2000000 in
theorem ban158 : Guard atlas (2^Runs.index 16 5 69) := guard_of_cover (C:=cv158) (by decide) (by decide) (by decide +kernel)
def cv159 : Cover := ⟨(.split 11 (.split 46 (.split 62 (.stop 2560 2369 48898 2006148) (.stop 4352 11521 76738 7371591)) (.stop 128 1153 64450 217667)) (.stop 512 1 1858 1092)),
(.split 14 (.stop 64 321 326 64) (.split 72 (.stop 448 257 48196 157190) (.stop 1280 257 176197 466506))),
(.split 4 (.split 1 (.stop 128 193 386 1283) (.stop 896 385 9795 4420)) (.stop 0 836 1734 0)),
(.split 67 (.stop 128 111809 34754 49283) (.stop 228608 4865 75478979 132160836)),
(.split 49 (.stop 0 32769 25090 12803) (.stop 1408 59971 12253189 6096327)),
(.split 0 (.stop 0 513 386 132) (.stop 320 1 1283 3524)),
(.split 27 (.stop 0 449 898 387) (.stop 128 769 10306 1092)),
(.split 1 (.stop 0 513 770 515) (.stop 448 2177 2179 16069))⟩
set_option maxHeartbeats 2000000 in
theorem ban159 : Guard atlas (2^Runs.index 19 5 14) := guard_of_cover (C:=cv159) (by decide) (by decide) (by decide +kernel)
def cv160 : Cover := ⟨(.split 62 (.stop 0 577 28930 11780) (.split 5 (.stop 133467200 308481 1035266 149724227) (.split 7 (.stop 0 326 584 0) (.split 1 (.stop 832 129 4 4871) (.stop 320 3073 4867 3013))))),
(.split 52 (.stop 0 6017 5826 5251) (.split 82 (.stop 21312 46145 7428612 17067400) (.split 8 (.stop 900740672 828801 2124162 5608673225) (.stop 357632 1019457 6211 51461)))),
(.split 12 (.stop 0 129 2 3) (.stop 0 67 452 0)),
(.split 11 (.stop 128 193 450 131) (.stop 0 66 453 0)),
(.split 24 (.stop 0 2241 2434 1667) (.stop 3200 2177 53701 112839)),
(.split 0 (.stop 0 513 386 132) (.stop 320 1 1283 3524)),
(.split 5 (.stop 0 321 386 132) (.stop 384 897 4419 9796)),
(.split 1 (.stop 0 513 770 515) (.stop 448 2177 2179 16069))⟩
set_option maxHeartbeats 2000000 in
theorem ban160 : Guard atlas (2^Runs.index 20 5 0) := guard_of_cover (C:=cv160) (by decide) (by decide) (by decide +kernel)
def cv161 : Cover := ⟨(.split 69 (.split 11 (.split 19 (.stop 23168 58497 194 233221) (.split 7 (.stop 0 328 586 0) (.stop 0 641 581 18761))) (.stop 118400 25473 578 269509)) (.stop 21312 386 26115 27433668)),
(.split 69 (.stop 64 5505 45442 6469) (.stop 118784 35969 11330 82301126)),
(.split 4 (.split 1 (.stop 128 193 386 1283) (.stop 896 385 9795 4420)) (.stop 0 836 1734 0)),
(.split 11 (.stop 128 385 258 707) (.split 2 (.split 3 (.split 51 (.stop 192 9537 8450 109704) (.split 76 (.stop 448 769 66 181382) (.stop 25664 257 211331 5038788))) (.stop 1280 257 1090 12485)) (.stop 320 577 6213 320))),
(.split 41 (.stop 0 769 962 964) (.stop 128 449 20675 22404)),
(.split 0 (.stop 0 513 386 132) (.stop 320 1 1283 3524)),
(.split 5 (.stop 0 321 386 132) (.stop 384 897 4419 9796)),
(.split 1 (.stop 0 513 770 515) (.stop 448 2177 2179 16069))⟩
set_option maxHeartbeats 2000000 in
theorem ban161 : Guard atlas (2^Runs.index 20 5 140) := guard_of_cover (C:=cv161) (by decide) (by decide) (by decide +kernel)
def cv162 : Cover := ⟨(.split 39 (.split 8 (.split 26 (.stop 128 193 3141 902) (.stop 13568 769 27586 74823)) (.stop 512 6657 962 18755)) (.stop 1152 385 10179 1016005)),
(.split 77 (.stop 0 20225 22019 51270) (.stop 1060352 17153 1568294723 453091910)),
(.split 27 (.stop 0 129 386 195) (.stop 896 1 10306 5700)),
(.split 5 (.split 9 (.stop 0 451 1093 0) (.split 61 (.stop 448 1409 7042 152262) (.split 1 (.stop 4027904 69249 31298 51782921) (.split 29 (.stop 495424 579969 509698 8003) (.split 79 (.stop 6336 2599809 177538 4167883) (.stop 1408 59971 12253188 54867410)))))) (.stop 0 641 6210 6212)),
(.split 12 (.stop 0 513 258 3) (.stop 0 579 452 0)),
(.split 8 (.stop 0 321 386 132) (.stop 384 897 4419 9796)),
(.split 11 (.stop 0 65 130 4) (.stop 512 1025 1091 4164)),
(.split 2 (.stop 0 321 386 132) (.stop 384 897 4419 9796))⟩
set_option maxHeartbeats 2000000 in
theorem ban162 : Guard atlas (2^Runs.index 22 5 127) := guard_of_cover (C:=cv162) (by decide) (by decide) (by decide +kernel)
def cv163 : Cover := ⟨(.split 11 (.split 19 (.stop 0 129 322 516) (.split 0 (.stop 0 583 329 0) (.stop 1088 13377 3716 901))) (.stop 512 1 1858 1092)),
(.split 14 (.stop 64 321 326 64) (.split 8 (.stop 704 129 642 3782) (.stop 4544 12993 3076 28165))),
(.split 61 (.stop 0 13953 25218 26755) (.stop 212096 6785 98558146 68584261)),
(.split 11 (.stop 128 385 258 707) (.split 24 (.stop 256 705 899 3972) (.split 0 (.stop 0 585 330 0) (.split 77 (.stop 192 77121 898 23427) (.stop 1280 257 176196 3265866))))),
(.split 36 (.stop 0 1537 1154 2308) (.stop 320 1025 84611 112836)),
(.split 12 (.stop 0 65 130 4) (.stop 512 1025 1091 4164)),
(.split 5 (.stop 0 321 386 132) (.stop 384 897 4419 9796)),
(.split 2 (.stop 0 321 386 132) (.stop 384 897 4419 9796))⟩
set_option maxHeartbeats 2000000 in
theorem ban163 : Guard atlas (2^Runs.index 23 5 140) := guard_of_cover (C:=cv163) (by decide) (by decide) (by decide +kernel)
def cv164 : Cover := ⟨(.split 84 (.split 5 (.stop 11264 1 97282 4163) (.split 4 (.stop 384 450 8007 384) (.stop 1 69 1737 1))) (.stop 20992 410371 592437829 669948999)),
(.split 14 (.stop 192 321 1090 192) (.split 0 (.stop 704 321 1027 5511) (.stop 4544 12993 28162 3075))),
(.split 54 (.split 9 (.stop 0 450 1092 0) (.split 34 (.stop 12480 67713 43138 1005255) (.stop 1920 36675 169285 1624841))) (.stop 1024 1409 2371 1016006)),
(.split 57 (.stop 128 3713 5762 15299) (.stop 128 2177 217666 51779)),
(.split 12 (.stop 0 513 258 3) (.stop 0 579 452 0)),
(.split 3 (.stop 0 321 386 132) (.stop 384 897 4419 9796)),
(.split 5 (.stop 0 321 386 132) (.stop 384 897 4419 9796)),
(.split 74 (.stop 0 8961 15298 1476) (.stop 320 1345 642 419846))⟩
set_option maxHeartbeats 2000000 in
theorem ban164 : Guard atlas (2^Runs.index 25 5 103) := guard_of_cover (C:=cv164) (by decide) (by decide) (by decide +kernel)
def cv165 : Cover := ⟨(.split 79 (.split 3 (.stop 43136 193 6274 389317) (.split 9 (.stop 384 450 8004 384) (.stop 2 69 1736 2))) (.stop 68864 20993 93622980 161989574)),
(.split 14 (.stop 64 321 326 64) (.split 8 (.stop 704 129 642 3782) (.stop 4544 12993 3076 28165))),
(.split 56 (.stop 128 5761 3714 15300) (.stop 128 2177 51778 217667)),
(.split 54 (.split 4 (.stop 0 451 1093 0) (.split 39 (.stop 25024 30849 80002 456902) (.stop 14336 1921 84614 624906))) (.stop 1280 1025 2498 1016007)),
(.split 74 (.stop 0 8961 15298 1476) (.stop 640 642 1027 419846)),
(.split 3 (.stop 0 321 386 132) (.stop 384 897 4419 9796)),
(.split 5 (.stop 0 321 386 132) (.stop 384 897 4419 9796)),
(.split 11 (.stop 0 513 258 3) (.stop 0 579 452 0))⟩
set_option maxHeartbeats 2000000 in
theorem ban165 : Guard atlas (2^Runs.index 25 5 179) := guard_of_cover (C:=cv165) (by decide) (by decide) (by decide +kernel)
def cv166 : Cover := ⟨(.split 12 (.split 24 (.stop 64 1281 130 1668) (.split 1 (.stop 0 582 328 0) (.stop 0 641 578 18761))) (.stop 512 1 1091 1861)),
(.split 14 (.stop 192 321 1090 192) (.split 0 (.stop 704 321 1027 5511) (.stop 4544 12993 28162 3075))),
(.split 12 (.stop 0 129 2 195) (.split 19 (.stop 256 705 3971 900) (.split 8 (.stop 0 329 586 0) (.split 76 (.stop 192 77121 898 23430) (.stop 1280 257 176199 3265867))))),
(.split 67 (.stop 128 102593 15170 80387) (.stop 212096 6785 98558147 68584260)),
(.split 6 (.stop 0 321 386 132) (.stop 384 897 4419 9796)),
(.split 3 (.stop 0 321 386 132) (.stop 384 897 4419 9796)),
(.split 11 (.stop 0 65 130 4) (.stop 512 1025 1091 4164)),
(.split 37 (.stop 0 1537 1154 2308) (.stop 320 1025 84611 112836))⟩
set_option maxHeartbeats 2000000 in
theorem ban166 : Guard atlas (2^Runs.index 26 5 196) := guard_of_cover (C:=cv166) (by decide) (by decide) (by decide +kernel)
def cv167 : Cover := ⟨(.split 39 (.split 0 (.split 27 (.stop 128 193 899 3140) (.stop 13568 769 27586 74820)) (.stop 512 6657 962 18758)) (.stop 8960 1153 1602 1016006)),
(.split 81 (.stop 64 20225 104962 62021) (.stop 1060352 17153 1568294724 453091911)),
(.split 3 (.split 4 (.stop 0 450 1092 0) (.split 67 (.stop 192 5633 2818 136135) (.split 7 (.stop 4027904 69249 31298 51782920) (.split 29 (.stop 495424 579969 509698 8003) (.split 84 (.stop 31680 2269569 507778 2674890) (.stop 27008 1409 5709255 27433681)))))) (.stop 320 1025 3075 9348)),
(.split 26 (.stop 128 1537 258 707) (.stop 320 1 2819 1668)),
(.split 6 (.stop 0 321 386 132) (.stop 384 897 4419 9796)),
(.split 12 (.stop 0 65 130 4) (.stop 512 1025 1091 4164)),
(.split 0 (.stop 0 321 386 132) (.stop 384 897 4419 9796)),
(.split 11 (.stop 0 513 258 3) (.stop 0 579 452 0))⟩
set_option maxHeartbeats 2000000 in
theorem ban167 : Guard atlas (2^Runs.index 27 5 227) := guard_of_cover (C:=cv167) (by decide) (by decide) (by decide +kernel)
def mask : ℕ := 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000140000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002080000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000206000000000000000000000000000000000000000000002cc001800000000000000000000000000000000000000000000000000000000000000000000000000000000000002400100000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000048068000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e031800000000000000000000000000000000000020400001000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000002000800000000000000000000000000000000000000000000000241000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000008300804000000000000000000000000000000000000000000540000080281080000000000000000000000000000000000001000000020080000000000000000000000000000000000200000040c1733000000000000000000000000000000000004000000020001000000000000000000000000000000000800140000420128000000000000000000000000000000000000020000b5b9020000000000000000000000000000000009424000021c119d00212e620000000000000000000000000940004802073d840038c21300000000001004000840000000000000020080220000000000000000
set_option maxHeartbeats 4000000 in
theorem safe : Guard atlas mask := by
  have h := (Guard.join (Guard.join (Guard.join (Guard.join (Guard.join (Guard.join (Guard.join (Guard.join ban0 ban1) (Guard.join ban2 ban3)) (Guard.join (Guard.join ban4 ban5) (Guard.join ban6 ban7))) (Guard.join (Guard.join (Guard.join ban8 ban9) (Guard.join ban10 ban11)) (Guard.join (Guard.join ban12 ban13) (Guard.join ban14 ban15)))) (Guard.join (Guard.join (Guard.join (Guard.join ban16 ban17) (Guard.join ban18 ban19)) (Guard.join (Guard.join ban20 ban21) (Guard.join ban22 ban23))) (Guard.join (Guard.join (Guard.join ban24 ban25) (Guard.join ban26 ban27)) (Guard.join (Guard.join ban28 ban29) (Guard.join ban30 ban31))))) (Guard.join (Guard.join (Guard.join (Guard.join (Guard.join ban32 ban33) (Guard.join ban34 ban35)) (Guard.join (Guard.join ban36 ban37) (Guard.join ban38 ban39))) (Guard.join (Guard.join (Guard.join ban40 ban41) (Guard.join ban42 ban43)) (Guard.join (Guard.join ban44 ban45) (Guard.join ban46 ban47)))) (Guard.join (Guard.join (Guard.join (Guard.join ban48 ban49) (Guard.join ban50 ban51)) (Guard.join (Guard.join ban52 ban53) (Guard.join ban54 ban55))) (Guard.join (Guard.join (Guard.join ban56 ban57) (Guard.join ban58 ban59)) (Guard.join (Guard.join ban60 ban61) (Guard.join ban62 ban63)))))) (Guard.join (Guard.join (Guard.join (Guard.join (Guard.join (Guard.join ban64 ban65) (Guard.join ban66 ban67)) (Guard.join (Guard.join ban68 ban69) (Guard.join ban70 ban71))) (Guard.join (Guard.join (Guard.join ban72 ban73) (Guard.join ban74 ban75)) (Guard.join (Guard.join ban76 ban77) (Guard.join ban78 ban79)))) (Guard.join (Guard.join (Guard.join (Guard.join ban80 ban81) (Guard.join ban82 ban83)) (Guard.join (Guard.join ban84 ban85) (Guard.join ban86 ban87))) (Guard.join (Guard.join (Guard.join ban88 ban89) (Guard.join ban90 ban91)) (Guard.join (Guard.join ban92 ban93) (Guard.join ban94 ban95))))) (Guard.join (Guard.join (Guard.join (Guard.join (Guard.join ban96 ban97) (Guard.join ban98 ban99)) (Guard.join (Guard.join ban100 ban101) (Guard.join ban102 ban103))) (Guard.join (Guard.join (Guard.join ban104 ban105) (Guard.join ban106 ban107)) (Guard.join (Guard.join ban108 ban109) (Guard.join ban110 ban111)))) (Guard.join (Guard.join (Guard.join (Guard.join ban112 ban113) (Guard.join ban114 ban115)) (Guard.join (Guard.join ban116 ban117) (Guard.join ban118 ban119))) (Guard.join (Guard.join (Guard.join ban120 ban121) (Guard.join ban122 ban123)) (Guard.join (Guard.join ban124 ban125) (Guard.join ban126 ban127))))))) (Guard.join (Guard.join (Guard.join (Guard.join (Guard.join (Guard.join ban128 ban129) (Guard.join ban130 ban131)) (Guard.join (Guard.join ban132 ban133) (Guard.join ban134 ban135))) (Guard.join (Guard.join (Guard.join ban136 ban137) (Guard.join ban138 ban139)) (Guard.join (Guard.join ban140 ban141) (Guard.join ban142 ban143)))) (Guard.join (Guard.join (Guard.join (Guard.join ban144 ban145) (Guard.join ban146 ban147)) (Guard.join (Guard.join ban148 ban149) (Guard.join ban150 ban151))) (Guard.join (Guard.join (Guard.join ban152 ban153) (Guard.join ban154 ban155)) (Guard.join (Guard.join ban156 ban157) (Guard.join ban158 ban159))))) (Guard.join (Guard.join (Guard.join ban160 ban161) (Guard.join ban162 ban163)) (Guard.join (Guard.join ban164 ban165) (Guard.join ban166 ban167)))))
  refine (fun {u : ℕ} (a : Guard atlas u) (g : u=mask) => g ▸ a) h ?_
  decide +kernel
def mark (q w : ℕ) : Mark :=
  match 81*q+w with
  | 75 => ⟨7,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 44 => ⟨0,⟨-1,-4,0⟩,⟨-5,1,-6⟩⟩
  | 162 => ⟨1,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 214 => ⟨0,⟨2,2,-3⟩,⟨-6,-1,-5⟩⟩
  | 230 => ⟨6,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 185 => ⟨4,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 212 => ⟨1,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 243 => ⟨6,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 309 => ⟨1,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 318 => ⟨4,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 311 => ⟨3,⟨7,13,3⟩,⟨-6,4,-3⟩⟩
  | 324 => ⟨2,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 372 => ⟨2,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 399 => ⟨7,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 392 => ⟨1,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 406 => ⟨1,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 469 => ⟨3,⟨-11,-5,9⟩,⟨-6,4,-5⟩⟩
  | 486 => ⟨1,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 549 => ⟨4,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 550 => ⟨3,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 567 => ⟨1,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 583 => ⟨4,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 637 => ⟨1,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 619 => ⟨6,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 635 => ⟨0,⟨2,2,3⟩,⟨-6,-1,5⟩⟩
  | 684 => ⟨3,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 720 => ⟨3,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 804 => ⟨2,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 885 => ⟨3,⟨7,13,-3⟩,⟨-6,4,3⟩⟩
  | 832 => ⟨5,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 844 => ⟨3,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 891 => ⟨2,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 918 => ⟨5,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 916 => ⟨3,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 943 => ⟨1,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 994 => ⟨3,⟨-11,-5,-9⟩,⟨-6,4,5⟩⟩
  | 997 => ⟨3,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 1024 => ⟨6,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 1095 => ⟨7,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 1129 => ⟨0,⟨-4,-1,0⟩,⟨-1,3,-6⟩⟩
  | 1134 => ⟨1,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 1179 => ⟨4,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 1181 => ⟨3,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 1217 => ⟨1,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 1262 => ⟨3,⟨-5,-11,-9⟩,⟨-6,1,2⟩⟩
  | 1296 => ⟨2,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 1338 => ⟨7,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 1365 => ⟨2,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 1348 => ⟨1,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 1377 => ⟨6,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 1419 => ⟨4,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 1428 => ⟨1,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 1429 => ⟨3,⟨13,7,-3⟩,⟨-4,5,-6⟩⟩
  | 1472 => ⟨3,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 1526 => ⟨6,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 1475 => ⟨3,⟨-5,-11,9⟩,⟨-6,1,-2⟩⟩
  | 1539 => ⟨2,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 1593 => ⟨5,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 1553 => ⟨3,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 1607 => ⟨1,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 1662 => ⟨3,⟨13,7,3⟩,⟨-4,5,6⟩⟩
  | 1679 => ⟨3,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 1637 => ⟨5,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 1743 => ⟨2,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 1857 => ⟨2,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 1855 => ⟨2,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 1829 => ⟨3,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 1814 => ⟨4,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 1850 => ⟨1,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 1870 => ⟨2,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 1924 => ⟨3,⟨1,1,-15⟩,⟨-5,6,0⟩⟩
  | 1901 => ⟨2,⟨-1,-1,-6⟩,⟨-6,-1,1⟩⟩
  | 1898 => ⟨2,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 1880 => ⟨5,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 1956 => ⟨2,⟨5,2,-3⟩,⟨-5,4,-6⟩⟩
  | 2010 => ⟨1,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 1968 => ⟨2,⟨2,5,3⟩,⟨-6,-1,6⟩⟩
  | 1995 => ⟨1,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 1990 => ⟨1,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 2005 => ⟨4,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 2009 => ⟨1,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 1976 => ⟨4,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 2083 => ⟨2,⟨5,2,3⟩,⟨-5,4,6⟩⟩
  | 2060 => ⟨2,⟨2,5,-3⟩,⟨-6,-1,-6⟩⟩
  | 2179 => ⟨2,⟨-1,-1,6⟩,⟨-6,-1,-1⟩⟩
  | 2164 => ⟨2,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 2128 => ⟨5,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 2111 => ⟨2,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 2138 => ⟨3,⟨1,1,15⟩,⟨-5,6,0⟩⟩
  | 2229 => ⟨2,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 2251 => ⟨3,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 2248 => ⟨4,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 2239 => ⟨1,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | 2225 => ⟨2,⟨0,0,0⟩,⟨0,0,0⟩⟩
  | _ => ⟨0,⟨0,0,0⟩,⟨0,0,0⟩⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 18000000 in
theorem checked : ∀ q : Fin atlas.size, ∀ w : Fin 243, Check atlas mask mark q.val w.val := by
  decide +kernel
end Fan.Sieve.P7

namespace Fan.Sieve.P7
theorem cone (three : Three) {n : ℕ} (hn : n%16=10) {t : ℤ} (ht : Shift t)
    (large : 25000000≤n) (sp : Split (6*(n:ℤ)-t^2)) : Cone n t :=
  Runs.GoodTable.cone (A:=atlas) (H:=mask) (lab:=mark) ⟨verified,by decide,safe,checked⟩
    three hn ht large (fun _ f => initial sp f)
#print axioms cone
end Fan.Sieve.P7
end PowerEight
