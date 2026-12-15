import Def6
namespace PowerEight

namespace Fan.Lane

def form (v : Vec) : ℤ := 2*v.x^2+3*v.y^2+6*v.z^2

def rot (i : ℕ) : Mat :=
  if i=0 then ⟨⟨3,0,0⟩,⟨0,1,-4⟩,⟨0,2,1⟩⟩ else
  if i=1 then ⟨⟨0,3,-3⟩,⟨2,1,2⟩,⟨1,-1,-2⟩⟩ else
    ⟨⟨0,-3,3⟩,⟨2,-1,-2⟩,⟨1,1,2⟩⟩

def r5 : ℕ → Mat
 | 0 => ⟨⟨5,0,0⟩,⟨0,5,0⟩,⟨0,0,5⟩⟩
 | 1 => ⟨⟨-1,6,0⟩,⟨4,1,0⟩,⟨0,0,-5⟩⟩
 | 2 => ⟨⟨-1,-6,0⟩,⟨4,-1,0⟩,⟨0,0,5⟩⟩
 | 3 => ⟨⟨-4,3,3⟩,⟨2,1,6⟩,⟨1,3,-2⟩⟩
 | 4 => ⟨⟨-4,3,-3⟩,⟨2,1,-6⟩,⟨-1,-3,-2⟩⟩
 | 5 => ⟨⟨-4,-3,3⟩,⟨2,-1,6⟩,⟨-1,3,2⟩⟩
 | _ => ⟨⟨-4,-3,-3⟩,⟨2,-1,-6⟩,⟨1,-3,2⟩⟩

theorem rot_form (i : Fin 3) (v : Vec) : form (act (rot i.val) v)=9*form v := by
  fin_cases i <;> simp [form,rot,act,dot] <;> ring

theorem r5_form (i : Fin 7) (v : Vec) : form (act (r5 i.val) v)=25*form v := by
  fin_cases i <;> simp [form,r5,act,dot] <;> ring

def fog (x y h t : ℤ) : Bool :=
  decide (2*x ≤ t+8*h) || (decide (3*y ≤ 2*x+12*h) && decide (-3*y ≤ 2*x+12*h))

def dim (v : Vec) (h t : ℤ) : Bool :=
  let a := v.x
  let b := v.y
  let c := v.z
  fog (5*a) (5*b) h t &&
  fog (-a+6*b) (4*a+b) h t &&
  fog (-a-6*b) (4*a-b) h t &&
  fog (-4*a+3*b+3*c) (2*a+b+6*c) h t &&
  fog (-4*a+3*b-3*c) (2*a+b-6*c) h t &&
  fog (-4*a-3*b+3*c) (2*a-b+6*c) h t &&
  fog (-4*a-3*b-3*c) (2*a-b-6*c) h t

def good3 (d : ℕ) := Nat.beq d 0 || Nat.beq d 26 || Nat.beq d 16 || Nat.beq d 23

def step (d i k : ℕ) := if Nat.ble 6 k then 0 else d*3+i

def safe : ℕ → ℕ → Vec → ℤ → ℤ → Bool
 | 0,_,v,h,t => !(dim v h t)
 | k+1,d,v,h,t =>
  (!(dim v h t)) || (Nat.beq k 2 && good3 d) ||
    (safe k (step d 0 k) (act (rot 0) v) (3*h) (3*t) &&
     safe k (step d 1 k) (act (rot 1) v) (3*h) (3*t) &&
     safe k (step d 2 k) (act (rot 2) v) (3*h) (3*t))

def point (i : ℕ) (a b : ℤ) : Vec :=
 let c : ℤ := if i%2=0 then 256 else -256
 if i<2 then ⟨c,a,b⟩ else if i<4 then ⟨a,c,b⟩ else ⟨a,b,c⟩

def look (i : ℕ) : ℕ → ℤ → ℤ → ℤ → Bool
 | 0,a,b,r => safe 10 0 (point i a b) (3*r) 16
 | k+1,a,b,r => safe 10 0 (point i a b) (3*r) 16 ||
    (let j := r/2
     look i k (a-j) (b-j) j && look i k (a-j) (b+j) j &&
     look i k (a+j) (b-j) j && look i k (a+j) (b+j) j)

end Fan.Lane

namespace Fan.Lane

def Close (D K h : ℤ) (v z : Vec) :=
  form (sub (sm K v) (sm D z)) ≤ (h*D)^2

def Blur (t : ℤ) (v : Vec) :=
  2*v.x < t ∨ (3*v.y < 2*v.x ∧ -3*v.y < 2*v.x)

def Cloud (t : ℤ) (v : Vec) := ∀ i : Fin 7, Blur t (act (r5 i.val) v)

lemma blur_fog {D K h t u : ℤ} {v z : Vec} (hd : 0<D) (hk : 0<K)
    (hh : 0 ≤ h) (hu : K*t ≤ D*u)
    (hQ : form (sub (sm K v) (sm D z)) ≤ 25*(h*D)^2) (hb : Blur t v) :
    fog z.x z.y h u=true := by
  let x := K*v.x-D*z.x
  let y := K*v.y-D*z.y
  let w := K*v.z-D*z.z
  have e : 2*x^2+3*y^2+6*w^2 ≤ 25*(h*D)^2 := hQ
  have q := mul_nonneg hh hd.le
  have a : -(8*(h*D)) ≤ 2*x := by
    nlinarith only [e,q,sq_nonneg x,sq_nonneg y,sq_nonneg w,sq_nonneg (h*D)]
  have b : 2*x-3*y ≤ 12*(h*D) := by
    nlinarith only [e,q,sq_nonneg w,sq_nonneg (x+y),sq_nonneg (h*D)]
  have c : 2*x+3*y ≤ 12*(h*D) := by
    nlinarith only [e,q,sq_nonneg w,sq_nonneg (x-y),sq_nonneg (h*D)]
  simp only [fog,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]
  unfold x y at *
  rcases hb with ha|⟨hb,hc⟩
  · left
    apply le_of_mul_le_mul_left _ hd
    linarith only [a,hu,mul_lt_mul_of_pos_left ha hk]
  · right
    constructor
    · apply le_of_mul_le_mul_left _ hd
      linarith only [b,mul_lt_mul_of_pos_left hb hk]
    · apply le_of_mul_le_mul_left _ hd
      linarith only [c,mul_lt_mul_of_pos_left hc hk]

lemma cloud_dim {D K h t u : ℤ} {v z : Vec} (hd : 0<D) (hk : 0<K)
    (hh : 0 ≤ h) (hu : K*t ≤ D*u)
    (hQ : Close D K h v z) (hb : Cloud t v) :
    dim z h u=true := by
  have e (i : Fin 7) : fog (act (r5 i.val) z).x (act (r5 i.val) z).y h u=true := by
    refine blur_fog hd hk hh hu ?_ (hb i)
    rw [← act_sm,← act_sm,← act_sub,r5_form]
    exact mul_le_mul_of_nonneg_left hQ (by decide)
  have dots := And.intro (And.intro (And.intro (And.intro (And.intro
    (And.intro (e 0) (e 1)) (e 2)) (e 3)) (e 4)) (e 5)) (e 6)
  simp only [dim,Bool.and_eq_true]
  simpa [act,dot,r5,sub_eq_add_neg] using dots

end Fan.Lane

namespace Fan.Lane

structure Path (t : ℤ) (v : ℕ → Vec) (d : ℕ → Fin 3) : Prop where
  fail : ∀ i, Cloud t (v i)
  move : ∀ i, act (rot (d i).val) (v i)=sm 3 (v (i+1))

def scan : ℕ → ℕ → (ℕ → Fin 3) → Bool
  | 0,_,_ => false
  | k+1,j,d => (Nat.beq k 2 && good3 j) ||
    scan k (step j (d 0).val k) (fun i => d (i+1))

set_option maxHeartbeats 900000 in
lemma follow {n j : ℕ} {D K h t u : ℤ} {v : ℕ → Vec} {d : ℕ → Fin 3} {z : Vec}
    (hd : 0<D) (hk : 0<K) (hh : 0 ≤ h) (hu : K*t ≤ D*u)
    (hQ : Close D K h (v 0) z) (hb : Path t v d) (hc : safe n j z h u=true) :
    scan n j d=true := by
  induction n generalizing j K h u z v d with
  | zero =>
    have e := cloud_dim hd hk hh hu hQ (hb.fail 0)
    simp only [safe,e,Bool.not_true,Bool.false_eq_true] at hc
  | succ k ih =>
    have e := cloud_dim hd hk hh hu hQ (hb.fail 0)
    simp only [safe,e,Bool.not_true,Bool.false_or,Bool.or_eq_true,Bool.and_eq_true] at hc
    rw [scan,Bool.or_eq_true]
    rcases hc with he|⟨⟨h0,h1⟩,h2⟩
    · left; rw [Bool.and_eq_true]; exact he
    right
    have rel : Path t (fun i => v (i+1)) (fun i => d (i+1)) :=
      ⟨fun i => hb.fail (i+1), fun i => hb.move (i+1)⟩
    have cls : Close D (3*K) (3*h) (v 1) (act (rot (d 0).val) z) := by
      have g := rot_form (d 0) (sub (sm K (v 0)) (sm D z))
      rw [act_sub,act_sm,act_sm,hb.move 0] at g
      have a : sm K (sm 3 (v 1))=sm (3*K) (v 1) := by
        simp only [sm];congr 1 <;> ring
      rw [a] at g
      unfold Close
      rw [g]
      unfold Close at hQ
      linarith only [hQ]
    have hu' : 3*K*t ≤ D*(3*u) := by linarith only [hu]
    refine ih (d:=fun i => d (i+1)) (v:=fun i => v (i+1)) (j:=step j (d 0).val k)
      (z:=act (rot (d 0).val) z) (K:=3*K) (h:=3*h) (u:=3*u)
      (by positivity) (by omega) hu' cls rel ?_
    generalize d 0 = i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2

def ThreeStep (a b c : Fin 3) := good3 (a.val*9+b.val*3+c.val)=true

lemma trace3 {D a b r t : ℤ} {i n : ℕ} {v : ℕ → Vec} {d : ℕ → Fin 3}
    (hd : 0<D) (ht : 16*t ≤ D) (hp : Path t v d)
    (hr : r = 2^n)
    (hc : -r*D ≤ 256*(v 0).x-D*(point i a b).x ∧
      256*(v 0).x-D*(point i a b).x ≤ r*D ∧
      -r*D ≤ 256*(v 0).y-D*(point i a b).y ∧
      256*(v 0).y-D*(point i a b).y ≤ r*D ∧
      -r*D ≤ 256*(v 0).z-D*(point i a b).z ∧
      256*(v 0).z-D*(point i a b).z ≤ r*D)
    (he : 256*(v 0).x = D*(point i a b).x ∨ 256*(v 0).y = D*(point i a b).y ∨
      256*(v 0).z = D*(point i a b).z)
    (hx : safe 10 0 (point i a b) (3*r) 16=true) : ThreeStep (d 4) (d 5) (d 6) := by
  have sq {x y : ℤ} (h : -r*D ≤ 256*x-D*y) (g : 256*x-D*y ≤ r*D) :
      (256*x-D*y)^2 ≤ (r*D)^2 := by
    rw [neg_mul] at h
    nlinarith only [mul_nonneg (sub_nonneg.mpr g) (sub_nonneg.mpr h)]
  obtain ⟨x,y,z⟩ := And.intro (sq hc.1 hc.2.1)
    (And.intro (sq hc.2.2.1 hc.2.2.2.1) (sq hc.2.2.2.2.1 hc.2.2.2.2.2))
  have cls : Close D 256 (3*r) (v 0) (point i a b) := by
    simp only [Close,form,sub,sm]
    rcases he with e|e|e <;> rw [e,sub_self] <;> linarith only [x,y,z,sq_nonneg (r*D)]
  have e := follow hd (by decide) (by rw [hr];positivity) (by linarith) cls hp hx
  change good3 ((d 4).val*9+(d 5).val*3+(d 6).val)=true
  simp [scan,step] at e
  convert e using 2
  ring

end Fan.Lane

namespace Fan.Lane

def inside (D r x a : ℤ) :=
  -r*D ≤ 256*x-D*a ∧ 256*x-D*a ≤ r*D

def flat (i : ℕ) (D r a b : ℤ) (v : Vec) :=
  let c : ℤ := if i%2=0 then 256 else -256
  if i<2 then 256*v.x=D*c ∧ inside D r v.y a ∧ inside D r v.z b else
  if i<4 then 256*v.y=D*c ∧ inside D r v.x a ∧ inside D r v.z b else
    256*v.z=D*c ∧ inside D r v.x a ∧ inside D r v.y b

lemma halved {D x a j : ℤ} (h : inside D (2*j) x a) :
    inside D j x (a-j) ∨ inside D j x (a+j) := by
  unfold inside at h ⊢
  simp only [neg_mul,mul_assoc,mul_sub,mul_add,mul_comm D j] at *
  omega

lemma flat_half {i : ℕ} {D a b j : ℤ} {v : Vec} (h : flat i D (2*j) a b v) :
    flat i D j (a-j) (b-j) v ∨ flat i D j (a-j) (b+j) v ∨
    flat i D j (a+j) (b-j) v ∨ flat i D j (a+j) (b+j) v := by
  unfold flat at *
  split_ifs at * <;>
    rcases halved h.2.1 with g|g <;> rcases halved h.2.2 with k|k <;> simp [h.1,g,k]

lemma trace_flat {D a b t : ℤ} {i n : ℕ} {v : ℕ → Vec} {d : ℕ → Fin 3}
    (hd : 0<D) (ht : 16*t ≤ D) (hp : Path t v d)
    (hl : look i n a b (2^n)=true) (hc : flat i D (2^n) a b (v 0)) :
    ThreeStep (d 4) (d 5) (d 6) := by
  have aux (n : ℕ) (a b : ℤ) (g : flat i D (2^n) a b (v 0))
      (e : safe 10 0 (point i a b) (3*2^n) 16=true) : ThreeStep (d 4) (d 5) (d 6) := by
    have nn : 0 ≤ (2:ℤ)^n*D := by positivity
    apply trace3 hd ht hp rfl _ _ e
    · unfold flat inside at g
      simp only [point,neg_mul] at g ⊢
      split_ifs at * <;> dsimp <;> omega
    · unfold flat at g
      simp only [point]
      split_ifs at * <;> dsimp <;> omega
  induction n generalizing a b with
  | zero => exact aux 0 a b hc hl
  | succ n ih =>
    rw [look,Bool.or_eq_true] at hl
    rcases hl with h|h
    · exact aux (n+1) a b hc h
    rw [pow_succ',mul_comm 2,Int.mul_ediv_cancel _ (by decide : (2:ℤ)≠0)] at h
    simp only [Bool.and_eq_true] at h
    rw [pow_succ'] at hc
    rcases flat_half hc with g|g|g|g
    · exact ih h.1.1.1 g
    · exact ih h.1.1.2 g
    · exact ih h.1.2 g
    · exact ih h.2 g

end Fan.Lane

namespace Fan.Lane

def Inspected : Prop := ∃ k : ℕ, (2:ℤ)^k=256 ∧ ∀ i : Fin 6, look i.val k 0 0 (2^k)=true

lemma get_face (v : Vec) {t : ℤ} (ht : 0<t) (h : 11*(16*t)^2 < form v) :
    ∃ (D : ℤ) (i : Fin 6), 0<D ∧ 16*t ≤ D ∧ flat i.val D 256 0 0 v := by
  let D := max |v.x| (max |v.y| |v.z|)
  have hx : |v.x| ≤ D := le_max_left _ _
  have hy : |v.y| ≤ D := (le_max_left _ _).trans (le_max_right _ _)
  have hz : |v.z| ≤ D := (le_max_right _ _).trans (le_max_right _ _)
  have hd := (abs_nonneg v.x).trans hx
  have e : 16*t ≤ D := by
    have x := pow_le_pow_left₀ (abs_nonneg v.x) hx 2
    have y := pow_le_pow_left₀ (abs_nonneg v.y) hy 2
    have z := pow_le_pow_left₀ (abs_nonneg v.z) hz 2
    rw [sq_abs] at x y z
    unfold form at h
    nlinarith only [hd,ht,x,y,z,h]
  have hi : D=v.x ∨ D= -v.x ∨ D=v.y ∨ D= -v.y ∨ D=v.z ∨ D= -v.z := by
    unfold D
    simp only [abs_eq_max_neg,max_def]
    split_ifs <;> omega
  rw [abs_le] at hx hy hz
  rcases hi with g|g|g|g|g|g
  · exact ⟨D,0,by omega,e,by simp [flat,inside];omega⟩
  · exact ⟨D,1,by omega,e,by simp [flat,inside];omega⟩
  · exact ⟨D,2,by omega,e,by simp [flat,inside];omega⟩
  · exact ⟨D,3,by omega,e,by simp [flat,inside];omega⟩
  · exact ⟨D,4,by omega,e,by simp [flat,inside];omega⟩
  · exact ⟨D,5,by omega,e,by simp [flat,inside];omega⟩

set_option maxHeartbeats 1200000 in
lemma period (ok : Inspected) {t : ℤ} {v : ℕ → Vec} {d : ℕ → Fin 3}
    (ht : 0<t) (hp : Path t v d) (h : ∀ i, 11*(16*t)^2 < form (v i)) (n : ℕ) :
    ThreeStep (d (n+4)) (d (n+5)) (d (n+6)) := by
  obtain ⟨D,i,hd,hu,g⟩ := get_face _ ht (h n)
  have rel : Path t (fun i => v (n+i)) (fun i => d (n+i)) :=
    ⟨fun i => hp.fail (n+i), fun i => hp.move (n+i)⟩
  obtain ⟨k,e,test⟩ := ok
  rw [← e] at g
  exact trace_flat (i:=i.val) (a:=0) (b:=0) (n:=k) (D:=D) (t:=t) (d:=fun j => d (n+j)) (v:=fun j => v (n+j)) hd hu rel (test i) g

lemma pal {a b c : Fin 3} (h : ThreeStep a b c) : a=c := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> first | rfl | exact False.elim ((by unfold ThreeStep;decide : ¬ ThreeStep _ _ _) h)

end Fan.Lane

namespace Fan.Lane

def verified (i mask : ℕ) : ℕ → ℕ → ℤ → ℤ → ℤ → Bool
  | 0,_,a,b,r => safe 10 0 (point i a b) (3*r) 16
  | n+1,j,a,b,r =>
    if mask.testBit j then
      let s := r/2
      verified i mask n (4*j+1) (a-s) (b-s) s && verified i mask n (4*j+2) (a-s) (b+s) s &&
      verified i mask n (4*j+3) (a+s) (b-s) s && verified i mask n (4*j+4) (a+s) (b+s) s
    else safe 10 0 (point i a b) (3*r) 16

theorem covered {i mask n j : ℕ} {a b r : ℤ}
    (h : verified i mask n j a b r=true) : look i n a b r=true := by
  induction n generalizing j a b r with
  | zero => exact h
  | succ n ih =>
    rw [verified] at h
    rw [look,Bool.or_eq_true]
    split at h
    · right
      simp only [Bool.and_eq_true] at h ⊢
      exact ⟨⟨⟨ih h.1.1.1,ih h.1.1.2⟩,ih h.1.2⟩,ih h.2⟩
    · exact Or.inl h

end Fan.Lane

namespace Fan.Lane

lemma amp3 {x s : ℤ} (hs : s=14 ∨ s=10) {k : ℕ} (hd : (3:ℤ)^k ∣ s*x) :
    (3:ℤ)^k ∣ x := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    obtain ⟨b,hb⟩ := hd
    rw [pow_succ',mul_assoc] at hb
    have hx : 3 ∣ x := by rcases hs with rfl|rfl <;> omega
    obtain ⟨y,rfl⟩ := hx
    have h : (3:ℤ)^k ∣ s*y := by
      refine ⟨b,?_⟩
      linarith only [hb]
    rw [pow_succ']
    exact mul_dvd_mul_left 3 (ih h)

lemma divisible {s : ℤ} (hs : s=14 ∨ s=10) (f : ℕ → ℤ)
    (h : ∀ i, 9*(f (i+2)+f i)+s*f (i+1)=0) (k i : ℕ) :
    (3:ℤ)^k ∣ f (k+i) := by
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    have dx := dvd_add (ih (i+2)) (ih i)
    apply amp3 hs
    rw [show k+1+i=k+i+1 by omega]
    have he : s*f (k+i+1)= -9*(f (k+(i+2))+f (k+i)) := by
      rw [← add_assoc]
      linarith only [h (k+i)]
    rw [he,pow_succ']
    exact mul_dvd_mul (by decide : (3:ℤ)∣ -9) dx

lemma vanish {s : ℤ} (hs : s=14 ∨ s=10) (f : ℕ → ℤ)
    (h : ∀ i, 9*(f (i+2)+f i)+s*f (i+1)=0)
    {k : ℕ} (hk : |f k| ≤ (k:ℤ)) : f k=0 := by
  by_contra hn
  have hp : (k:ℤ)<3^k := by exact_mod_cast (Nat.lt_pow_self (by decide : 1<3) (n:=k))
  have dv := divisible hs f h k 0
  have dd : (3:ℤ)^k ∣ |f k| := by
    rcases abs_choice (f k) with e|e <;> simpa [e] using dv
  have he := Int.le_of_dvd (abs_pos.mpr hn) dd
  omega

def toll (a b : Fin 3) : ℤ := if a=b then 14 else 10

lemma rate (a b : Fin 3) : toll a b=14 ∨ toll a b=10 := by unfold toll;split <;> simp

def J (a b : Fin 3) := comp (rot b.val) (rot a.val)

def diff (v w x y : ℤ) (s : ℤ) := 9*((y-x)+(w-v))+s*(x-w)=0

set_option maxHeartbeats 1200000 in
lemma triple {a b : Fin 3} (h : ThreeStep a b a)
    (v w x y : Vec) (e : act (J a b) v=sm 9 w)
    (g : act (J a b) w=sm 9 x) (l : act (J a b) x=sm 9 y) :
    diff v.x w.x x.x y.x (toll a b) ∧ diff v.y w.y x.y y.y (toll a b) ∧
    diff v.z w.z x.z y.z (toll a b) := by
  fin_cases a <;> fin_cases b <;>
    first | exact False.elim ((by unfold ThreeStep;decide : ¬ ThreeStep _ _ _) h)
          | norm_num [J,comp,lin,add,sm,act,dot,rot,Vec.mk.injEq,diff,toll] at e g l ⊢; constructor <;> [skip; constructor] <;> linarith only [e.1,e.2.1,e.2.2,g.1,g.2.1,g.2.2,l.1,l.2.1,l.2.2]

end Fan.Lane

namespace Fan.Lane

def Rev (u : ℕ → Vec) (a b : Fin 3) :=
  ∀ i, act (J a b) (u i)=sm 9 (u (i+1))

lemma repeats (ok : Inspected) {t : ℤ} {v : ℕ → Vec} {d : ℕ → Fin 3}
    (ht : 0<t) (hp : Path t v d) (h : ∀ i, 11*(16*t)^2 < form (v i)) :
    Rev (fun i => v (2*i+4)) (d 4) (d 5) ∧ ThreeStep (d 4) (d 5) (d 4) := by
  have j (l i : ℕ) : d (2*i+l+4)=d (l+4) := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [show 2*(i+1)+l+4=2*i+l+6 by omega,← pal (period ok ht hp h (2*i+l)),ih]
  constructor
  · intro i
    have x : d (2*i+4)=d 4 := j 0 i
    have y : d (2*i+5)=d 5 := j 1 i
    simp only [J,act_comp,← x,← y,hp.move,act_sm]
    rw [show 2*(i+1)+4=2*i+4+1+1 by omega]
    simp only [sm];congr 1 <;> ring
  · have h0 := period ok ht hp h 0
    rw [← pal h0] at h0
    exact h0

lemma bounded {w : Vec} {m : ℤ} (h : form w=m) :
    -m ≤ w.x ∧ w.x ≤ m ∧ -m ≤ w.y ∧ w.y ≤ m ∧ -m ≤ w.z ∧ w.z ≤ m := by
  have aux (x : ℤ) : -x^2 ≤ x ∧ x ≤ x^2 := by
    rcases le_or_gt x 0 with e|e
    · by_cases b : x=0
      · simp [b]
      have : x ≤ -1 := by omega
      constructor <;> nlinarith
    · have : 1 ≤ x := by omega
      constructor <;> nlinarith
  unfold form at h
  have x := aux w.x
  have y := aux w.y
  have z := aux w.z
  omega

lemma fixed {u : ℕ → Vec} {a b : Fin 3} (hr : Rev u a b) (h : ThreeStep a b a)
    {m : ℤ} (hn : ∀ i, form (u i)=m) :
    ∃ i, act (J a b) (u i)=sm 9 (u i) := by
  let k := (2*m).toNat
  have f (i : ℕ) := triple h (u i) (u (i+1)) (u (i+2)) (u (i+3)) (hr i) (hr (i+1)) (hr (i+2))
  have r := bounded (hn k)
  have s := bounded (hn (k+1))
  have e : 2*m ≤ (k:ℤ) := by unfold k;omega
  have x := vanish (rate a b) (fun i => (u (i+1)).x-(u i).x) (fun i => (f i).1) (k:=k)
    (by rw [abs_le];omega)
  have y := vanish (rate a b) (fun i => (u (i+1)).y-(u i).y) (fun i => (f i).2.1) (k:=k)
    (by rw [abs_le];omega)
  have z := vanish (rate a b) (fun i => (u (i+1)).z-(u i).z) (fun i => (f i).2.2) (k:=k)
    (by rw [abs_le];omega)
  refine ⟨k,?_⟩
  rw [hr]
  simp only [sm,Vec.mk.injEq]
  omega

end Fan.Lane

namespace Fan.Lane

def Clean (v : Vec) : Prop := ∀ p : ℕ, p.Prime → ¬Dvd p v

lemma no_large {x : ℤ} {v : Vec} (c : Clean v)
    (hx : x ∣ v.x) (hy : x ∣ v.y) (hz : x ∣ v.z) : x^2 ≤ 1 := by
  by_cases g : x.natAbs=1
  · have h : x=1 ∨ x= -1 := by omega
    rcases h with rfl|rfl <;> decide
  obtain ⟨p,hp,h⟩ := Nat.exists_prime_and_dvd g
  have d : (p:ℤ) ∣ x := by
    rw [← Int.natAbs_dvd_natAbs]
    simpa using h
  exact (c p hp ⟨d.trans hx,d.trans hy,d.trans hz⟩).elim

theorem small_axis {v : Vec} {a b : Fin 3} (h : ThreeStep a b a)
    (c : Clean v) (e : act (J a b) v=sm 9 v) : form v ≤ 14 := by
  have q : (v.y=0 ∧ v.z=0) ∨ (v.y=0 ∧ v.z=v.x) ∨
      (v.y= -2*v.x ∧ v.z=0) ∨ (v.y=0 ∧ v.x= -2*v.z) := by
    fin_cases a <;> fin_cases b <;>
      first | exact False.elim ((by unfold ThreeStep;decide : ¬ ThreeStep _ _ _) h)
            | simp [J,comp,lin,add,sm,act,dot,rot,Vec.mk.injEq] at e;omega
  unfold form
  rcases q with ⟨u,w⟩|⟨u,w⟩|⟨u,w⟩|⟨u,w⟩
  · have r := no_large c (dvd_refl v.x) (by simp [u]) (by simp [w])
    rw [u,w];linarith
  · have r := no_large c (dvd_refl v.x) (by simp [u]) (by simp [w])
    rw [u,w];linarith
  · have r := no_large c (dvd_refl v.x) (by rw [u];exact dvd_mul_left _ _) (by simp [w])
    rw [u,w];linarith
  · have r := no_large c (by rw [w];exact dvd_mul_left _ _) (by simp [u]) (dvd_refl v.z)
    rw [u,w];linarith

end Fan.Lane
namespace Fan.Lane
set_option Elab.async false
def mask0 : ℕ := 0x408000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010020000000000000000000000000000000000000000000000000000000000000000200004000000000080001000000000000000000000000000000000000000000000000000000000000000010020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000001a003000000000000000000000000000000000000000000000801540000000000000a0840084140000000000000aa0040000000000000000000000000000000000000000000030016000000000000008000000000000000000000000000000000000000000000000001ac01b40000000000be00fcfc01f40000000000b600d6000000000001fe01fffe01fe01fffff
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma survey0 : verified 0 mask0 8 0 0 0 256 = true := by decide +kernel

def mask1 : ℕ := 0x1d000000000000200000000000000000000000000010000000000002e00001c09a100021640e0f7bdf
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma survey1 : verified 1 mask1 8 0 0 0 256 = true := by decide +kernel

def mask2 : ℕ := 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000140000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000200000000000000000000a010020001400008000000014000000000000000000000004140000800000000000000000000000000000000000000000000000002000000000027c0001b7e1a1960000f9000000000400601e3fe1e5bdfff
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma survey2 : verified 2 mask2 8 0 0 0 256 = true := by decide +kernel

def mask3 : ℕ := 0xa000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000a0000000000000000000000020a0000010000040000004000000000000000000000008054000000000a000000000000000000000000000000004000000000000000000001cf80001960841a60000fc1e0000000600201e3fe1e5bdfff
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma survey3 : verified 3 mask3 8 0 0 0 256 = true := by decide +kernel

def mask4 : ℕ := 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000208000000008100000000000000000000000000000000000000000000001a01c00000180181bd6ff
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma survey4 : verified 4 mask4 8 0 0 0 256 = true := by decide +kernel

def mask5 : ℕ := 0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000001800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001008000000004100000000000000000000000000000000000000000000001a01c00000180181bd6ff
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma survey5 : verified 5 mask5 8 0 0 0 256 = true := by decide +kernel

end Fan.Lane

namespace Fan.Lane

lemma inspected : Inspected := by
  refine ⟨8,by decide,?_⟩
  intro i
  have e : (2:ℤ)^8=256 := by decide
  rw [e]
  fin_cases i
  · exact covered survey0
  · exact covered survey1
  · exact covered survey2
  · exact covered survey3
  · exact covered survey4
  · exact covered survey5

theorem trapped {v : ℕ → Vec} {d : ℕ → Fin 3} {m t : ℤ} (ht : 0<t)
    (hm : 11*(16*t)^2 < m)
    (hp : Path t v d) (hn : ∀ i, form (v i)=m) (hc : ∀ i, Clean (v i)) : False := by
  have hs (i : ℕ) : 11*(16*t)^2 < form (v i) := (hn i).symm ▸ hm
  obtain ⟨g,r⟩ := repeats inspected ht hp hs
  obtain ⟨i,e⟩ := fixed g r (m:=m) (fun i => hn (2*i+4))
  have l := small_axis r (hc (2*i+4)) e
  rw [hn] at l
  have ht' : (1:ℤ)≤t := by omega
  nlinarith only [l,ht',hm]

#print axioms trapped

end Fan.Lane

namespace Fan.Lane

lemma clean_move {p : ℕ} {S R : Mat} (hp : p.Prime)
    (he : ∀ w, act S (act R w)=sm ((p:ℤ)^2) w)
    {v : Vec} (hv : Clean v) (hx : ¬ (p:ℤ) ∣ (act R v).x) :
    Clean (act R v) := by
  intro q hq h
  by_cases hg : q=p
  · subst q;exact hx h.1
  have h1 := dvd_act S h
  rw [he] at h1
  have t : ¬ (q:ℤ) ∣ (p:ℤ)^2 := by
    intro d
    have j : q∣p := by exact_mod_cast (Eleven.iPrime hq).dvd_of_dvd_pow d
    exact hg ((Nat.prime_dvd_prime_iff_eq hq hp).mp j)
  have g {x : ℤ} (a : (q:ℤ)∣(p:ℤ)^2*x) : (q:ℤ)∣x :=
    ((Eleven.iPrime hq).dvd_or_dvd a).resolve_left t
  exact hv q hq ⟨g h1.1,g h1.2.1,g h1.2.2⟩

lemma orient_x {p : ℕ} (hp : p.Prime) {v : Vec} (hv : Clean v) :
    ∃ w, Clean w ∧ N w=N v ∧ ¬(p:ℤ) ∣ w.x := by
  by_cases h : (p:ℤ) ∣ v.x
  · by_cases g : (p:ℤ) ∣ v.y
    · exact ⟨⟨v.z,v.x,v.y⟩,fun q hq e => hv q hq ⟨e.2.1,e.2.2,e.1⟩,
        by simp only [N,dot];ring,fun i => hv p hp ⟨h,g,i⟩⟩
    exact ⟨⟨v.y,v.z,v.x⟩,fun q hq e => hv q hq ⟨e.2.2,e.1,e.2.1⟩,
      by simp only [N,dot];ring,g⟩
  exact ⟨v,hv,rfl,h⟩

theorem raise_prime {p : ℕ} (hp : p.Prime) (ho : p ≠ 2) {v : Vec} (hv : Clean v) :
    ∃ w, Clean w ∧ N w=(p:ℤ)^2*N v := by
  obtain ⟨z,hz,hn,hx⟩ := orient_x hp hv
  obtain ⟨a,b,c,d,eq,nd⟩ := Eleven.qpick hp ho
  let R := quat a b c d
  have he (w : Vec) : act (quat a (-b) (-c) (-d)) (act R w)=sm ((p:ℤ)^2) w := by
    rw [← eq]
    simp only [R,quat,sm,act,dot]
    congr 1 <;> ring
  have mag (w : Vec) : N (act R w)=(p:ℤ)^2*N w := by
    rw [← eq]
    simp only [R,quat,N,dot,act]
    ring
  by_cases h : (p:ℤ) ∣ (act R z).x
  · let u : Vec := ⟨-z.x,z.y,z.z⟩
    have nu : N u=N z := by simp [u,N,dot]
    have hu : Clean u := fun q hq e => hz q hq ⟨by simpa [u] using e.1,e.2⟩
    refine ⟨act R u,clean_move hp he hu ?_,by rw [mag,nu,hn]⟩
    intro g
    have k : (p:ℤ) ∣ 2*(Eleven.diag a b c d*z.x) := by
      rw [show 2*(Eleven.diag a b c d*z.x)=(act R z).x-(act R u).x by
        simp only [act,R,u,dot,quat,Eleven.diag];ring]
      exact dvd_sub h g
    have j := Eleven.iPrime hp
    have l := (j.dvd_or_dvd k).resolve_right (fun q => hx ((j.dvd_or_dvd q).resolve_left nd))
    have o := Nat.le_of_dvd (by decide : 0<2) (show p ∣ 2 by exact_mod_cast l)
    have := hp.two_le
    omega
  exact ⟨act R z,clean_move hp he hz h,by rw [mag,hn]⟩

end Fan.Lane

namespace Fan.Lane

theorem primitive (three : Three) {n : ℕ} (hn : n%4=1 ∨ n%4=2) :
    ∃ v, Clean v ∧ N v=(n:ℤ) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have leg (i j : ℕ) : n ≠ 4^i*(8*j+7) := by
      cases i with
      | zero => simp;omega
      | succ i => rw [pow_succ',mul_assoc]; omega
    obtain ⟨a,b,c,g⟩ := three n leg
    let v : Vec := ⟨a,b,c⟩
    have h : N v=n := by simp only [N,dot,v,← sq];exact_mod_cast g
    by_cases cv : Clean v
    · exact ⟨v,cv,h⟩
    unfold Clean at cv
    push Not at cv
    obtain ⟨p,hp,⟨x,e⟩,⟨y,f⟩,⟨z,j⟩⟩ := cv
    have d : (p:ℤ)^2 ∣ n := by
      refine ⟨x^2+y^2+z^2,?_⟩
      rw [← h]
      simp only [N,dot,e,f,j]
      ring
    obtain ⟨m,eq⟩ := (show p^2 ∣ n by exact_mod_cast d)
    have b0 : p≠2 := by rintro rfl;norm_num at eq;omega
    have b1 : p%2=1 := hp.eq_two_or_odd.resolve_left b0
    have b2 : p^2%4=1 := by
      have u : p^2%4=(p%4)^2%4 := by rw [sq,sq,Nat.mul_mod]
      rw [u]
      have t : p%4=1 ∨ p%4=3 := by omega
      rcases t with t|t <;> rw [t] <;> decide
    have s : n%4=m%4 := by rw [eq,Nat.mul_mod,b2,one_mul,Nat.mod_mod]
    have m0 : 0 < m := by omega
    have lt : m<n := by
      rw [eq]
      exact lt_mul_of_one_lt_left m0 (one_lt_pow₀ hp.one_lt (by decide))
    obtain ⟨w,hw,mw⟩ := ih m lt (by omega)
    obtain ⟨u,hu,nu⟩ := raise_prime hp b0 hw
    exact ⟨u,hu,by rw [nu,mw,eq];push_cast;rfl⟩

#print axioms primitive

end Fan.Lane

namespace Fan.Lane

lemma arrange {v : Vec} (hc : Clean v) {m : ℤ} (hn : N v=m)
    :
    ∃ x y z : ℤ, Clean ⟨x,y,z⟩ ∧ x^2+y^2+z^2=m ∧ y%2=z%2 := by
  have e : v.x^2+v.y^2+v.z^2=m := by simpa [N,dot,sq] using hn
  have u : v.y%2=v.z%2 ∨ v.z%2=v.x%2 ∨ v.x%2=v.y%2 := by omega
  rcases u with a|a|a
  · exact ⟨v.x,v.y,v.z,hc,e,a⟩
  · exact ⟨v.y,v.z,v.x,fun p h g => hc p h ⟨g.2.2,g.1,g.2.1⟩,by linarith,a⟩
  · exact ⟨v.z,v.x,v.y,fun p h g => hc p h ⟨g.2.1,g.2.2,g.1⟩,by linarith,a⟩

lemma choose3 {x y z t m : ℤ} (h : x^2+y^2+z^2=m) (hm : m%3=2)
    (ht : t%3≠0) :
    ∃ i j k : ℤ, (i=x ∨ i= -x) ∧ (j=y ∨ j= -y) ∧ (k=z ∨ k= -z) ∧
      (i+j+k)%3=0 ∧ (j-k+t)%3=0 := by
  have a := sq_three x
  have b := sq_three y
  have c := sq_three z
  obtain ⟨r,u⟩ | ⟨r,u⟩ | ⟨r,u⟩ :
      (y%3≠0 ∧ z%3≠0) ∨ (x%3≠0 ∧ z%3≠0) ∨ (x%3≠0 ∧ y%3≠0) := by omega
  · obtain ⟨j,v,w⟩ := adjust ht r
    obtain ⟨k,v',w'⟩ := adjust (t:= -t) (by omega) u
    exact ⟨x,j,k,.inl rfl,w,w',by omega,by omega⟩
  · obtain ⟨i,v,w⟩ := adjust (t:= -t) (by omega) r
    obtain ⟨k,v',w'⟩ := adjust ht u
    exact ⟨i,y,k,w,.inl rfl,w',by omega,by omega⟩
  · obtain ⟨i,v,w⟩ := adjust ht r
    obtain ⟨j,v',w'⟩ := adjust (t:= -t) (by omega) u
    exact ⟨i,j,z,w,w',.inl rfl,by omega,by omega⟩

lemma init (three : Three) {t m : ℤ} (ht : t%3≠0) (h0 : 0 < m)
    (hm : m%3=2) (hp : m%4=1 ∨ m%4=2) :
    ∃ v, Clean v ∧ form v=m ∧ v.x%3=t%3 := by
  obtain ⟨u,hc,hn⟩ := primitive three (n:=m.toNat) (by omega)
  rw [Int.toNat_of_nonneg h0.le] at hn
  obtain ⟨x,y,z,hc,h,hy⟩ := arrange hc hn
  obtain ⟨i,j,k,hi,hj,hk,h3,g⟩ := choose3 h hm ht
  have H : i^2+j^2+k^2=m ∧ j%2=k%2 ∧ Clean ⟨i,j,k⟩ := by
    rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;> rcases hk with rfl|rfl <;>
      refine ⟨by simpa using h,by omega,?_⟩ <;> simpa [Clean,Dvd] using hc
  obtain ⟨e,f,q⟩ := H
  let A := (j-k)/2
  let B := (i+j+k)/3
  let W := (j+k-2*i)/6
  have a : 2*A=j-k := by unfold A;omega
  have b : 3*B=i+j+k := by unfold B;omega
  have c : 6*W=j+k-2*i := by unfold W;omega
  have X : i=B-2*W := by omega
  have Y : j=A+B+W := by omega
  have Z : k= -A+B+W := by omega
  refine ⟨⟨A,B,W⟩,?_,?_,by dsimp;omega⟩
  · intro p h r
    apply q p h
    simp only [Dvd] at r ⊢
    rw [X,Y,Z]
    exact ⟨dvd_sub r.2.1 (dvd_mul_of_dvd_right r.2.2 2),dvd_add (dvd_add r.1 r.2.1) r.2.2,
      dvd_add (dvd_add (dvd_neg.mpr r.1) r.2.1) r.2.2⟩
  · rw [← e,X,Y,Z]
    simp only [form];ring

end Fan.Lane

namespace Fan.Lane

def back3 (i : ℕ) : Mat :=
  if i=0 then ⟨⟨3,0,0⟩,⟨0,1,4⟩,⟨0,-2,1⟩⟩ else
  if i=1 then ⟨⟨0,3,3⟩,⟨2,1,-2⟩,⟨-1,1,-2⟩⟩ else
    ⟨⟨0,3,3⟩,⟨-2,-1,2⟩,⟨1,-1,2⟩⟩

theorem back_rot (i : Fin 3) (v : Vec) :
    act (back3 i.val) (act (rot i.val) v)=sm 9 v := by
  fin_cases i <;> simp [act,dot,sm,rot,back3] <;> split_ands <;> ring

lemma route {v : Vec} (hx : v.x%3≠0) :
    ∃ (i : Fin 3) (w : Vec), act (rot i.val) v=sm 3 w ∧ w.x%3=v.x%3 := by
  let f (x : Vec) : Vec := ⟨x.x/3,x.y/3,x.z/3⟩
  have r : (v.y-v.z)%3=0 ∨ (v.y-v.z)%3=v.x%3 ∨ (-v.y+v.z)%3=v.x%3 := by omega
  rcases r with e|e|e
  · refine ⟨0,f (act (rot 0) v),?_⟩
    simp [act,dot,sm,rot,f];omega
  · refine ⟨1,f (act (rot 1) v),?_⟩
    simp [act,dot,sm,rot,f];omega
  · refine ⟨2,f (act (rot 2) v),?_⟩
    simp [act,dot,sm,rot,f];omega

lemma step_clean {v w : Vec} {i : Fin 3} (hx : w.x%3≠0) (hc : Clean v)
    (h : act (rot i.val) v=sm 3 w) : Clean w := by
  intro p hp hg
  have h3 : ¬(p:ℤ)∣3 := by
    intro d
    have : p=3 := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)).mp
      (by exact_mod_cast d)
    subst p
    exact hx (Int.emod_eq_zero_of_dvd hg.1)
  have hd : Dvd (p:ℤ) (sm 3 w) :=
    ⟨dvd_mul_of_dvd_right hg.1 _,dvd_mul_of_dvd_right hg.2.1 _,dvd_mul_of_dvd_right hg.2.2 _⟩
  rw [← h] at hd
  have g := dvd_act (back3 i.val) hd
  rw [back_rot] at g
  have good {x : ℤ} (h : (p:ℤ)∣9*x) : (p:ℤ)∣x :=
    ((Eleven.iPrime hp).dvd_or_dvd h).resolve_left (fun d =>
      h3 ((Eleven.iPrime hp).dvd_of_dvd_pow (show (p:ℤ)∣(3:ℤ)^2 from d)))
  exact hc p hp ⟨good g.1,good g.2.1,good g.2.2⟩

lemma failing {n : ℕ} {t : ℤ} (ht : 0<t) (f : ¬Cone n t) {w : Vec}
    (h : form w=6*(n:ℤ)-t^2) (g : 3 ∣ w.x+t) : Blur t w := by
  have bp : w.y%2=t%2 := by
    have a := sq_four w.y
    have b := sq_four t
    unfold form at h
    omega
  by_contra bad
  apply f
  unfold Blur at bad
  have ab := abs_choice w.y
  have ab0 := abs_nonneg w.y
  refine ⟨w.x,|w.y|,w.z,?_,g,by omega,by omega,by omega⟩
  rw [sq_abs]
  exact h.symm

lemma cloudy {n : ℕ} {t m : ℤ} (hn : 6*(n:ℤ)-t^2=25*m)
    (ht : 0<t) (f : ¬Cone n t) {v : Vec} (h : form v=m) (ha : v.x%3=t%3) : Cloud t v := by
  intro i
  apply failing ht f
  · rw [r5_form,h,hn]
  fin_cases i <;> simp [r5,act,dot] <;> omega

end Fan.Lane

namespace Fan.Lane

theorem aim (three : Three) {n : ℕ} {t m : ℤ} (ht : 0<t) (h3 : t%3 ≠ 0)
    (eq : 6*(n:ℤ)-t^2=25*m) (hp : m%4=1 ∨ m%4=2)
    (hm : 11*(16*t)^2 < m) : Cone n t := by
  have m3 : m%3=2 := by have := sq_three t;omega
  have m0 : 0 < m := by nlinarith [sq_nonneg (16*t)]
  obtain ⟨v,hc,hv,ha⟩ := init three h3 m0 m3 hp
  by_contra fail
  let S := {w : Vec // Clean w ∧ form w=m ∧ w.x%3=t%3}
  have ex (u : S) : ∃ (i : Fin 3) (z : S), act (rot i.val) u.val=sm 3 z.val := by
    obtain ⟨i,w,e,g⟩ := route (v:=u.val) (by rw [u.property.2.2];exact h3)
    have hx : w.x%3=t%3 := g.trans u.property.2.2
    have c := step_clean (hx.symm ▸ h3) u.property.1 e
    have y := rot_form i u.val
    rw [e,u.property.2.1] at y
    have wn : form w=m := by
      simp only [form,sm] at y ⊢
      linarith only [y]
    exact ⟨i,⟨w,c,wn,hx⟩,e⟩
  choose digit next step using ex
  let start : S := ⟨v,hc,hv,ha⟩
  let path : ℕ → S := fun i => Nat.rec start (fun _ u => next u) i
  have hp' : Path t (fun i => (path i).val) (fun i => digit (path i)) :=
    ⟨fun i => cloudy eq ht fail (path i).property.2.1 (path i).property.2.2,
    fun i => step (path i)⟩
  exact trapped ht hm hp' (fun i => (path i).property.2.1) (fun i => (path i).property.1)

theorem square5 (three : Three) {n : ℕ} {t : ℤ} (hn : n%2=1)
    (ht : 0<t) (h3 : t%3≠0) (h5 : 25 ∣ 6*(n:ℤ)-t^2)
    (hm : 70401*t^2 < 6*(n:ℤ)) : Cone n t := by
  obtain ⟨m,e⟩ := h5
  apply aim three ht h3 e
  · have := sq_four t
    omega
  linarith only [hm,e]

#print axioms square5

end Fan.Lane

namespace Fan.Lane

def Cap : ℕ := 70401*(4*8^9)^2/6+1

lemma pick (n c : ℕ) (hn : n%5=1 ∨ n%5=4) (hc : Coeff c) :
    ∃ j : Fin 10, 25 ∣ 6*(n:ℤ)-(required c*8^j.val)^2 := by
  have masks : ∀ i : Fin 25, i.val%5=1 ∨ i.val%5=4 →
      (∃ j : Fin 10, (25:ℤ) ∣ 6*(i.val:ℤ)-(required 1*8^j.val)^2) ∧
      (∃ j : Fin 10, (25:ℤ) ∣ 6*(i.val:ℤ)-(required 2*8^j.val)^2) ∧
      (∃ j : Fin 10, (25:ℤ) ∣ 6*(i.val:ℤ)-(required 4*8^j.val)^2) := by decide +kernel
  let i : Fin 25 := ⟨n%25,by omega⟩
  have m := masks i (by unfold i;dsimp;omega)
  have g : ∃ j : Fin 10, (25:ℤ) ∣ 6*(i.val:ℤ)-(required c*8^j.val)^2 := by
    rcases hc with rfl|rfl|rfl
    · exact m.1
    · exact m.2.1
    · exact m.2.2
  obtain ⟨j,h⟩ := g
  refine ⟨j,?_⟩
  unfold i at h
  dsimp at h
  omega

theorem highOdd5 (three : Three) {n c : ℕ} (hn : n%2=1)
    (hr : n%5=1 ∨ n%5=4) (hc : Coeff c) (hi : Cap ≤ n) : Good n c := by
  obtain ⟨j,h⟩ := pick n c hr hc
  let t := required c*8^j.val
  have test : ∀ c : Fin 5, (c.val=1 ∨ c.val=2 ∨ c.val=4) → ∀ j : Fin 10,
      let t := required c.val * 8^j.val
      0<t ∧ t%3≠0 ∧ 70401*t^2 < 6*(Cap:ℤ) := by decide +kernel
  have g : c<5 := by unfold Coeff at hc;omega
  obtain ⟨ht,h3,hh⟩ := test ⟨c,g⟩ hc j
  have e := square5 three hn ht h3 h (by omega)
  apply good_of_rep (s:=t) (rep_of_cone ht.le e)
  right
  have q : (c:ℤ)*required c=1 ∨ (c:ℤ)*required c=8 := by
    rcases hc with rfl|rfl|rfl <;> decide
  unfold t
  rw [← mul_assoc]
  rcases q with q|q
  · exact ⟨j.val,by rw [q,one_mul]⟩
  · exact ⟨j.val+1,by rw [q,pow_succ']⟩

#print axioms highOdd5
end Fan.Lane

theorem odd_five {n c : ℕ} (hn : n%2=1) (hr : n%5=1 ∨ n%5=4) (hc : Coeff c)
    (hi : 3381951118576109748225 ≤ n) : Good n c :=
  Fan.Lane.highOdd5 OMAmo302465R1H1Legendre.legendre_three_squares hn hr hc hi

def SplitOdd := ∀ n : ℕ, n%2=1 → ¬3 ∣ n → 25000000≤n → n%5≠1 → n%5≠4 →
  ∀ c : ℕ, Coeff c → Good n c

def OtherOdd := ∀ n : ℕ, n%2=1 → ¬3 ∣ n → 25000000≤n → n<Fan.Lane.Cap →
  n%5=1 ∨ n%5=4 → ∀ c : ℕ, Coeff c → Good n c

theorem partial7 (hs : SplitOdd) (ho : OtherOdd) (he : Gap25) : Target ∧ CubeTarget := by
  apply partial6 _ he
  intro n hn h3 hi c hc
  by_cases r : n%5=1 ∨ n%5=4
  · rcases lt_or_ge n Fan.Lane.Cap with e|e
    · exact ho n hn h3 hi e r c hc
    · exact odd_five hn r hc e
  exact hs n hn h3 hi (by omega) (by omega) c hc

#print axioms odd_five
#print axioms partial7
end PowerEight
