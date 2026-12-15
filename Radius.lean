import Reach
import Forest

namespace PowerEight.Fan.Arc
open Mirror FanPrime Lane.Weave
variable {m t : ℤ} {P : Walk m t} {H : Sky m t}

lemma skip_write (z : Num.Ink) (d q : Fin 3) :
    (z.write d).skip q=Num.paint d q (z.skip q) := by
  fin_cases q <;> rfl

lemma fail_write (z : Num.Ink) (s : Bool) (d : Fin 3) :
    (z.write d).fail s=(z.fail s <<< 2) ||| (z.write d).skip (barD s d) := by
  cases s <;> fin_cases d <;> rfl

lemma bit_paint (d q x i : ℕ) (h : (Num.paint d q x).testBit i=true) :
    (i=0 ∧ d≠q) ∨ 0 < i ∧ x.testBit (i-1)=true := by
  rw [Num.paint,Nat.testBit_or,Bool.or_eq_true] at h
  rcases h with b|b
  · simp only [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at b
    exact .inr b
  by_cases e : d=q
  · simp [e] at b
  rw [if_neg e,show (1:ℕ)=2^0 by rfl,Nat.testBit_two_pow,decide_eq_true_eq] at b
  exact .inl ⟨by omega,e⟩

lemma ink_skip (H : Sky m t) (P : Walk m t) (n : ℕ) (q : Fin 3) (i : ℕ)
    (h : ((Num.ink n (H.word n P)).skip q).testBit i=true) :
    i<n ∧ P.d i≠q := by
  induction n generalizing P i with
  | zero =>
    fin_cases q <;> simp [Num.ink,Num.Ink.skip] at h
  | succ n ih =>
    rw [Num.ink,H.drop,H.dig,skip_write] at h
    rcases bit_paint _ _ _ _ h with ⟨rfl,e⟩|⟨l,g⟩
    · refine ⟨by omega,?_⟩
      simpa using (show P.d 0≠q from fun y => e (congrArg Fin.val y))
    obtain ⟨a,b⟩ := ih (move P 1) _ g
    change P.d (1+↑(i-1:ℕ))≠q at b
    rw [show (1:ℤ)+↑(i-1:ℕ)=↑i by omega] at b
    exact ⟨by omega,b⟩

lemma failed (H : Sky m t) (P : Walk m t) (n : ℕ) (s : Bool) (i : ℕ)
    (h : ((Num.ink n (H.word n P)).fail s).testBit i=true)
    (e : ∀ j : ℤ, 0≤j → j<n → P.d j=barD s (P.d (↑i-j))) : False := by
  induction n generalizing P i with
  | zero =>
    cases s <;> simp [Num.ink,Num.Ink.fail] at h
  | succ n ih =>
    rw [Num.ink,H.drop,H.dig,fail_write,Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with g|g
    · simp only [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at g
      apply ih (move P 1) _ g.2
      intro j a b
      simp only [move]
      rw [e (1+j) (by omega) (by omega),show ↑i-(1+j)=1+(↑(i-2:ℕ)-j) by omega]
    have r : ((Num.ink (n+1) (H.word (n+1) P)).skip (barD s (P.d 0))).testBit i=true := by
      rw [Num.ink,H.drop,H.dig]
      exact g
    obtain ⟨a,b⟩ := ink_skip _ _ _ _ _ r
    exact b (by simpa using e i (by omega) (by omega))

lemma mark_bad (H : Sky m t) (P : Walk m t) (n : ℕ) {i : ℕ}
    (h : (Num.marks n (H.word n P)).testBit i=true) :
    ¬ P.Mirrors 0 n (i+1) := by
  rw [Num.marks,Nat.testBit_and,Bool.and_eq_true] at h
  rintro ⟨s,g⟩
  refine failed H P n s i ?_ ?_
  · cases s
    · exact h.1
    exact h.2
  intro j a b
  simpa using g j a b

lemma ban {n k l r : ℕ} {c : ℤ}
    (g : Num.allowed n (Num.marks n (H.word n P)) k l r=true)
    (h : P.Mirrors 0 n c) :
    k ≤ (c-(↑n+r-l)).natAbs := by
  by_contra! b
  have z : k≠0 := by omega
  simp only [Num.allowed,Bool.or_eq_true,beq_iff_eq,z,false_or,
    Bool.and_eq_true,decide_eq_true_eq] at g
  let off := n+r-(l+k)
  let j := c.toNat-1-off
  have a : j<2*k-1 := by unfold j off;omega
  have e : c=↑(off+j)+1 := by unfold j off;omega
  have bit := congrArg (fun v : ℕ => v.testBit j) g.2
  simp only [Nat.testBit_and,Nat.testBit_shiftRight,
    Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow_sub_one,decide_eq_true a,Bool.and_true] at bit
  rw [e] at h
  exact mark_bad H P n bit h
#print axioms ban
end PowerEight.Fan.Arc

namespace PowerEight.Fan.Arc
open Real Finset Mirror FanPrime Lane.Weave
variable {u v w z x y : Vec} {d e : ℕ}

lemma length_sq (u : Vec) : 0≤N u := by
  simp only [N,dot]
  nlinarith [sq_nonneg u.x,sq_nonneg u.y,sq_nonneg u.z]

noncomputable def len (u : Vec) := √(N u:ℝ)

lemma len_pos (u : Vec) : 0≤len u := sqrt_nonneg _
lemma sq_len (u : Vec) : (len u)^2=(N u:ℝ) :=
  sq_sqrt (by exact_mod_cast length_sq u)

lemma len_scale (t : ℤ) (g : 0≤t) (u : Vec) : len (sm t u)=t*len u := by
  unfold len
  rw [Mirror.norm_scale,Int.cast_mul,Int.cast_pow,sqrt_mul (sq_nonneg _),
    sqrt_sq (by exact_mod_cast g)]

lemma cs (u v : Vec) : (dot u v:ℝ) ≤ len u*len v := by
  apply le_of_sq_le_sq _ (mul_nonneg (len_pos _) (len_pos _))
  rw [mul_pow,sq_len,sq_len]
  have h := length_sq (cross u v)
  have g : dot u v ^ 2 ≤ N u*N v := by
    simp only [N,dot,cross] at h ⊢
    linarith only [h]
  exact_mod_cast g

lemma len_plus (u v : Vec) : len (add u v) ≤ len u + len v := by
  apply le_of_sq_le_sq _ (add_nonneg (len_pos _) (len_pos _))
  have h : N (add u v)=N u+N v+2*dot u v := by simp only [N,add,dot];ring
  rw [sq_len,h,add_sq,sq_len,sq_len]
  push_cast
  linarith only [cs u v]

def Near (d e : ℕ) (u v : Vec) : Prop :=
  e * len u * len v ≤ d*(dot u v:ℝ)

lemma Near.flip (h : Near d e u v) : Near d e v u := by
  have h' : dot v u=dot u v := by unfold dot;ring
  unfold Near at *
  rwa [h',mul_right_comm]

lemma Near.plus (h : Near d e u v) (g : Near d e w v) : Near d e (add u w) v := by
  have a : dot (add u w) v = dot u v + dot w v := by simp only [dot,add];ring
  unfold Near at *
  rw [a,Int.cast_add]
  have b := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (len_plus u w) (Nat.cast_nonneg (α:=ℝ) e)) (len_pos v)
  linarith only [h,g,b]

lemma Near.scaled {k : ℤ} (h : Near d e u v) (g : 0≤k) :
    Near d e (sm k u) v := by
  have a : dot (sm k u) v=k*dot u v := by simp only [sm,dot];ring
  unfold Near at *
  rw [len_scale k g,a,Int.cast_mul]
  linarith only [mul_le_mul_of_nonneg_left h (show 0≤(k:ℝ) by exact_mod_cast g)]

lemma Near.unscale {k : ℤ} (h : Near d e (sm k u) v) (g : 0<k) : Near d e u v := by
  have a : dot (sm k u) v=k*dot u v := by simp only [sm,dot];ring
  unfold Near at *
  rw [len_scale k g.le,a,Int.cast_mul] at h
  apply le_of_mul_le_mul_left _ (show 0<(k:ℝ) by exact_mod_cast g)
  linarith only [h]

lemma close_near {a b : Num.Vec} (h : Num.closeRay d e a b=true) : Near d e (V a) (V b) := by
  obtain ⟨g,f⟩ := of_decide_eq_true h
  have k : 0≤(dot (V a) (V b):ℝ) := by exact_mod_cast g
  unfold Near
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,sq_len,sq_len]
  have t : (e:ℤ)^2*N (V a)*N (V b)≤((d:ℤ)*dot (V a) (V b))^2 := f
  exact_mod_cast t
#print axioms close_near

lemma cyclic_change {k : ℕ} (pos : 0<k) (f : ℕ → ℤ)
    (h : ∑ i ∈ range k, f i=0) :
    ∃ i<k, 0≤f i ∧ f ((i+1)%k)≤0 := by
  by_contra! bad
  obtain ⟨i,l,a⟩ : ∃ i<k,0≤f i := by
    by_contra! g
    have s := sum_neg (s:=range k) (f:=f) (fun i hi => g i (mem_range.mp hi))
      ⟨0,mem_range.mpr pos⟩
    omega
  have step (x : ℕ) (r : x<k) (y : ℕ) (b : x≤y) (c : y<k) (p : 0≤f x) :
      0≤f y := by
    induction y,b using Nat.le_induction with
    | base => exact p
    | succ y g ih =>
      have w := bad y (by omega) (ih (by omega))
      rw [Nat.mod_eq_of_lt c] at w
      exact w.le
  have z := bad (k-1) (by omega) (step i l (k-1) (by omega) (by omega) a)
  rw [Nat.sub_add_cancel pos,Nat.mod_self] at z
  have s := sum_pos' (s:=range k) (f:=f)
    (fun y hy => step 0 pos y (Nat.zero_le _) (mem_range.mp hy) z.le)
    ⟨0,mem_range.mpr pos,z⟩
  omega

def vol (x y z : Vec) := dot (cross x y) z

lemma volume_sum (f : ℕ → Num.Vec) (k : ℕ) (x y : Vec) :
    ∑ i ∈ range k,vol (V (f i)) x y=vol (V (Num.raysum f k)) x y := by
  induction k with
  | zero => simp [Num.raysum,vol,dot,cross,FanPrime.V]
  | succ k ih =>
    rw [sum_range_succ,ih]
    change _ = vol (add (V (Num.raysum f k)) (V (f k))) x y
    simp only [vol,add,cross,dot]
    ring

lemma near_sum {f : ℕ → Num.Vec} {k : ℕ} (a : ∀ i<k,Near d e (V (f i)) x) :
    Near d e (V (Num.raysum f k)) x := by
  induction k with
  | zero => simp [Num.raysum,Near,len,N,dot,FanPrime.V]
  | succ k ih =>
    have h : V (Num.raysum f (k+1))=add (V (Num.raysum f k)) (V (f k)) := rfl
    rw [h]
    exact (ih (fun i h => a i (Nat.lt_succ_of_lt h))).plus (a k (Nat.lt_succ_self _))

lemma split_ray (a b z v : Vec) : sm (vol a b z) v =
    add (add (sm (-vol b v z) a) (sm (vol a v z) b)) (sm (vol a b v) z) := by
  simp only [vol,cross,dot,add,sm,Vec.mk.injEq]
  constructor
  · ring
  constructor <;> ring

lemma double_cross (a b c x : Vec) :
    vol (cross a b) (cross b c) x=vol a b c*dot b x := by
  simp only [vol,cross,dot]
  ring

lemma near_self (u : Vec) (a : e≤d) : Near d e u u := by
  unfold Near
  rw [mul_assoc,← pow_two,sq_len]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast a)
    (show 0≤(N u:ℝ) by exact_mod_cast length_sq u)
#print axioms cyclic_change
#print axioms split_ray

lemma near_wedge {n w z k : ℕ}
    (h : Num.polygon n w z k d e=true)
    (a : ∀ i,0<dot (V (Num.facet n w z i)) v)
    (b : ∀ i<k,Near d e (V (Num.spoke n w z k i)) y) :
    Near d e v y := by
  let f := Num.spoke n w z k
  let c := V (Num.raysum f k)
  have g : ∑ i ∈ range k,vol (V (f i)) v c=0 := by
    rw [volume_sum]
    change vol c v c=0
    simp only [vol,cross,dot];ring
  rw [Num.polygon,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨i,hi,u,r⟩ := cyclic_change h.1 _ g
  let j := (i+1)%k
  have hj : j<k := Nat.mod_lt _ h.1
  have s := (Bool.and_eq_true_iff.mp (each h.2 hi)).1
  let m := fun i => V (Num.facet n w z i)
  have t : 0<dot (m j) c ∧ 0<vol (V (f i)) (V (f j)) c := of_decide_eq_true s
  have D : 0<vol (V (f i)) (V (f j)) v := by
    have eq (x : Vec) : vol (V (f i)) (V (f j)) x =
        vol (m i) (m j) (m ((j+1)%k))*dot (m j) x :=
      double_cross (m i) (m j) (m ((j+1)%k)) x
    have t' := t.2
    rw [eq] at t' ⊢
    exact mul_pos (pos_of_mul_pos_left t' t.1.le) (a j)
  apply Near.unscale _ t.2
  rw [split_ray]
  exact (((b i hi).scaled (neg_nonneg.mpr r)).plus ((b j hj).scaled u)).plus
    ((near_sum b).scaled D.le)

lemma polygon_near {n w z k : ℕ}
    (h : Num.polygon n w z k d e=true) (le : e≤d)
    (a : ∀ i,0<dot (V (Num.facet n w z i)) v)
    (b : ∀ i,0<dot (V (Num.facet n w z i)) y) : Near d e v y := by
  apply near_wedge h a
  intro i hi
  apply Near.flip
  apply near_wedge h b
  intro j hj
  have t := (Bool.and_eq_true_iff.mp h).2
  rcases lt_trichotomy i j with p|rfl|p
  · exact close_near (each (Bool.and_eq_true_iff.mp (each t hj)).2 p)
  · exact near_self _ le
  exact (close_near (each (Bool.and_eq_true_iff.mp (each t hi)).2 p)).flip

lemma near_distance {A B D : ℕ} (h : Near (2*A) (2*A-B) u v)
    (s : N u=D) (t : N v=D) :
    N (sub u v)*A≤(D:ℤ)*B := by
  have p : N (sub u v)=N u+N v-2*dot u v := by
    simp only [sub,N,dot];ring
  have eq : len v=len u := by simp only [len,s,t]
  unfold Near at h
  rw [eq,mul_assoc,←pow_two,sq_len,s] at h
  have g : ((2*A-B:ℕ):ℤ)*D≤((2*A:ℕ):ℤ)*dot u v := by exact_mod_cast h
  rw [p,s,t]
  have q : 2*(A:ℤ)-B≤((2*A-B:ℕ):ℤ) := by omega
  push_cast at g
  linarith only [g,mul_le_mul_of_nonneg_right q (Int.natCast_nonneg D)]
#print axioms near_distance
#print axioms polygon_near

variable {D E n w z k q h i l r a b : ℕ} {t : ℤ}
variable {H : Sky D t} {P Q : Walk D t}

lemma width (H : Sky D t) (poly : Num.polyTest n w z k q b h=true)
    (g : H.word n P=w) (u : H.word n Q=w) :
    N (P.diff Q 0)*Num.denom h ≤ (D:ℤ)*Num.numer n q b := by
  have good (R : Walk D t) (a : H.word n R=w) (j : ℕ) :
      0<dot (V (Num.facet n w z j)) (R.x 0) := by
    rw [Num.facet,← a]
    exact H.wall_pos _ _ _ (Nat.mod_lt _ (by positivity))
  apply near_distance (polygon_near (n:=n) (w:=w) (z:=z) (k:=k) poly (Nat.sub_le _ _)
    (good P g) (good Q u))
  · simpa only [N,dot,sq] using (P.fr 0).norm
  simpa only [N,dot,sq] using (Q.fr 0).norm

lemma spacing (dry : Dry D 199) (H : Sky D t)
    (yes : Num.allowed n (Num.marks n (H.word n P)) q l r=true)
    (g : P.Same Q (0-↑(l+a:ℕ)) (↑n+↑(r+a:ℕ)))
    (diff : P.x 0≠Q.x 0) :
    3^(n+(l+r+2*a)+2)*(Walk.cost D * (Num.factor q:ℤ)) ≤ N (P.diff Q 0) := by
  have s := Walk.separation dry H.ht g (i:=0) (by omega) (by omega) diff
  rw [show ((n:ℤ)+↑(r+a:ℕ)-(0-↑(l+a:ℕ))).toNat=n+(l+r+2*a) by omega] at s
  have c := (Walk.cost_pos D).le
  rcases s with s|⟨j,⟨p,u⟩,s⟩
  · refine le_trans ?_ s
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (by exact_mod_cast min_le_right (3^q:ℕ) 199) c) (by positivity)
  have d := ban (H:=H) (P:=P) yes
      (show P.Mirrors 0 n j from ⟨p,fun i f v => u i (by omega) (by omega)⟩)
  rw [show (0:ℤ)-↑(l+a:ℕ)+(↑n+↑(r+a:ℕ))=↑n+↑r-↑l by omega,pow_add _ _ (j-_).natAbs,
    mul_right_comm] at s
  rw [←mul_assoc]
  refine le_trans ?_ s
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by positivity) c)
  exact_mod_cast le_trans (min_le_left (3^q:ℕ) 199) (Nat.pow_le_pow_right (by decide) d)

structure Energy (D E : ℕ) : Prop where
  dry : Dry D 199
  big : 250000000000000≤E
  fixed : Walk.cost D*(E:ℤ)=4*D

lemma Energy.gap (W : Energy D E) (small : 128*E<Num.denom h*3^i)
    (scale : b+i≤l+r+2*a) :
    (D:ℤ)*Num.numer n q b <
      3^(n+(l+r+2*a)+2)*(Walk.cost D * (Num.factor q:ℤ))*Num.denom h := by
  have p : 0<(Num.factor q:ℤ) := by unfold Num.factor;positivity
  have c := Walk.cost_pos D
  have den : 0<(Num.denom h:ℤ) := by unfold Num.denom;positivity
  have small' : 128*(E:ℤ)<(Num.denom h:ℤ)*3^i := by exact_mod_cast small
  calc
    _ = (Walk.cost D*(Num.factor q:ℤ)*3^(n+b)*9)*(128*E) := by
      unfold Num.numer
      push_cast
      linear_combination -1152*(Num.factor q:ℤ)*3^(n+b)*W.fixed
    _ < (Walk.cost D*(Num.factor q:ℤ)*3^(n+b)*9)*((Num.denom h:ℤ)*3^i) :=
      mul_lt_mul_of_pos_left small' (by positivity)
    _ = 3^(n+(b+i)+2)*(Walk.cost D * (Num.factor q:ℤ))*Num.denom h := by
      simp only [pow_add];ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by decide) (by omega)) (by positivity)) den.le
#print axioms width
#print axioms spacing
#print axioms Energy.gap
end PowerEight.Fan.Arc
