import Tall
namespace PowerEight
namespace Fan.Sieve
structure Mark where
  r : ℕ
  axis : Vec
  coeff : Vec

def Mark.OK (M : Mark) :=
  dot M.axis M.coeff=1 ∧ (N M.axis ≤ 1000000)

instance (M : Mark) : Decidable M.OK := by unfold Mark.OK;infer_instance

def Test (A : Atlas) (rs : List (ℕ × ℕ × ℕ)) (lab : ℕ → Fin 3 → Mark)
    (q : ℕ) (d e : Fin 3) :=
  let q' := A.next q d
  let q'' := A.next q' e
  let B := lab q d
  let C := lab q' e
  B.r ≤ C.r →
  (q,3,3) ∉ rs → (q',3,3) ∉ rs → (q'',3,3) ∉ rs →
  (q,d.val,3) ∉ rs → (q',e.val,3) ∉ rs → (q,d.val,e.val) ∉ rs →
  B.r=C.r ∧ B.OK ∧ act (tr3 d.val) B.axis=sm 3 C.axis

set_option synthInstance.maxSize 2048 in
instance (A : Atlas) (rs : List (ℕ × ℕ × ℕ)) (lab : ℕ → Fin 3 → Mark)
    (q : ℕ) (d e : Fin 3) : Decidable (Test A rs lab q d e) := by
  unfold Test
  dsimp only
  infer_instance

end Fan.Sieve
namespace Fan.Sieve
structure Checked (A : Atlas) (rs : List (ℕ × ℕ × ℕ)) (lab : ℕ → Fin 3 → Mark) : Prop where
  sound : Sound A
  banned : Banned A rs
  check : ∀ q : Fin A.size, ∀ d e : Fin 3, Test A rs lab q.val d e

variable {A : Atlas} {rs : List (ℕ × ℕ × ℕ)} {lab : ℕ → Fin 3 → Mark}
         {m t : ℤ} {K : Vec → Prop}

lemma Checked.traverse (V : Checked A rs lab) (ht : t%3≠0) (no : AllBad m t)
    (st : Stable K) {q : ℕ} {d : Fin 3} {v : Vec} (g : Move A m t K q d v)
    (least : ∀ {i j s}, Move A m t K i j s → (lab q d).r ≤ (lab i j).r) :
    (lab q d).OK ∧ ∃ (w : Vec) (e : Fin 3),
      Move A m t K (A.next q d) e w ∧ (lab q d).r=(lab (A.next q d) e).r ∧
      act (tr3 d.val) v=sm 3 w ∧ act (tr3 d.val) (lab q d).axis=sm 3 (lab (A.next q d) e).axis := by
  obtain ⟨w,fw,hw⟩ := g.first
  obtain ⟨e,z,fz,hz⟩ := step ht fw
  have tw := g.tag.go V.sound d hw
  have tz := tw.go V.sound e hz
  have h : Move A m t K (A.next q d) e w := ⟨fw,st v w d g.keep hw,tw,z,fz,hz⟩
  have j : Joint A m t v q d e := ⟨g.f,g.tag,w,z,fw,fz,hw,hz⟩
  obtain ⟨a,b,c⟩ := j.accept V.sound no
  have ok {x y z : ℕ} (ha : Accept A x y z) : (x,y,z) ∉ rs :=
    fun hh => V.banned (x,y,z) hh ha
  have u : Accept A (A.next q d) 3 3 := ⟨w,no w fw,tw.block V.sound no fw⟩
  have l : Accept A (A.next (A.next q d) e) 3 3 := ⟨z,no z fz,tz.block V.sound no fz⟩
  have r : Accept A (A.next q d) e.val 3 := by
    refine ⟨w,no w fw,?_⟩
    rw [paths,dif_pos e.isLt]
    exact (tw.block V.sound no fw).join ((tz.block V.sound no fz).lift (no z fz) hz)
  have H := V.check ⟨q,g.tag.1⟩ d e (least h) (ok a) (ok u) (ok l) (ok b) (ok r) (ok c)
  exact ⟨H.2.1,w,e,h,H.1,hw,H.2.2⟩

theorem Checked.trapped (V : Checked A rs lab) (ht : t%3≠0) (no : AllBad m t)
    (st : Stable K) {q : ℕ} {v : Vec} (s : At A q v) (f : Fr m t v) (i : K v) :
    ∃ (x : ℤ) (u : Vec), (N u ≤ 1000000) ∧ Fr m t (sm x u) ∧ K (sm x u) := by
  classical
  obtain ⟨d,w,fw,h⟩ := step ht f
  let possible (r : ℕ) := ∃ q d v, Move A m t K q d v ∧ (lab q d).r=r
  have ex : ∃ r, possible r := ⟨_,q,d,v,⟨f,i,s,w,fw,h⟩,rfl⟩
  let n := Nat.find ex
  have walk {p j y} (g : Move A m t K p j y) (hn : (lab p j).r=n) :=
    V.traverse ht no st g (by
      intro a b c H
      rw [hn]
      exact Nat.find_min' ex (show possible (lab a b).r from ⟨a,b,c,H,rfl⟩))
  let P (y u : Vec) := ∃ p j, Move A m t K p j y ∧ (lab p j).r=n ∧ (lab p j).axis=u
  have go : Carries P := by
    rintro y _ ⟨p,j,g,hn,rfl⟩
    obtain ⟨_,z,e,k,he,hy,hz⟩ := walk g hn
    exact ⟨j,z,_,⟨_,_,k,he.symm.trans hn,rfl⟩,hy,hz⟩
  obtain ⟨p,j,y,g,hn⟩ := Nat.find_spec ex
  have ok := (walk g hn).1
  have eq := parallel go (show P y (lab p j).axis from ⟨_,_,g,hn,rfl⟩) ok.1
  refine ⟨dot y (lab p j).coeff,_,ok.2,?_⟩
  rw [← eq]
  exact ⟨g.f,g.keep⟩

end Fan.Sieve
namespace Fan.Sieve
theorem Checked.cone {A : Atlas} {rs : List (ℕ × ℕ × ℕ)} {lab : ℕ → Fin 3 → Mark}
    (V : Checked A rs lab) {n : ℕ} {t : ℤ} (three : Three)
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
  obtain ⟨x,u,ok,g,_⟩ := V.trapped (K:=fun _ => True) ht3 no
    (fun _ _ _ _ _ => trivial) hq f trivial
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

#print axioms Checked.cone
end Fan.Sieve
end PowerEight
