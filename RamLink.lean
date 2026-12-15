import WeaveLink
import RamGate

namespace PowerEight.Fan.Lane.Weave.Ramified
open Grid (Fits sign_fit Split11 flipSign flip_act S U)
open Num.Ram

structure Lost (m t : ℤ) : Prop where
  ht : 0<t
  h3 : t%3≠0
  h5 : 5∣m
  h11 : Split11 m
  hi : 99*t^2 < m
  large : 11195 < m
  hb : ∀ v, Fits m t v → Blur t v

def Q (s : ℕ) := if minus s then flipSign (Grid.R11 s) else Grid.R11 s

theorem xq : ∀ d : Fin 3, ∀ s : Fin 12,
    trans d s < 3 ∧ descend d s < 12 ∧
    comp (Q (descend d s)) (X d) = comp (X (trans d s)) (Q s) ∧
    ∀ j : Fin 12, s≠j → descend d s≠descend d j := by decide +kernel

set_option maxHeartbeats 1000000 in
theorem yq : ∀ i : Fin 6, ∀ s : Fin 12,
    change5 i s < 6 ∧ change11 i s < 12 ∧
    comp (Q (change11 i s)) (Y i) = comp (Y (change5 i s)) (Q s) ∧
    ∀ j : Fin 12, s≠j → change11 i s≠change11 i j := by decide +kernel

theorem relations : ∀ s : Fin 12, back s<12 ∧ comp (Q (back s)) (Q s) = diag 121 ∧
    mirror s < 12 ∧ turn s < 12 ∧
    comp (Q (mirror s)) S = comp S (Q s) ∧ comp (Q (turn s)) U = comp U (Q s) ∧
    ∀ j : Fin 12, s≠j → mirror s≠mirror j ∧ turn s≠turn j := by decide +kernel

structure E (m t : ℤ) (s : ℕ) (v w : Vec) : Prop where
  lt : s<12
  rot : act (Q s) v=sm 11 w
  a : Fits m t v
  b : Fits m t w

variable {m t : ℤ} {v w z : Vec} {d i j s : ℕ}

lemma makeE (l : s<12) (h : Fits m t v) (e : act (Q s) v=sm 11 w) : E m t s v w := by
  refine ⟨l,e,h,?_⟩
  have f {u : Vec} (q : act (Grid.R11 s) v=sm 11 u) : Fits m t u :=
    Grid.transfer (p:=11) (i:=s) (.inr (.inr rfl)) l h q (by intro;contradiction)
  unfold Q at e
  split at e
  · rw [flip_act] at e
    have eq := congrArg (act S) e
    rw [twiceS,act_sm] at eq
    simpa only [twiceS] using (sign_fit (f eq)).1
  · exact f e

lemma obtainE (h : Fits m t v) (l : s<12) (f : Grid.Move 11 s v) : ∃ w, E m t s v w := by
  obtain ⟨w,hw⟩ := f
  change act (Grid.R11 s) v=sm 11 w at hw
  by_cases a : minus s
  · exact ⟨_,makeE l h (by rw [Q,if_pos a,flip_act,hw,act_sm])⟩
  exact ⟨w,makeE l h (by rw [Q,if_neg a,hw])⟩

lemma E.ret (h : E m t s v w) : E m t (back s) w v := by
  obtain ⟨l,p,_⟩ := relations ⟨s,h.lt⟩
  refine ⟨l,?_,h.b,h.a⟩
  have e := congrArg (fun M => act M v) p
  dsimp only at e
  rw [act_comp,h.rot,act_sm,diag_act] at e
  generalize act (Q (back s)) w=q at *
  cases q;simp only [sm,Vec.mk.injEq] at e ⊢;omega

lemma E.mir (h : E m t s v w) : E m t (mirror s) (act S v) (act S w) := by
  obtain ⟨_,_,l,_,e,_⟩ := relations ⟨s,h.lt⟩
  exact ⟨l,by rw [← act_comp,e,act_comp,h.rot,act_sm],(sign_fit h.a).1,(sign_fit h.b).1⟩

lemma E.rev (h : E m t s v w) : E m t (turn s) (act U v) (act U w) := by
  obtain ⟨_,_,_,l,_,e,_⟩ := relations ⟨s,h.lt⟩
  exact ⟨l,by rw [← act_comp,e,act_comp,h.rot,act_sm],(sign_fit h.a).2,(sign_fit h.b).2⟩

lemma squareH (h : H m t d v w) (k : E m t s v z) :
    ∃ y, E m t (descend d s) w y ∧ H m t (trans d s) z y := by
  obtain ⟨l,r,e,_⟩ := xq ⟨d,h.lt⟩ ⟨s,k.lt⟩
  have f := congrArg (fun M => act M v) e
  dsimp only at f
  rw [act_comp,act_comp,h.rot,k.rot,act_sm,act_sm] at f
  obtain ⟨y,a,b⟩ := Grid.coprime (p:=3) (q:=11) ⟨.inl rfl,.inr (.inr rfl),by decide⟩ f
  have c := makeE r h.b a
  exact ⟨y,c,l,b,k.b,c.b⟩

lemma squareV (h : V m t i v w) (k : E m t s v z) :
    ∃ y, E m t (change11 i s) w y ∧ V m t (change5 i s) z y := by
  obtain ⟨l,r,e,_⟩ := yq ⟨i,h.lt⟩ ⟨s,k.lt⟩
  have f := congrArg (fun M => act M v) e
  dsimp only at f
  rw [act_comp,act_comp,h.rot,k.rot,act_sm,act_sm] at f
  obtain ⟨y,a,b⟩ := Grid.coprime (p:=5) (q:=11) ⟨.inr (.inl rfl),.inr (.inr rfl),by decide⟩ f
  have c := makeE r h.b a
  exact ⟨y,c,l,b,k.b,c.b⟩

lemma firstV (h : Fits m t v) (hs : 5∣m) : ∃ i w, V m t i v w := by
  have pattern : ∀ x y z : Fin 5,
      let u : Vec := ⟨x.val,y.val,z.val⟩
      5 ∣ form u → ∃ j : Fin 6, Dvd 5 (act (r5 (j.val+1)) u) := by
    unfold Dvd;decide +kernel
  let u : Vec := ⟨v.x%5,v.y%5,v.z%5⟩
  have a : form u%5=form v%5 := by simp [u,form,Int.add_emod,Int.mul_emod,sq]
  have g : 5 ∣ form u := by rw [Int.dvd_iff_emod_eq_zero,a,h.1];exact Int.emod_eq_zero_of_dvd hs
  have A := pattern ⟨(v.x%5).toNat,by omega⟩ ⟨(v.y%5).toNat,by omega⟩ ⟨(v.z%5).toNat,by omega⟩
  simp only [Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide : (5:ℤ)≠0))] at A
  obtain ⟨i,k⟩ := A g
  have C : Along 5 v u := by
    refine ⟨1,?_⟩
    simp only [u,Fan.sub,sm,Dvd,one_mul]
    exact ⟨by omega,by omega,by omega⟩
  exact ⟨i.val,obtainV h i.isLt (Grid.pull (p:=5) (i:=i.val) C k)⟩

end PowerEight.Fan.Lane.Weave.Ramified

namespace PowerEight.Fan.Lane.Weave.Ramified
open Grid (Fits sign_fit S U)
open Num.Ram

structure Has (m t : ℤ) (k : Board) (v : Vec) : Prop where
  x : ∃ w, V m t k.i v w
  lo : k.s < k.t
  a : ∃ w, E m t k.s v w
  b : ∃ w, E m t k.t v w

def At (m t : ℤ) (c : Cell) (v : Vec) := Has m t c.k v ∧ ∃ w, Run (H m t) c.a v w
def Seen (m t : ℤ) (c : Cell) := ∃ v, At m t c v
def Real (m t : ℤ) (c : Cell) := ∃ v, Clean v ∧ At m t c v

variable {m t : ℤ} {d i s j : ℕ} {v w z : Vec} {k : Board} {c : Cell} {a : Word}

lemma has_sort (h : ∃ w, V m t i v w) (ne : s≠j)
    (p : ∃ w, E m t s v w) (q : ∃ w, E m t j v w) : Has m t (sort i s j) v := by
  unfold sort;split
  · exact ⟨h,by assumption,p,q⟩
  · exact ⟨h,by dsimp;omega,q,p⟩

lemma pair (g : Lost m t) (h : Fits m t v) :
    ∃ s j, s<j ∧ (∃ w, E m t s v w) ∧ ∃ w, E m t j v w := by
  have a : Grid.hit 11 (form v) := by rw [h.1]; exact g.h11
  obtain ⟨p,l,u,e,f⟩ := Grid.source (p:=11) (.inr rfl) a
  exact ⟨_,_,l,obtainE h (l.trans u) e,obtainE h u f⟩

lemma start (g : Lost m t) (h : Fits m t v) : ∃ k, Has m t k v := by
  obtain ⟨i,w,a⟩ := firstV h g.h5
  obtain ⟨s,j,l,e,f⟩ := pair g h
  exact ⟨⟨i,s,j⟩,⟨w,a⟩,l,e,f⟩

lemma Has.fit (e : Has m t k v) : Fits m t v := e.x.choose_spec.a

lemma Has.move (h : Has m t k v) (e : H m t d v w) : Has m t (go d k) w := by
  obtain ⟨⟨_,p⟩,l,⟨_,q⟩,_,r⟩ := h
  obtain ⟨x,f,_⟩ := cross e p
  obtain ⟨y,b,_⟩ := squareH e q
  obtain ⟨z,c,_⟩ := squareH e r
  have ne : (⟨k.s,q.lt⟩:Fin 12)≠⟨k.t,r.lt⟩ := fun h => l.ne (congrArg Fin.val h)
  exact has_sort ⟨x,f⟩ ((xq ⟨_,e.lt⟩ ⟨_,q.lt⟩).2.2.2 ⟨_,r.lt⟩ ne) ⟨y,b⟩ ⟨z,c⟩

lemma Has.walk (h : Has m t k v) (f : Run (H m t) a v w) : Has m t (last a k) w := by
  induction f generalizing k with
  | nil => exact h
  | cons e _ ih => exact ih (h.move e)

lemma Has.symm (h : Has m t k v) :
    Has m t (mir k) (act S v) ∧ Has m t (rev k) (act U v) := by
  obtain ⟨⟨_,p⟩,l,⟨_,q⟩,_,r⟩ := h
  have ne : (⟨k.s,q.lt⟩:Fin 12)≠⟨k.t,r.lt⟩ := fun h => l.ne (congrArg Fin.val h)
  obtain ⟨_,_,_,_,_,_,j⟩ := relations ⟨_,q.lt⟩
  have d := j ⟨_,r.lt⟩ ne
  exact ⟨has_sort ⟨_,p.mir⟩ d.1 ⟨_,q.mir⟩ ⟨_,r.mir⟩,
    has_sort ⟨_,p.turn⟩ d.2 ⟨_,q.rev⟩ ⟨_,r.rev⟩⟩

lemma Has.side (h : Has m t k v) (e : V m t k.i v w) : Has m t (Num.Ram.side k) w := by
  obtain ⟨_,l,⟨_,q⟩,_,r⟩ := h
  obtain ⟨x,b,_⟩ := squareV e q
  obtain ⟨y,c,_⟩ := squareV e r
  have ne : (⟨k.s,q.lt⟩:Fin 12)≠⟨k.t,r.lt⟩ := fun h => l.ne (congrArg Fin.val h)
  exact has_sort ⟨_,e.back⟩ ((yq ⟨_,e.lt⟩ ⟨_,q.lt⟩).2.2.2 ⟨_,r.lt⟩ ne) ⟨x,b⟩ ⟨y,c⟩

lemma Seen.mirror (h : Seen m t c) : Seen m t c.mir := by
  obtain ⟨v,p,w,a⟩ := h
  exact ⟨_,p.symm.1,_,a.map H.mir⟩

lemma Seen.reverse (h : Seen m t c) : Seen m t c.rev := by
  obtain ⟨v,p,w,a⟩ := h
  exact ⟨_,(p.walk a).symm.2,_,a.Hturn⟩

lemma Seen.cross (h : Seen m t c) : Seen m t c.side := by
  obtain ⟨v,p,w,a⟩ := h
  obtain ⟨x,f⟩ := p.x
  obtain ⟨z,r⟩ := a.colStep f
  exact ⟨_,p.side f,z,by simpa only [Cell.side,Num.col_ok] using r⟩

lemma Seen.sym (h : Seen m t c) (r : ℕ) : Seen m t (c.sym r) := by
  unfold Cell.sym
  split_ifs <;> first | exact h | exact h.mirror | exact h.reverse | exact h.cross |
    exact h.mirror.reverse | exact h.mirror.cross | exact h.reverse.cross | exact h.mirror.reverse.cross

lemma Seen.left (h : Seen m t c) : Seen m t c.left := by
  obtain ⟨v,p,w,a⟩ := h
  exact ⟨v,p,a.discard⟩

lemma At.right (h : At m t c v) (ne : c.a≠[]) :
    ∃ w, H m t (c.a.headD 0) v w ∧ At m t c.right w := by
  obtain ⟨p,w,a⟩ := h
  unfold Cell.right
  generalize c.a=l at *
  cases a with
  | nil => contradiction
  | cons e r => exact ⟨_,e,p.move e,_,r⟩

lemma At.append (h : At m t c v) (g : Lost m t) : ∃ d : Fin 3, At m t (c.append d) v := by
  obtain ⟨p,w,a⟩ := h
  obtain ⟨d,z,e⟩ := goH g.h3 (p.walk a).fit
  exact ⟨⟨d,e.lt⟩,p,_,a.snoc e⟩

lemma crossPath (f : Run (H m t) a v w) (e : E m t s v z) :
    ∃ u, Run (H m t) (switch11 s a) z u := by
  induction f generalizing s z with
  | nil => exact ⟨_,.nil _⟩
  | cons g _ ih =>
    obtain ⟨x,y,h⟩ := squareH g e
    obtain ⟨u,l⟩ := ih y
    exact ⟨u,.cons h l⟩

lemma Seen.pass (h : Seen m t c) (g : Lost m t) (hs : s=c.k.s ∨ s=c.k.t) :
    ∃ j : Fin 12, j.val≠back s ∧ Seen m t (c.pass s j) := by
  obtain ⟨v,p,w,a⟩ := h
  obtain ⟨x,r⟩ := p.x
  obtain ⟨u,f⟩ : ∃ u, E m t s v u := by rcases hs with rfl|rfl;exact p.a;exact p.b
  obtain ⟨_,_,l⟩ := squareV r f
  obtain ⟨i,j,e,⟨z,b⟩,y,w'⟩ := pair g f.b
  by_cases n : i=back s
  · have nj : back s≠j := by omega
    exact ⟨⟨j,w'.lt⟩,nj.symm,u,has_sort ⟨_,l⟩ nj ⟨_,f.ret⟩ ⟨_,w'⟩,crossPath a f⟩
  exact ⟨⟨i,b.lt⟩,n,u,has_sort ⟨_,l⟩ (Ne.symm n) ⟨_,f.ret⟩ ⟨_,b⟩,crossPath a f⟩

end PowerEight.Fan.Lane.Weave.Ramified

namespace PowerEight.Fan.Lane.Weave.Ramified
open Num.Ram
open Grid (Fits Valid)

def mat (A : Num.Mat) : Mat := ⟨convert A.a,convert A.b,convert A.c⟩
def getTest (a : Num.Test) : Grid.Test := ⟨a.1,convert a.2.1,convert a.2.2⟩

lemma matQ (s : ℕ) : mat (Z s)=Q s := by
  have eq : mat (R11 s)=Grid.R11 s := by
    by_cases h : s<12
    · interval_cases s <;> rfl
    obtain ⟨q,rfl⟩ : ∃ q, s=q+12 := ⟨s-12,by omega⟩
    rfl
  unfold Z Q
  split
  · rw [← eq];rfl
  exact eq

lemma matX (d : ℕ) : mat (Num.X d)=X d := by rw [Check.hmat];rfl
lemma matY (i : ℕ) : mat (Num.Y i)=Y i := by rw [Check.vmat];rfl
lemma product (A B : Num.Mat) : mat (Num.comp A B)=comp (mat A) (mat B) := rfl

variable {m t r : ℤ} {u v w : Vec} {k : Board} {F : Num.Mat} {s : ℕ}

lemma point_ok (g : Lost m t) (h : Fits m t v)
    (p : 0<r) (a : act (mat F) u=sm r v) :
    Valid (3*t) u (getTest (Num.Ram.point r F)) := by
  have ax : dot (mat F).a u=r*v.x := congrArg Vec.x a
  have ay : dot (mat F).b u=r*v.y := congrArg Vec.y a
  change Valid (3*t) u (r,sm 3 (mat F).a,sm 3 (mat F).b)
  simp only [Valid,dot_sm,ax,ay]
  refine ⟨by omega,?_⟩
  rcases g.hb v h with e|⟨e,q⟩
  · left;linarith only [mul_lt_mul_of_pos_left e p]
  right
  constructor
  · linarith only [mul_lt_mul_of_pos_left e p]
  · linarith only [mul_lt_mul_of_pos_left q p]

lemma both_ok (g : Lost m t) {i : ℕ} (h : V m t i v w)
    (f : ∃ z, E m t s v z) (p : 0<r) (a : act (mat F) u=sm r v) :
    Valid (3*t) u (getTest (Num.Ram.point (11*r) (Num.comp (Z s) F))) ∧
    Valid (3*t) u
      (getTest (Num.Ram.point (55*r) (Num.comp (Z (change11 i s)) (Num.comp (Num.Y i) F)))) := by
  obtain ⟨z,l⟩ := f
  obtain ⟨y,b,_⟩ := squareV h l
  constructor
  · apply point_ok g l.b (by positivity)
    rw [product,matQ]
    exact Grid.append_step a l.rot
  · apply point_ok g b.b (by positivity)
    rw [product,product,matQ,matY,show 55*r=11*(5*r) by ring]
    exact Grid.append_step (Grid.append_step a h.rot) b.rot

lemma six_ok (g : Lost m t) (h : Has m t k v)
    (p : 0<r) (a : act (mat F) u=sm r v) :
    ∀ x ∈ six k r F, Valid (3*t) u (getTest x) := by
  obtain ⟨w,z⟩ := h.x
  obtain ⟨c,d⟩ := both_ok g z h.a p a
  obtain ⟨e,f⟩ := both_ok g z h.b p a
  simp only [six,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  refine ⟨point_ok g z.a p a,?_,c,d,e,f⟩
  apply point_ok g z.b (by positivity)
  rw [product,matY]
  exact Grid.append_step a z.rot

lemma strip_ok (g : Lost m t) (h : Has m t k v) {a : Word}
    (l : Run (H m t) a v w) (p : 0<r) (z : act (mat F) u=sm r v) :
    ∀ x ∈ strip a k r F, Valid (3*t) u (getTest x) := by
  induction l generalizing k r F with
  | nil => exact six_ok g h p z
  | cons e _ ih =>
    rw [strip,List.forall_mem_append]
    refine ⟨six_ok g h p z,ih (h.move e) (by positivity) ?_⟩
    rw [product,matX]
    exact Grid.append_step z e.rot

theorem reject (g : Lost m t) {c : Cell} (a : Seen m t c) {n : ℕ}
    (e : verify c n=true) : False := by
  obtain ⟨v,h,w,p⟩ := a
  let L := strip c.a c.k 1 (Num.diag 1)
  have pos : 0<3*t := by have := g.ht;omega
  have hi : Check.Enough (3*t) (sm 224 v) := by
    have b := h.fit.1
    simp only [Check.Enough,form,sm] at b ⊢
    linarith only [g.hi,b]
  have all : ∀ x∈ L.map getTest, Valid (3*t) v x := by
    intro x hx
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hx
    exact strip_ok g h p (by decide : (0:ℤ)<1) (F:=Num.diag 1) (diag_act _ _) z hz
  have fog : Grid.Valid (3*t) v Grid.fallback := by
    have b := g.hb v h.fit
    simp only [Blur] at b
    simp [Grid.Valid,Grid.fallback,Grid.unitA,Grid.unitB,dot]
    omega
  let wide := fun u : Mat => Mat.mk (sm 224 u.a) (sm 224 u.b) (sm 224 u.c)
  have ok : Check.scan (L.map getTest) (Grid.dirs.map wide) n ≠ 0 := by
    rw [← Check.pull_scan,List.map_map,show Check.test ∘ getTest=id by rfl,List.map_id]
    have z : Num.scan L (Num.dirs.map scaled) n ≠ 0 := by simpa [verify,L] using e
    exact z
  obtain ⟨u,hu,b,y⟩ := Check.max_face pos hi
  refine (Check.scan_sound pos all fog _ n ok).2 (wide u) (List.mem_map_of_mem hu) ?_ ?_
  · simp only [wide,dot_sm,dot_right] at b ⊢
    exact b
  · simp only [Check.border,cons_iff,in_nil,wide,dot_sm,dot_add,dot_sub,dot_right,and_true] at y ⊢
    omega

end PowerEight.Fan.Lane.Weave.Ramified

namespace PowerEight.Fan.Lane.Weave.Ramified
open Num.Ram

variable {m t : ℤ} {i j n s : ℕ} {c u : Cell} {B : Catalog}

lemma same (e : eqCell c u = true) : c=u := by
  cases c;cases u;simpa [eqCell] using e

lemma shrink (h : Seen m t c) (e : matchCell B c n = true) :
    Seen m t (label B (idx n)) := by
  rw [← same e]
  exact h.sym _

def No (B : Catalog) (m t : ℤ) (i : ℕ) :=
  ∀ j, j < i → ¬Seen m t (label B j)

lemma reduced (f : No B m t i) (h : Seen m t c)
    (e : reduces B i c n = true) : False := by
  simp only [reduces,Bool.and_eq_true,Nat.blt_eq] at e
  exact f _ e.1 (shrink h e.2)

lemma fall (f : No B m t i) (g : Lost m t) (h : Seen m t c)
    (e : Num.Ram.triple B i c n = true) : False := by
  obtain ⟨v,h⟩ := h
  obtain ⟨d,z⟩ := h.append g
  exact reduced f ⟨v,z⟩ (Num.checkH e d)

lemma jump (f : No B m t i) (g : Lost m t) (h : Seen m t c)
    (l : s=c.k.s ∨ s=c.k.t) (e : twelve B i c s n = true) : False := by
  obtain ⟨d,k,b⟩ := h.pass g l
  unfold twelve at e
  exact reduced f b (of_decide_eq_true e d k)

theorem defect (reg : PassGeo indexGeo 0 2680) (g : Lost m t)
    (f : No B m t i) (h : Seen m t (label B i)) (e : exclude B i n = true) : False := by
  simp only [exclude] at e
  split at e
  · simp only [Bool.and_eq_true,Nat.blt_eq,beq_iff_eq] at e
    unfold label at h
    rw [e.2] at h
    obtain ⟨w,p⟩ := reg _ e.1
    rw [Nat.zero_add] at p
    exact reject g h p
  split at e
  · exact fall f g h e
  split at e
  · exact fall f g h.reverse e
  split at e
  · exact jump f g h (.inl rfl) e
  split at e
  · exact jump f g h (.inr rfl) e
  split at e
  · exact reduced f h.left e
  rw [Bool.and_eq_true] at e
  obtain ⟨v,h⟩ := h
  obtain ⟨w,_,z⟩ := h.right (by simpa using e.1)
  exact reduced f ⟨w,z⟩ e.2

lemma lower (reg : PassGeo indexGeo 0 2680) (check : Approved B 0 23611) (g : Lost m t) :
    No B m t 19367 := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro l h
    obtain ⟨n,e⟩ := check i (by omega)
    rw [Nat.zero_add,inspect,if_pos l] at e
    exact defect reg g (fun j u => ih j u (u.trans l)) h e

def active (B : Catalog) (m t : ℤ) (x v : Vec) : Prop :=
  ∃ i, 19367 ≤ i ∧ i < 20215 ∧ x=convert (ax B i) ∧ Clean v ∧ At m t (label B i) v

lemma getSpin (check : Approved B 0 23611) (l : 19367 ≤ i) (r : i < 20215) :
    ∃ n, spin B i n = true := by
  obtain ⟨n,e⟩ := check i (by omega)
  rw [Nat.zero_add,inspect,if_neg (not_lt.mpr l),if_pos r] at e
  exact ⟨n,e⟩

lemma perpetual (check : Approved B 0 23611) (g : Lost m t) (f : No B m t 19367)
    (l : 19367 ≤ i) (r : i < 20215) (h : Real m t (label B i)) :
    Follows m t 11195 (active B m t) := by
  refine ⟨?_,?_,?_⟩
  · obtain ⟨v,c,z⟩ := h
    exact ⟨_,v,i,l,r,rfl,c,z⟩
  · rintro _ v ⟨j,k,p,rfl,c,z⟩
    obtain ⟨n,e⟩ := getSpin check k p
    simp only [spin,Bool.and_eq_true,decide_eq_true_eq] at e
    exact ⟨e.1.1.2,e.1.2,c,z.1.fit.1⟩
  · rintro _ v ⟨j,k,p,rfl,c,z⟩
    obtain ⟨n,e⟩ := getSpin check k p
    simp only [spin,Bool.and_eq_true,decide_eq_true_eq] at e
    obtain ⟨d,y⟩ := z.append g
    have s := Num.checkH e.2 d
    simp only [transit] at s
    split at s
    · rename_i l
      exact (f _ l (shrink ⟨v,y⟩ s)).elim
    · rename_i l
      simp only [Bool.and_eq_true,Nat.blt_eq,decide_eq_true_eq] at s
      obtain ⟨w,a,b⟩ := y.right (by simp [Cell.append])
      have ne : (label B j).a≠[] := by simpa using e.1.1.1
      have eq : ((label B j).append d).a.headD 0=(label B j).a.headD 0 := by
        unfold Cell.append;dsimp only
        generalize (label B j).a=digs at *
        cases digs <;> first | contradiction | rfl
      rw [eq] at a
      refine ⟨_,_,_,a,Num.carry_num s.2,_,Nat.le_of_not_lt l,s.1.1,rfl,a.clean g.h3 c,?_⟩
      rw [← same s.1.2]
      exact b

theorem no_real (reg : PassGeo indexGeo 0 2680) (check : Approved B 0 23611) (g : Lost m t) :
    ∀ i, i<23611 → ¬Real m t (label B i) := by
  have f := lower reg check g
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi h
    by_cases l : i<19367
    · obtain ⟨v,_,b⟩ := h
      exact f _ l ⟨v,b⟩
    by_cases r : i<20215
    · exact no_follow (perpetual check g f (not_lt.mp l) r h) g.large
    obtain ⟨n,e⟩ := check i hi
    rw [Nat.zero_add,inspect,if_neg l,if_neg r] at e
    obtain ⟨v,c,h⟩ := h
    obtain ⟨d,b⟩ := h.append g
    have a := Num.checkH e d
    simp only [treeStep] at a
    split at a
    · rename_i small
      exact f _ small (shrink ⟨v,b⟩ a)
    · simp only [Bool.and_eq_true,Nat.blt_eq] at a
      exact ih _ a.1 (a.1.trans hi) ⟨v,c,by rw [← same a.2];exact b⟩

theorem impossible (reg : PassGeo indexGeo 0 2680) (check : Approved B 0 23611) (first : Initial B)
    (g : Lost m t) {v : Vec} (h : Grid.Fits m t v) (c : Clean v) : False := by
  obtain ⟨k,a⟩ := start g h
  obtain ⟨_,l,b⟩ := first ⟨k.i,a.x.choose_spec.lt⟩ ⟨k.s,a.a.choose_spec.lt⟩ ⟨k.t,a.b.choose_spec.lt⟩ a.lo
  apply no_real reg check g _ l
  rw [b]
  exact ⟨v,c,a,_,.nil _⟩

end PowerEight.Fan.Lane.Weave.Ramified

namespace PowerEight.Fan.Lane.Weave.Ramified
open Num.Ram

theorem ram_cone {B : Catalog}
    (reg : PassGeo indexGeo 0 2680) (check : Approved B 0 23611) (first : Initial B)
    (three : Three) {n : ℕ} {t : ℤ} (ho : n%2=1) (ht : 0<t) (h3 : t%3≠0)
    (h5 : 5 ∣ 6*(n:ℤ)-t^2) (h11 : Grid.Split11 (6*(n:ℤ)-t^2))
    (hn : 100000000 ≤ n) (hi : 100*t^2 < 6*(n:ℤ)) : Cone n t := by
  by_contra bad
  let m := 6*(n:ℤ)-t^2
  have g : Lost m t :=
    ⟨ht,h3,h5,h11,by unfold m;omega,by unfold m;omega,fun _ e => failing ht bad e.1 e.2⟩
  have hh : 0 < m := by have := g.large;omega
  have hm : m%3=2 := by have := sq_three t;unfold m;omega
  have hf : m%4=1 ∨ m%4=2 := by have := sq_four t;unfold m;omega
  obtain ⟨v,c,e,y⟩ := Lane.init (t:= -t) three (by omega) hh hm hf
  exact impossible reg check first g (v:=v) ⟨e,by omega⟩ c

#print axioms ram_cone
end PowerEight.Fan.Lane.Weave.Ramified
