import Forest
namespace PowerEight.Fan.Lane.Weave.Num

theorem chain (fn : Nat → Nat → Nat × Nat) {z e x t u y : Nat} {es : List Nat}
    (h : fn e z = (x,t)) (g : march fn es t = (y,u)) :
    march fn (e::es) z = (x+y,u) := by
  rw [march]
  simp only [h,g]

theorem noneLeft (fn : Nat → Nat → Nat × Nat) (z : Nat) : march fn [] z=(0,z) := by
  rw [march]

theorem forkR (C : Costs) (L R : Net) {j n w a b z i x y : Nat} (l : List Nat)
    (h : z%4=2) (g : z/4=i) (r : R.adj b=l)
    (p : march (fun e => tree C L R j (n+1) (extendArc n w (e%32)) a (e/32)) l i=(x,y)) :
    tree C L R (j+1) n w a b z=(x,y) := by
  rw [tree]
  simp only [h,g,r,p]

theorem forkL (C : Costs) (L R : Net) {j n w a b z i x y : Nat} (l : List Nat)
    (h : z%4=3) (g : z/4=i) (r : L.adj a=l)
    (p : march (fun e => tree C L R j (n+1) (growL w e) (e/32) b) l i=(x,y)) :
    tree C L R (j+1) n w a b z=(x,y) := by
  rw [tree]
  simp only [h,g,r,p]
end PowerEight.Fan.Lane.Weave.Num
