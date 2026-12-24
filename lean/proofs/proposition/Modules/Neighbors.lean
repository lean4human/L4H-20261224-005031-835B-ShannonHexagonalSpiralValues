import Index
namespace Hex

def delta : List Point := [(0,1),(-1,1),(-1,0),(0,-1),(1,-1),(1,0)]

def back (n : ℕ) (p : Point) :=
  (delta.map (fun z => index (p.1-z.1) (p.2-z.2))).filter (fun i => decide (i < n))

theorem back_iff (n j : ℕ) : j ∈ back n (hexPlace n) ↔ j < n ∧ hexTouch n j := by
  rw [back,List.mem_filter,decide_eq_true_eq,List.mem_map]
  constructor
  · rintro ⟨⟨⟨x,y⟩,mem,h⟩,lt⟩
    refine ⟨lt,?_⟩
    have t := idxInj (h.trans (atIndex j).symm)
    simp only [Prod.mk.injEq] at t
    have hx : (hexPlace n).1 - (hexPlace j).1 = x := by omega
    have hy : (hexPlace n).2 - (hexPlace j).2 = y := by omega
    simp only [hexTouch,hx,hy]
    exact mem
  · rintro ⟨lt,t⟩
    refine ⟨⟨((hexPlace n).1-(hexPlace j).1,(hexPlace n).2-(hexPlace j).2),t,?_⟩,lt⟩
    simp only [sub_sub_cancel,atIndex]

theorem placeSucc (n : ℕ) :
    hexPlace (n+1) = next (hexPlace n).1 (hexPlace n).2 := by
  rw [hexPlace]
  generalize hexPlace n = z
  cases z
  rfl
end Hex
