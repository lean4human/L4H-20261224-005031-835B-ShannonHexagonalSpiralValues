import Target
namespace Delta
def Reads (s : String) (a b c d : ℕ) (ys : List ℕ) : Prop :=
  s.toList.foldl hexRead (a,b,[]) = (c,d,ys.reverse)

theorem raw (l : List Char) (a b c d : ℕ) (ys : List ℕ)
    (h : l.foldl hexRead (a,b,[]) = (c,d,ys.reverse)) :
    Reads (String.ofList l) a b c d ys := by
  unfold Reads
  rw [String.toList_ofList,h]

def add (s : ℕ × ℕ × List ℕ) (ys : List ℕ) := (s.1,s.2.1,s.2.2 ++ ys)

theorem continueRead (l : List Char) (s : ℕ × ℕ × List ℕ) (ys : List ℕ) :
    l.foldl hexRead (add s ys) = add (l.foldl hexRead s) ys := by
  induction l generalizing s with
  | nil => rfl
  | cons c l ih =>
    have step : hexRead (add s ys) c = add (hexRead s c) ys := by
      rcases s with ⟨a,b,r⟩
      simp only [add,hexRead]
      split <;> rfl
    rw [List.foldl_cons,List.foldl_cons,step,ih]

theorem run {s : String} {a b c d : ℕ} {xs : List ℕ} (h : Reads s a b c d xs)
    (ys : List ℕ) :
    s.toList.foldl hexRead (a,b,ys) = (c,d,xs.reverse ++ ys) := by
  have t := continueRead s.toList (a,b,[]) ys
  unfold Reads at h
  rw [h] at t
  exact t
end Delta
