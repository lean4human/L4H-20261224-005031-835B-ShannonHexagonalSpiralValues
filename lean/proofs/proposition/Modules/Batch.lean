import Reads
namespace Delta

def Batch (ss : List String) (a b c d : ℕ) (ys : List ℕ) : Prop :=
  (ss.map String.toList).flatten.foldl hexRead (a,b,[]) = (c,d,ys.reverse)

theorem consBatch {s : String} {ss : List String} {x y : List ℕ}
    {a b c d e f : ℕ} (h : Reads s a b c d x) (g : Batch ss c d e f y) :
    Batch (s::ss) a b e f (x++y) := by
  unfold Batch
  rw [List.map_cons,List.flatten_cons,List.foldl_append]
  unfold Reads at h
  rw [h,List.reverse_append]
  have r := continueRead (ss.map String.toList).flatten (c,d,[]) x.reverse
  unfold Batch at g
  rw [g] at r
  exact r

theorem emptyBatch (a b : ℕ) : Batch [] a b a b [] := by rfl

theorem ofBatch {s : String} {ss : List String} {a b c d : ℕ} {xs : List ℕ}
    (h : s.toList = (ss.map String.toList).flatten)
    (g : Batch ss a b c d xs) : Reads s a b c d xs := by
  unfold Reads
  rw [h]
  exact g
end Delta
