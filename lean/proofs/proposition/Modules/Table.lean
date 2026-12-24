import Finish
import Decoded
import Run0
import Run1
import Run2
import Run3
import Run4
import Run5
namespace Delta
def rest : List ℕ := vals0.tail ++ (vals1 ++ (vals2 ++ (vals3 ++ (vals4 ++ (vals5 ++ (vals6 ++ (vals7 ++ (vals8 ++ (vals9 ++ (vals10 ++ (vals11 ++ (vals12 ++ (vals13 ++ (vals14 ++ (vals15 ++ (vals16 ++ (vals17 ++ (vals18 ++ (vals19 ++ (vals20 ++ (vals21 ++ (vals22 ++ (vals23 ++ (vals24 ++ (vals25 ++ (vals26 ++ (vals27 ++ (vals28 ++ (vals29 ++ (vals30 ++ (vals31 ++ (vals32 ++ (vals33 ++ (vals34 ++ (vals35 ++ (vals36 ++ (vals37 ++ (vals38 ++ (vals39 ++ (vals40 ++ (vals41 ++ (vals42 ++ (vals43 ++ (vals44 ++ (vals45 ++ ([]))))))))))))))))))))))))))))))))))))))))))))))
theorem nilSeg (s : State) : Segment s [] s := by
  exact ⟨rfl,fun _ _ h => ⟨h,by simp⟩⟩
theorem allRows : Segment start rest edge20000 :=
  appendSeg group0 (appendSeg group1 (appendSeg group2 (appendSeg group3 (appendSeg group4 (appendSeg group5 (appendSeg group6 (appendSeg group7 (appendSeg group8 (appendSeg group9 (appendSeg group10 (appendSeg group11 (appendSeg group12 (appendSeg group13 (appendSeg group14 (appendSeg group15 (appendSeg group16 (appendSeg group17 (appendSeg group18 (appendSeg group19 (appendSeg group20 (appendSeg group21 (appendSeg group22 (appendSeg group23 (appendSeg group24 (appendSeg group25 (appendSeg group26 (appendSeg group27 (appendSeg group28 (appendSeg group29 (appendSeg group30 (appendSeg group31 (appendSeg group32 (appendSeg group33 (appendSeg group34 (appendSeg group35 (appendSeg group36 (appendSeg group37 (appendSeg group38 (appendSeg group39 (appendSeg group40 (appendSeg group41 (appendSeg group42 (appendSeg group43 (appendSeg group44 (appendSeg group45 ((nilSeg edge20000)))))))))))))))))))))))))))))))))))))))))))))))
theorem values {a : ℕ → ℕ} (g : hexRules a) :
    ∀ i : ℕ, i < 20000 → hexTable[i]? = some (a i) := by
  rw [decoded]
  exact finish rest edge20000 allRows rfl g
theorem beginning : ∃ tail : List ℕ, hexTable = 2::4::6::8::10::12::14::16::18::20::15::tail := by
  rw [decoded]
  exact ⟨table.drop 11, rfl⟩
end Delta
