import Stride
import Data0
import Data1
import Data2
import Data3
import Data4
import Data5
namespace Delta
def table := vals0 ++ (vals1 ++ (vals2 ++ (vals3 ++ (vals4 ++ (vals5 ++ (vals6 ++ (vals7 ++ (vals8 ++ (vals9 ++ (vals10 ++ (vals11 ++ (vals12 ++ (vals13 ++ (vals14 ++ (vals15 ++ (vals16 ++ (vals17 ++ (vals18 ++ (vals19 ++ (vals20 ++ (vals21 ++ (vals22 ++ (vals23 ++ (vals24 ++ (vals25 ++ (vals26 ++ (vals27 ++ (vals28 ++ (vals29 ++ (vals30 ++ (vals31 ++ (vals32 ++ (vals33 ++ (vals34 ++ (vals35 ++ (vals36 ++ (vals37 ++ (vals38 ++ (vals39 ++ (vals40 ++ (vals41 ++ (vals42 ++ (vals43 ++ (vals44 ++ (vals45 ++ ([]))))))))))))))))))))))))))))))))))))))))))))))
theorem fromReads (s : String) (v : ℕ) (l : List ℕ) (h : Reads s 0 0 0 v l) :
    (s.toList.foldl hexRead (0,0,[])).2.2.reverse = l := by
  unfold Reads at h
  rw [h]
  exact List.reverse_reverse _

theorem decoded : hexTable = table := by
  have g : Batch blocks 0 0 0 22959 table :=
    consBatch read0 (
    consBatch read1 (
    consBatch read2 (
    consBatch read3 (
    consBatch read4 (
    consBatch read5 (
    consBatch read6 (
    consBatch read7 (
    consBatch read8 (
    consBatch read9 (
    consBatch read10 (
    consBatch read11 (
    consBatch read12 (
    consBatch read13 (
    consBatch read14 (
    consBatch read15 (
    consBatch read16 (
    consBatch read17 (
    consBatch read18 (
    consBatch read19 (
    consBatch read20 (
    consBatch read21 (
    consBatch read22 (
    consBatch read23 (
    consBatch read24 (
    consBatch read25 (
    consBatch read26 (
    consBatch read27 (
    consBatch read28 (
    consBatch read29 (
    consBatch read30 (
    consBatch read31 (
    consBatch read32 (
    consBatch read33 (
    consBatch read34 (
    consBatch read35 (
    consBatch read36 (
    consBatch read37 (
    consBatch read38 (
    consBatch read39 (
    consBatch read40 (
    consBatch read41 (
    consBatch read42 (
    consBatch read43 (
    consBatch read44 (
    consBatch read45 (
    emptyBatch 0 22959))))))))))))))))))))))))))))))))))))))))))))))
  exact fromReads hexDeltas 22959 table (ofBatch unpack g)
end Delta
