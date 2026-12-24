import Target
import Table
import Exist

theorem wishpool_solution : wishpool_target_prop := by
  have h := Delta.values Hex.rules
  obtain ⟨a,b,c⟩ := Delta.examples h Delta.beginning
  exact ⟨Hex.path,Hex.rules,h,a,b,c,Delta.adjacent⟩
