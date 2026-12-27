module

public import UpperSmart

/-! # UpperCount1_0: proof of Ballantine–Beck–Merca Conjecture 1(ii). -/

@[expose] public section
namespace UpperCert
open TripleFinite
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_1_49_1 : countSmart 1 49 1=1 := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c_1_75_1 : countSmart 1 75 1=1 := by decide
end UpperCert
