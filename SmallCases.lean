module

public import BlockCheck21
public import BlockCheck22
public import BlockCheck23
public import BlockCheck24
public import BlockCheck25
public import BlockCheck26
public import BlockCheck27
public import BlockCheck28
public import BlockCheck29
public import BlockCheck30
public import BlockCheck31
public import BlockCheck32
public import BlockCheck33
public import BlockCheck34
public import BlockCheck35
public import BlockCheck36
public import BlockCheck37
public import BlockCheck38

/-! # SmallCases: proof of Ballantine–Beck–Merca Conjecture 1(ii). -/

@[expose] public section
namespace Arxiv.«2408.13346»
theorem oddCount_three_ge_distinctCount_three_small (n : ℕ) (hlo:21≤n) (hhi:n≤38) : distinctCount 3 n≤oddCount 3 n := by
  interval_cases n
  · exact Block21.result
  · exact Block22.result
  · exact Block23.result
  · exact Block24.result
  · exact Block25.result
  · exact Block26.result
  · exact Block27.result
  · exact Block28.result
  · exact Block29.result
  · exact Block30.result
  · exact Block31.result
  · exact Block32.result
  · exact Block33.result
  · exact Block34.result
  · exact Block35.result
  · exact Block36.result
  · exact Block37.result
  · exact Block38.result
end Arxiv.«2408.13346»
#print axioms Arxiv.«2408.13346».oddCount_three_ge_distinctCount_three_small
