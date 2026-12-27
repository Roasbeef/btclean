import BtcLean.Impl.ISA.LoopHeadless
import BtcLean.Impl.ISA.RV64.GrowRows
import BtcLean.Impl.ISA.RV64.MethodNeeds
import BtcLean.Impl.ISA.RV64.SetStackLongTable
import BtcLean.Impl.ISA.RV64.WitnessStartSettled

/-!
  # What verifyWitnessProgram needs for more than 1,000 items on RV64

  setStack can move the table of the main stack. Then it writes the header of this stack. So the
  other premises must not depend on the header.
-/

namespace BtcLean.Impl.ISA.RV64.WitnessStart

open BtcLean.Impl.ISA.Loop (Witnessed headless)
open BtcLean.Impl.ISA.RV64.Method (RowPrice StackNeeds)

/-- The premises of a call with any number of items. The runtime gets `d` bytes of stack to move
the table, and `rate` bytes pay for each item. -/
structure LongNeeds (A : Ask) (lib : Library) (e depth fee d rate : Nat) : Prop where
  /-- The table of the main stack is still the first one. -/
  three : A.G.rows = 1003
  /-- The code and the library. -/
  code : ∀ K m main rows, (∀ x, headless A.G.vm A.G.I x → K x ∧ m x = A.G.start x) →
    StartCode { A.G with I := K, start := m, main := main, rows := rows } lib e depth fee
  /-- The code of setStack and of its callees. -/
  needs : ∀ K m, (∀ x, headless A.G.vm A.G.I x → K x ∧ m x = A.G.start x) →
    StackNeeds A.G.p lib A.G.H K m
  /-- The witness. -/
  witness : Witnessed A.G.p (headless A.G.vm A.G.I) A.G.start A.wit A.items
  /-- The function may write the header. -/
  header : GoOwned A.G.p A.G.H ⟨A.f + Tokenizer.word 384, 384 + A.d, 48⟩ (headless A.G.vm A.G.I)
    (A.G.vm + 288) 24 A.G.start
  /-- The bound of the stack in the goroutine is no part of it. -/
  guard : Span (headless A.G.vm A.G.I) (A.G.g + 16) 8
  /-- The runtime can move the table. -/
  grows : GrowsRows A.G.p lib A.G.H d
  /-- The price of a longer table. -/
  price : RowPrice A.G.H rate
  /-- The stack covers setStack. -/
  deep : 360 ≤ A.d ∧ 112 + d ≤ A.d

end BtcLean.Impl.ISA.RV64.WitnessStart
