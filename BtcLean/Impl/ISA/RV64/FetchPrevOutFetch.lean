import BtcLean.Impl.ISA.RV64.FetchPrevOutTable

/-!
  # The call of the fetcher in the RV64 output lookup

  With a table in place, fetchInputPrevOut asks the fetcher for the output that
  the input spends.

  Checked claims:
  * The module contains no theorem.
-/

namespace BtcLean.Impl.ISA.RV64.FetchPrevOut

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The call of the method `method` of the fetcher `obj`. The outpoint has the
bytes at `row` in the memory `m`. -/
structure FetchCall (m : Memory) (sp g method obj row : Word) (s : State) : Prop where
  /-- The entry of the method. -/
  pc : s.pc = method &&& ~~~1
  /-- The return link. -/
  link : s.regs 1 = btcdRV64FetchInputPrevOutBase + 286
  /-- The stack pointer. -/
  stack : s.regs 2 = sp
  /-- The goroutine. -/
  thread : s.regs 27 = g
  /-- The fetcher. -/
  self : s.regs 10 = obj
  /-- The outpoint is on the stack. -/
  point : ∀ j < 36, s.mem (sp + 8 + word j) = m (row + word j)

/-- The fetcher returns the output `out` and keeps the live bytes. -/
def GivesOutput (p : Permissions) (live : Word → Prop) (respond : State → Option State)
    (m : Memory) (start : State) (sp g method obj row out : Word) : Prop :=
  ∀ s, CheckedTrace p start s → FetchCall m sp g method obj row s →
    ∃ t, respond s = some t ∧ Next.Resumes live s t ∧ t.regs 10 = out

/-- The trace from `start` to `stop` with the call of the fetcher. -/
def ViaFetch (p : Permissions) (live : Word → Prop) (respond : State → Option State)
    (m : Memory) (sp g method obj row out : Word) (start stop : State) : Prop :=
  ∃ s t, CheckedTrace p start s ∧ FetchCall m sp g method obj row s ∧ respond s = some t ∧
    Next.Resumes live s t ∧ t.regs 10 = out ∧ CheckedTrace p t stop

end BtcLean.Impl.ISA.RV64.FetchPrevOut
