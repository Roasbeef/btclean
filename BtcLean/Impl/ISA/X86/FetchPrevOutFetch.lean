import BtcLean.Impl.ISA.X86.FetchPrevOutTable

/-!
  # The call of the fetcher in the x86-64 output lookup

  With a table in place, fetchInputPrevOut asks the fetcher for the output that
  the input spends.

  Checked claims:
  * The module contains no theorem.
-/

namespace BtcLean.Impl.ISA.X86.FetchPrevOut

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The call of the method `method` of the fetcher `obj`. The outpoint has the
bytes at `row` in the memory `m`. The return link is at `sp`. -/
structure FetchCall (p : Permissions) (m : Memory) (sp g fs method obj row : Word)
    (s : State) : Prop where
  /-- The entry of the method. -/
  pc : s.pc = method
  /-- The stack pointer. -/
  stack : s.regs 4 = sp
  /-- The base pointer. -/
  base : s.regs 5 = sp + 112
  /-- The goroutine. -/
  thread : s.regs 14 = g
  /-- The segment of the thread. -/
  segment : s.fsBase = fs
  /-- The register that Go keeps at zero. -/
  zero : s.regs 46 = 0 ∧ s.regs 47 = 0
  /-- The return link. -/
  link : UserSpan p.readable sp 8 ∧ readLE s.mem sp 8 = btcdAMD64FetchInputPrevOutBase + 250
  /-- The fetcher. -/
  self : s.regs 0 = obj
  /-- The outpoint is on the stack. -/
  point : ∀ j < 36, s.mem (sp + 8 + word j) = m (row + word j)

/-- The fetcher returns the output `out` and keeps the live bytes. -/
def GivesOutput (p : Permissions) (live : Word → Prop) (respond : State → Option State)
    (m : Memory) (start : State) (sp g fs method obj row out : Word) : Prop :=
  ∀ s, CheckedTrace p start s → FetchCall p m sp g fs method obj row s →
    ∃ t, respond s = some t ∧ Next.Resumes live s t ∧ t.regs 0 = out

/-- The trace from `start` to `stop` with the call of the fetcher. -/
def ViaFetch (p : Permissions) (live : Word → Prop) (respond : State → Option State)
    (m : Memory) (sp g fs method obj row out : Word) (start stop : State) : Prop :=
  ∃ s t, CheckedTrace p start s ∧ FetchCall p m sp g fs method obj row s ∧ respond s = some t ∧
    Next.Resumes live s t ∧ t.regs 0 = out ∧ CheckedTrace p t stop

end BtcLean.Impl.ISA.X86.FetchPrevOut
