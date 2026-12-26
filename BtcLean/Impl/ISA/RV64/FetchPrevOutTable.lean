import BtcLean.Impl.ISA.LegacyImages
import BtcLean.Impl.ISA.ProgramImages
import BtcLean.Impl.ISA.RV64.EngineStackCall

/-!
  # The table of the RV64 output lookup

  With a fetcher, fetchInputPrevOut asks the Go runtime for a table with one
  pointer for each input.

  Checked claims:
  * The module contains no theorem.
-/

namespace BtcLean.Impl.ISA.RV64.FetchPrevOut

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.RV64.NewEngine (Allocated)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The bytes of the frame at `sp` that the function reads again after a call.
The words between them hold arguments and scratch data. -/
def Held (sp x : Word) : Prop := (x - sp).toNat < 8 ∨ 96 ≤ (x - sp).toNat ∧ (x - sp).toNat < 168

/-- The call of makeslice for a table of `n` pointers. -/
structure TableCall (p : Permissions) (sp g n : Word) (s : State) : Prop where
  /-- The entry of makeslice. -/
  pc : s.pc = btcdRV64MakeSliceBase
  /-- The return link. -/
  link : s.regs 1 = btcdRV64FetchInputPrevOutBase + 86
  /-- The stack pointer. -/
  stack : s.regs 2 = sp
  /-- The goroutine. -/
  thread : s.regs 27 = g
  /-- The type of the entries. -/
  type : s.regs 10 = btcdRV64TxOutPointerTypeBase
  /-- The length and the capacity. -/
  size : s.regs 11 = n ∧ s.regs 12 = n
  /-- The linked allocator. -/
  code : Mapped btcdRV64MakeSliceBase btcdRV64MakeSlice s.mem ∧
    TextAccess p btcdRV64MakeSliceBase btcdRV64MakeSlice.size
  /-- The linked type. -/
  entry : Mapped btcdRV64TxOutPointerTypeBase btcdRV64TxOutPointerType s.mem ∧
    Span p.readable btcdRV64TxOutPointerTypeBase btcdRV64TxOutPointerType.size

/-- The runtime returns a fresh table and keeps the live bytes. -/
def GivesTable (p : Permissions) (live : Word → Prop) (respond : State → Option State)
    (start : State) (sp g n : Word) : Prop :=
  ∀ s, CheckedTrace p start s → TableCall p sp g n s →
    ∃ t, respond s = some t ∧ Next.Resumes live s t ∧
      Allocated p live sp (t.regs 10) (8 * n.toNat)

/-- The trace from `start` to `stop` with the call of the runtime, which
returned the table `q`. -/
def ViaTable (p : Permissions) (live : Word → Prop) (respond : State → Option State)
    (sp g n q : Word) (start stop : State) : Prop :=
  ∃ s t, CheckedTrace p start s ∧ TableCall p sp g n s ∧ respond s = some t ∧
    Next.Resumes live s t ∧ t.regs 10 = q ∧ Allocated p live sp q (8 * n.toNat) ∧
    CheckedTrace p t stop

end BtcLean.Impl.ISA.RV64.FetchPrevOut
