import BtcLean.Impl.ISA.LegacyImages
import BtcLean.Impl.ISA.ProgramImages
import BtcLean.Impl.ISA.X86.EngineStackCall

/-!
  # The table of the x86-64 output lookup

  With a fetcher, fetchInputPrevOut asks the Go runtime for a table with one
  pointer for each input.

  Checked claims:
  * The module contains no theorem.
-/

namespace BtcLean.Impl.ISA.X86.FetchPrevOut

open BtcLean.Impl.Btcd.RiscV (Word readLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.NewEngine (Allocated)
open BtcLean.Impl.ISA.SpendImages

/-- The bytes of the frame at `sp` that the function reads again after a call.
The words below them hold the return link, arguments and scratch data. -/
def Held (sp x : Word) : Prop := 96 ≤ (x - sp).toNat ∧ (x - sp).toNat < 160

/-- The call of makeslice for a table of `n` pointers. The return link is at `sp`. -/
structure TableCall (p : Permissions) (sp g fs n : Word) (s : State) : Prop where
  /-- The entry of makeslice. -/
  pc : s.pc = btcdAMD64MakeSliceBase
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
  link : UserSpan p.readable sp 8 ∧ readLE s.mem sp 8 = btcdAMD64FetchInputPrevOutBase + 125
  /-- The type of the entries. -/
  type : s.regs 0 = btcdAMD64TxOutPointerTypeBase
  /-- The length and the capacity. -/
  size : s.regs 3 = n ∧ s.regs 1 = n
  /-- The linked allocator. -/
  code : Mapped btcdAMD64MakeSliceBase btcdAMD64MakeSlice s.mem ∧
    UserSpan p.executable btcdAMD64MakeSliceBase btcdAMD64MakeSlice.size
  /-- The linked type. -/
  entry : Mapped btcdAMD64TxOutPointerTypeBase btcdAMD64TxOutPointerType s.mem ∧
    UserSpan p.readable btcdAMD64TxOutPointerTypeBase btcdAMD64TxOutPointerType.size

/-- The runtime returns a fresh table and keeps the live bytes. -/
def GivesTable (p : Permissions) (live : Word → Prop) (respond : State → Option State)
    (start : State) (sp g fs n : Word) : Prop :=
  ∀ s, CheckedTrace p start s → TableCall p sp g fs n s →
    ∃ t, respond s = some t ∧ Next.Resumes live s t ∧
      Allocated p live sp (t.regs 0) (8 * n.toNat)

/-- The trace from `start` to `stop` with the call of the runtime, which
returned the table `q`. -/
def ViaTable (p : Permissions) (live : Word → Prop) (respond : State → Option State)
    (sp g fs n q : Word) (start stop : State) : Prop :=
  ∃ s t, CheckedTrace p start s ∧ TableCall p sp g fs n s ∧ respond s = some t ∧
    Next.Resumes live s t ∧ t.regs 0 = q ∧ Allocated p live sp q (8 * n.toNat) ∧
    CheckedTrace p t stop

end BtcLean.Impl.ISA.X86.FetchPrevOut
