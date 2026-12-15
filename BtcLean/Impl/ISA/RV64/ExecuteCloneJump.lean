import BtcLean.Impl.ISA.RV64.ExecuteCloneReserve

/-!
  # Reaching the RV64 transaction allocator

  Checked claims:
  * The trampoline preserves all three allocation arguments, link,
    goroutine, frame and memory until the mapped makeslice entry.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r : Nat → Word} {sp : Word}

/-- The allocator receives a specific element type and the original
record count for both length and capacity. -/
structure CloneRequest (sp ret kind : Word) (count : Nat) (t : State) : Prop where
  /-- The next instruction belongs to the linked allocator. -/
  pc : t.pc = btcdRV64MakeSliceBase
  /-- The continuation belongs to the transaction-copy routine. -/
  link : t.regs 1 = btcdRV64ShallowCopyTxBase + ret
  /-- The stack pointer is the copy frame. -/
  stack : t.regs 2 = sp
  /-- The goroutine pointer still refers to the initial guard. -/
  thread : t.regs 27 = 0x6000
  /-- The type argument is specific to the call. -/
  descriptor : t.regs 10 = kind
  /-- The length is the number of records. -/
  length : t.regs 11 = word count
  /-- The backing storage needs exactly this many records. -/
  capacity : t.regs 12 = word count
  /-- The method's actual text is present. -/
  mapped : Mapped btcdRV64MakeSliceBase btcdRV64MakeSlice t.mem
  /-- The mapped entry is executable. -/
  executable : TextAccess p btcdRV64MakeSliceBase btcdRV64MakeSlice.size

/-- Each caller reaches the same makeslice entry with its own arguments. -/
theorem cloneJump {live : Word → Prop} {old ret kind : Word} {n : Nat}
    (support : StackSetup p live old m)
    (link : r 1 = btcdRV64ShallowCopyTxBase + ret) (top : r 2 = sp) (thread : r 27 = 0x6000)
    (descriptor : r 10 = kind) (len : r 11 = word n) (cap : r 12 = word n) :
    CheckedArrives p ⟨btcdRV64MakeSliceTrampolineBase, r, m⟩
      (fun t => CloneRequest (p := p) sp ret kind n t ∧ t.mem = m) := by
  have mapped := support.jump.1
  have ex := support.jump.2.1
  rv_block mapped
  exact ⟨_, .refl, ⟨rfl, link, top, thread, descriptor, len, cap, support.allocator.1,
    support.allocator.2.1⟩, rfl⟩

end BtcLean.Impl.ISA.RV64.Execute
