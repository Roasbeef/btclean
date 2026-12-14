import BtcLean.Impl.ISA.X86.EvalSignatureSave

/-!
  # Core x86-64 measures the signature from its header

  The builder subtracts the pointers in its second argument. Its
  destination is an empty script and the canary occupies the stack
  word at +8.

  Checked claims:
  * The first comparison sees the signature's full byte length.
  * The first write preserves the blank script's size field.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Signature

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {m heap : Memory} {f : Flags} {r : Nat → Word}
  {base sp fs data array script guard : Word} {s t : State} {n : Nat}

/-- Subtracting the two actual bounds determines the signature size
without consulting the script to which it will be appended. -/
theorem measure (code : Mapped base coreAMD64BuildSignatureScript m)
    (ex : UserSpan p.executable base coreAMD64BuildSignatureScript.size)
    (rsp : r 4 = sp) (write : UserSpan p.writable sp 72)
    (first : r 7 = script) (second : r 6 = array)
    (slot : UserSpan p.readable array 16)
    (start : readLE m array 8 = data) (stop : readLE m (array + 8) 8 = data + word n)
    (canary : readLE m (fs + 40) 8 = guard)
    (access : UserSpan p.readable (fs + 40) 8)
    (size : UserSpan p.readable (script + 28) 4)
    (empty : readLE m (script + 28) 4 = 0)
    (apart : DisjointRead (sp + 8) 8 (script + 28) 4) :
    CheckedArrives p ⟨base + 24, r, f, m, fs⟩ (fun t =>
      t.pc = base + 50 ∧ t.fsBase = fs ∧ t.mem = storeLE 8 m (sp + 8) guard ∧
      t.regs 4 = sp ∧ t.regs 3 = r 3 ∧ t.regs 5 = r 5 ∧
      t.regs 7 = script ∧ t.regs 2 = word n ∧ t.regs 0 = 0) := by
  have len : data + word n - data = word n := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel]
  x86_block code
  simp only [zeroAdd, addZero, rsp, second, stop, start, len, canary]
  refine ⟨Spend.xSlot slot (by decide), ?_, access, Spend.xSlot write (by decide), ?_⟩
  · simpa using slot.field 0 8 (by decide)
  have saved := code.afterStore 8 guard ((Payload.textAway write ex).storeField 8 8 (by decide))
  x86_block saved 50
  simp only [first, zeroAdd]
  refine ⟨size, (ex.2 50 (by decide +kernel)).1, _, .refl,
    rfl, rfl, rfl, rsp, rfl, rfl, first, rfl, ?_⟩
  change ((readLE (storeLE 8 m (sp + 8) guard) (script + 28) 4).truncate 32).zeroExtend 64 = 0
  rw [apart.read_store, empty]
  rfl

end BtcLean.Impl.ISA.X86.Eval.Signature
