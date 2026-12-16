import BtcLean.Impl.ISA.X86.ExecuteSerializerClear

/-!
  # The channel load and nonblocking receive

  Checked claims:
  * BX reads the pool from its installed global. AX points
    to a zeroed slice and the checked call pushes the +120 link.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)

set_option maxRecDepth 32768

variable {p : Permissions} {m : Memory} {r : Nat → Word} {f : Flags}
  {sp vm fs main ptr len capacity : Word} {d : Nat}

private theorem zeroAdd (x : Word) : 0 + x = x := BitVec.zero_add x

/-- The encoder clears each word of the incoming slice before
entering the nonblocking receive with a link to its flag test. -/
def serializerReceiveMem (m : Memory) (sp : Word) : Memory :=
  storeLE 8 (clearPair (storeLE 8 m (sp + 120) 0) sp 128) (sp - 8)
    (btcdAMD64TxEncodeBase + 120)

/-- The pool word and local destination come from the reached frame.
The actual receive gets both arguments and a known return address. -/
theorem serializerReceive
    (mapped : Mapped btcdAMD64TxEncodeBase btcdAMD64TxEncode m)
    (ex : UserSpan p.executable btcdAMD64TxEncodeBase btcdAMD64TxEncode.size)
    (write : UserSpan p.writable sp 200) (push : UserSpan p.writable (sp - 8) 8)
    (read : UserSpan p.readable btcdAMD64BinarySerializer 8)
    (top : r 4 = sp) (lo : r 46 = 0) (hi : r 47 = 0) :
    CheckedArrives p ⟨btcdAMD64TxEncodeBase + 85, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64SelectRecvBase ∧
      t.regs 4 = sp - 8 ∧ t.regs 5 = r 5 ∧ t.regs 14 = r 14 ∧ t.fsBase = fs ∧
      t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧ t.regs 0 = sp + 120 ∧
      t.regs 3 = readLE m btcdAMD64BinarySerializer 8 ∧ t.mem = serializerReceiveMem m sp) := by
  have safe := missesText write ex
  x86_block mapped
  simp only [top, zeroAdd]
  refine ⟨read, Spend.xSlot write (by decide), ?_⟩
  have low := mapped.afterStore 8 0 (safe.storeField 120 8 (by decide))
  x86_block low
  simp only [top, zeroAdd, lo, hi]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have full := (low.afterStore 8 0 (safe.storeField 128 8 (by decide))).afterStore
    8 0 (safe.storeField 136 8 (by decide))
  x86_block full
  simp only [top, zeroAdd]
  exact ⟨push, by dsimp only; decide, _, .refl, rfl, rfl, rfl, rfl, rfl, lo, hi, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Execute
