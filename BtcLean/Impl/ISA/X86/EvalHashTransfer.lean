import BtcLean.Impl.ISA.X86.EvalHashReserve
import BtcLean.Impl.ISA.X86.EvalPayloadSpareSetup

/-!
  # The x86-64 HASH160 copy call

  The allocated payload goes into the unoccupied header. Its two
  cursors agree until the resolved bulk copy returns, and the upper
  limit is the allocation end.

  Checked claims:
  * The call supplies the local result as source, new allocation as
    destination and length 20, with the real +3032 return link.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Hash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {f : Flags} {r : Nat → Word}
  {base bias sp fs old stack script : Word} {s t : State}


open Eval.Payload (sparePrepared sparePrepared_frame)

private def transferPart := isa_region coreAMD64EvalScript 2969 63

/-- This fragment installs the new header and calls memmove through the PLT. -/
def transferCode := transferPart.val

/-- The transfer fragment is part of the mapped interpreter. -/
theorem transferCode_eq : transferCode = region coreAMD64EvalScript 2969 63 :=
  transferPart.property

/-- The interpreter installs an empty slot for a 20-byte allocation
and loads both source cursors before making the bulk call. -/
theorem transfer {slot ptr buf : Word}
    (mapped : Mapped base transferCode m) (exec : UserSpan p.executable base transferCode.size)
    (top : r 4 = sp) (bp : r 5 = sp + 1840) (dst : r 3 = slot)
    (len : r 13 = 20) (alloc : r 0 = ptr)
    (digest : Output.Header m (sp + 960#64) buf (buf + 20#64) (buf + 20#64))
    (frame : UserSpan p.readable sp 1848)
    (write : UserSpan p.writable slot 24) (apart : DisjointRead slot 24 sp 1848)
    (save : UserSpan p.writable (sp - 8) 8)
    (user : (base + -8191833).toNat < 2 ^ 47) :
    CheckedArrives p ⟨base + 0, r, f, m, fs⟩ (fun t =>
      t.pc = base + -8191833 ∧ t.fsBase = fs ∧ t.regs 4 = sp - 8 ∧
      t.regs 5 = sp + 1840 ∧ t.regs 12 = r 12 ∧ t.regs 3 = slot ∧
      t.regs 7 = ptr ∧ t.regs 6 = buf ∧ t.regs 2 = 20 ∧
      t.regs 13 = buf ∧ t.regs 14 = 20 ∧ t.regs 48 = r 48 ∧
      t.mem = storeLE 8 (sparePrepared m slot ptr 20) (sp - 8) (base + 63)) := by
  x86_block mapped
  simp only [dst, len, alloc, zeroAdd, BitVec.add_comm 20 ptr]
  have tail := Spend.xSlot (off := 16#64) (n := 8) write (by decide)
  refine ⟨tail, ?_⟩
  have a := Eval.mapStore (v := ptr + 20) mapped exec tail
  x86_block a
  simp only [dst, zeroAdd, addZero]
  refine ⟨by simpa using write.field 0 16 (by decide), ?_⟩
  have lo : UserSpan p.writable slot 8 := by simpa using write.field 0 8 (by decide)
  have b := Eval.mapStore (v := ptr) a exec lo
  have c := Eval.mapStore (v := ptr) b exec (Spend.xSlot (off := 8#64) (n := 8) write (by decide))
  x86_block c
  have finish := digest.2.1
  simp only [bp, zeroAdd, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd] at finish ⊢
  refine ⟨Spend.xSlot frame (by decide), Spend.xSlot frame (by decide), ?_⟩
  have fresh := sparePrepared_frame m slot ptr 20
  simp only [sparePrepared, BitVec.add_zero, show word 20 = 20 from rfl] at fresh
  rw [fresh _ _ (apart.field 968 8 (by decide)), fresh _ _ (apart.field 960 8 (by decide)),
    finish, digest.1, BitVec.add_comm buf, BitVec.add_sub_cancel, ite_eq_right (by decide)]
  x86_block c
  simp only [top]
  exact ⟨save, user, _, .refl, rfl, rfl, rfl, bp, rfl, dst, rfl, rfl, rfl, rfl, rfl, rfl,
    by simp only [sparePrepared, BitVec.add_zero]; rfl⟩

end BtcLean.Impl.ISA.X86.Eval.Hash
