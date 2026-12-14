import BtcLean.Impl.ISA.X86.EvalHashState

/-!
  # Selecting the x86-64 SHA-256 input

  On returning from the SHA constructor the handler loads the
  copied key's first and end pointers from R13. The length passed
  to Write is the subtraction performed by the linked caller.

  Checked claims:
  * The call passes the context, key pointer and exact byte count.
  * The only write pushes the return link to EvalScript+9574.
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

private def writePiece := isa_region coreAMD64EvalScript 9555 19

/-- The linked instructions after SHA construction end in the Write call. -/
def writeCode := writePiece.val

/-- The region starts at the actual return address of the constructor. -/
theorem writeCode_eq : writeCode = region coreAMD64EvalScript 9555 19 := writePiece.property

/-- The linked call passes the copied key to Write. Its length is
the difference of the end and start pointers in the top slot. -/
theorem invokeWrite {fresh : Word} {key : List UInt8}
    (mapped : Mapped base writeCode m) (exec : UserSpan p.executable base writeCode.size)
    (rsp : r 4 = sp) (saved : r 3 = sp + 1488#64)
    (slot : UserSpan p.readable (r 13) 24)
    (header : Output.Header m (r 13) fresh (fresh + word key.length) (fresh + word key.length))
    (writable : UserSpan p.writable (sp - 8) 8)
    (user : (base + 130733).toNat < 2 ^ 47) :
    CheckedArrives p ⟨base + 0, r, f, m, fs⟩ (fun t =>
      t.pc = base + 130733 ∧ t.fsBase = fs ∧ t.regs 4 = sp - 8 ∧
      t.regs 7 = sp + 1488#64 ∧ t.regs 6 = fresh ∧ t.regs 2 = word key.length ∧
      t.regs 3 = r 3 ∧ t.regs 5 = r 5 ∧ t.regs 12 = r 12 ∧ t.regs 13 = r 13 ∧
      t.regs 48 = r 48 ∧ t.mem = storeLE 8 m (sp - 8) (base + 19)) := by
  x86_block mapped
  have first : UserSpan p.readable (r 13) 8 := by simpa using slot.field 0 8 (by decide)
  simp only [rsp, zeroAdd, addZero, BitVec.reduceAdd, header.1, header.2.1]
  refine ⟨first, slot.field 8 8 (by decide), writable, user, _, .refl, rfl, rfl, rfl,
    saved, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  change fresh + word key.length - fresh = word key.length
  rw [BitVec.add_comm, BitVec.add_sub_cancel]

end BtcLean.Impl.ISA.X86.Eval.Hash
