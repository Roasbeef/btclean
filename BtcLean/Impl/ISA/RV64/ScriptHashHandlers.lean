import BtcLean.Impl.ISA.RV64.ScriptHashTools

/-!
  # The code of the two handlers in a P2SH locking script on RV64

  Checked claims:
  * Steps that keep the inputs keep this code and its constants.
-/

namespace BtcLean.Impl.ISA.RV64.ScriptHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages

variable {p : Permissions} {H : GoHeap} {a : StackArea} {I J : Word → Prop} {m heap : Memory}
  {g : Word}

/-- The linked functions, the two types and the write barrier flag are
inputs. -/
structure Handlers (p : Permissions) (I : Word → Prop) (m : Memory) : Prop where
  /-- OP_HASH160. -/
  hash : Linked p I m (btcdRV64OpcodeHash160Base, btcdRV64OpcodeHash160)
  /-- OP_EQUAL. -/
  equal : Linked p I m (btcdRV64OpcodeEqualBase, btcdRV64OpcodeEqual)
  /-- nipN. -/
  nip : Linked p I m (btcdRV64NipNBase, btcdRV64NipN)
  /-- The jump to newobject. -/
  newJump : Linked p I m (btcdRV64NewObjectTrampolineBase, btcdRV64NewObjectTrampoline)
  /-- newobject. -/
  new : Linked p I m (btcdRV64NewObjectBase, btcdRV64NewObject)
  /-- Hash160. -/
  digest : Linked p I m (btcdRV64Hash160Base, btcdRV64Hash160)
  /-- The jump to memequal. -/
  compareJump : Linked p I m (btcdRV64MemEqualTrampolineBase, btcdRV64MemEqualTrampoline)
  /-- memequal. -/
  compare : Linked p I m (btcdRV64MemEqualBase, btcdRV64MemEqual)
  /-- The type of a digest. -/
  array : Span p.readable btcdRV64DigestTypeBase btcdRV64DigestType.size ∧
    Span I btcdRV64DigestTypeBase btcdRV64DigestType.size ∧
    Mapped btcdRV64DigestTypeBase btcdRV64DigestType m
  /-- The type of a true Boolean. -/
  byte : Span p.readable btcdRV64TrueTypeBase btcdRV64TrueType.size ∧
    Span I btcdRV64TrueTypeBase btcdRV64TrueType.size ∧
    Mapped btcdRV64TrueTypeBase btcdRV64TrueType m
  /-- The write barrier is off. -/
  barrier : Span I btcdRV64Barrier 4 ∧ DataAccess p.readable btcdRV64Barrier 4 ∧
    readLE m btcdRV64Barrier 4 = 0

/-- A later memory with the same inputs, and more inputs. -/
theorem Handlers.after (h : Handlers p I m) (f : GoFrame p H a g I m heap)
    (wide : ∀ x, I x → J x) : Handlers p J heap := by
  have now {t : Word × Array (BitVec 8)} (l : Linked p I m t) : Linked p J heap t :=
    ⟨l.1, l.2.1.mono wide, l.now f⟩
  exact ⟨now h.hash, now h.equal, now h.nip, now h.newJump, now h.new, now h.digest,
    now h.compareJump, now h.compare,
    ⟨h.array.1, h.array.2.1.mono wide, f.mapped h.array.2.1 h.array.2.2⟩,
    ⟨h.byte.1, h.byte.2.1.mono wide, f.mapped h.byte.2.1 h.byte.2.2⟩,
    ⟨h.barrier.1.mono wide, h.barrier.2.1, (f.read h.barrier.1).trans h.barrier.2.2⟩⟩

end BtcLean.Impl.ISA.RV64.ScriptHash
