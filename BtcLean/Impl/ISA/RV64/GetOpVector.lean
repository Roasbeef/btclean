import BtcLean.Impl.ISA.RV64.GetOp
import BtcLean.Impl.ISA.RV64.GetOpRoom
import BtcLean.Impl.ISA.Core.VectorFrame

/-!
  # The full RV64 reader with room in the caller's vector

  When the vector has room for the returned token data the linked
  reader needs no runtime calls. The guard and caller saves survive
  the vector, cursor, opcode and scratch stores.

  Checked claims:
  * For every represented suffix with enough capacity for the result,
    the linked reader retires C.JR x1 with the parser verdict and outputs.
  * It restores the caller, retains the allocation and preserves reads
    outside its stack frame and output regions.
-/

namespace BtcLean.Impl.ISA.RV64.GetOp

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 8192

/-- The caller recovers the parser result, the output bytes in the
original allocation and all disjoint reads. -/
def ReturnedWithRoom (r : Nat → Word) (m : Memory) (p buf : Word) (cap : Nat)
    (bytes : List UInt8) (t : State) : Prop :=
  t.pc = r 1 ∧ Restored r t.regs ∧
    Output.Preserved (area r) 112 (r 13) buf cap m t.mem ∧
    Output.Holds t.mem (r 13) buf (buf + word cap) (Output.payload bytes) ∧
    ReadResult bytes p (readLE t.mem (r 10) 8) (readLE t.mem (r 12) 4) (t.regs 10)

/-- At every load bias, with a separate vector large enough for the
returned data, the reader returns the exact result and payload from
Token.read. A failure leaves an empty vector. -/
theorem returns_withRoom (bias : Word) (r : Nat → Word)
    (m : Memory) (p buf finish : Word) (cap : Nat) (bytes : List UInt8)
    (entry : (area r).Entry 112 (bias + coreRV64GetOpBase) coreRV64GetOp m p (r 11) bytes)
    (space : Output.Space (area r) 112 (r 13) buf cap
      (bias + coreRV64GetOpBase) coreRV64GetOp p bytes)
    (header : Output.Header m (r 13) buf finish (buf + word cap))
    (room : (Output.payload bytes).length ≤ cap)
    (got : DisjointRead (area r).sp 112 (bias + coreRV64GetOpBase + 0x6b153e) 8)
    (guard : Output.Outside (area r) 112 (r 13) buf cap
      (guardAddress (bias + coreRV64GetOpBase) m) 8)
    (aligned : r 1 &&& ~~~1 = r 1) :
    FinishesC ⟨bias + coreRV64GetOpBase, r, m⟩ (ReturnedWithRoom r m p buf cap bytes) := by
  obtain ⟨⟨pc, t, mem⟩, first, atBody, memory, held, last, arg⟩ :=
    enter entry got guard.1
  dsimp only at atBody memory held last arg
  subst pc mem
  have frame := savedFrame (bias + coreRV64GetOpBase) r m
  obtain ⟨layout, cursor⟩ := entry.layout (by decide) frame
  have ready := space.savedHeader frame header
  obtain ⟨⟨pc, regs, heap⟩, path, pos, kept, keep, data, result⟩ :=
    bodyWithRoom t layout space ready room held cursor last arg
  dsimp only at pos kept keep data result
  subst pc
  have same := space.preserved frame keep
  have mapped := (space.layout layout keep).2.2.1
  obtain ⟨before, after, rest, ret, stepOk, dest, regsOk, memOk, valOk⟩ :=
    leave regs mapped kept (same _ _ guard) aligned
      (fun h fit => space.slot entry keep h fit)
  refine ⟨before, after, first.trans (path.trans rest), ret, stepOk, dest,
    regsOk, ?_⟩
  rw [memOk, valOk]
  exact ⟨same, data, result⟩

end BtcLean.Impl.ISA.RV64.GetOp
