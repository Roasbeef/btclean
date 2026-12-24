import BtcLean.Impl.ISA.RV64.VerifyKeyHashPayloadInput

/-!
  # Copying the inline RV64 signature

  The inline object has a one-byte header. The interpreter owns the
  source outside this object and all the builder stack slots.

  Checked claims:
  * The caller discharges the copy and return hypotheses through 27 bytes.
  * All writes after the capacity test stay in the inline object.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access imageIndex executable)
open VerifyWitness (away)
open Tokenizer (word)
open Scan (Framed)

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m heap : Memory} {n width : Nat}
  {ptr address array : Word} {script hash signature key : List UInt8}
  {s t u v w x y z b : State}

open VerifySequenceFixture (kept writable)

variable [room : StackRoom (BitVec 64)]

/-- A complete inline signature append resumes at the capacity path,
uses the checked empty suffix move and returns after the copy. -/
def InlinePayload (r : Nat → Word) (ptr : Word) (n : Nat) (s t : State) : Prop :=
  ∃ back, PayloadReady r ptr (pushObject + 1) n s back ∧
    PayloadWritten r ptr (pushObject + 1) 1 n back t

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- All accesses to the signature, the stack and the guard come from
the caller or the checked header when the payload fits inline. -/
theorem AtCapacity.writeInline {ctx : LoopFrame}
    (h : AtCapacity signature ptr b u v)
    (built : AtBuilder script signature key ptr address array t b ctx)
    (entered : AtInsert signature array b z)
    (head : AtHeader script signature array b y u)
    (size : script.length ≤ 10000) (short : signature.length ≤ 27) :
    ∃ out, InlinePayload b.regs ptr signature.length v out := by
  have bound : signature.length ≤ 520 := by omega
  obtain ⟨back, ready⟩ := h.inline head size short
  have same := ready.mem.trans h.mem
  have input := payloadInput (head.reads.store built.store) bound
  have count := head.inlineBytes.1
  rw [Spend.signatureHeader_length bound, ite_eq_left (by omega)] at count
  have high : (pushObject + 1).toNat = 30153 := rfl
  have stack : DisjointRead pushObject 32 builderFrame 128 := away (by decide)
  have cell : DisjointRead pushObject 32 0x6028 8 := away (by decide)
  obtain ⟨out, written⟩ := ready.write (width := 1) built (same.symm ▸ head.image) size
    (same.symm ▸ head.saved) (by rw [same]; exact head.guard entered)
    (by rw [same]; exact count) (by decide)
    input.read (writable (by decide) (by omega))
    (input.apart _ _ (kept (by omega))) (stack.storeField 1 _ (by omega))
    (cell.storeField 1 _ (by omega)) input.pos bound
  exact ⟨out, back, ready, written⟩

omit supplied room in
/-- No writes escape the 32-byte object from the inline capacity test
through the return to the signature helper. -/
theorem InlinePayload.frame (h : InlinePayload r ptr n v w) (short : n ≤ 27) :
    Framed v.mem w.mem pushObject 32 := by
  obtain ⟨back, ready, written⟩ := h
  intro a k apart
  rw [written.same (apart.storeField 28 4 (by decide)) (apart.storeField 1 n (by omega)),
    ready.mem]

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
