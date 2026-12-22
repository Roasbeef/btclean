import BtcLean.Impl.ISA.RV64.VerifyKeyHashControls

/-!
  # Caller preservation in the last two RV64 locking opcodes

  The opcode reader reuses its temporary vector. Dispatch writes
  the operation count. Both paths need to preserve the same caller,
  including any allocation reserved for the saved stack.

  Checked claims:
  * All original live spans fit the selected region.
  * The clear-flag caller survives both interpreter operations.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open Verify (child)
open VerifyWitness (sp away)
open VerifySequenceFixture (kept live)
open Eval.Payload (Kept)

/-- The word and live region supplied by one locking invocation,
with proofs that both loop updates preserve its caller. -/
structure LoopFrame where
  /-- The exact flag argument saved on entry to EvalScript. -/
  flags : Word
  /-- The bytes which both the reader and the stack must protect. -/
  reserved : Word → Prop
  /-- Every original frame and code byte remains protected. -/
  sub : ∀ a, live a → reserved a
  /-- This relation ties saved registers to their current memory. -/
  caller : (Nat → Word) → Memory → Prop
  /-- A token read preserves the caller while reusing its scratch. -/
  read : ∀ {r m heap guard}, caller r m → (∀ a, reserved a → guard a) →
    Kept guard (child sp) m heap → caller r heap
  /-- Opcode dispatch changes only the operation count. -/
  charge : ∀ {r m}, caller r m → ∀ count, caller r (Eval.charged m (child sp) count)

/-- A span in the verifier's original live range fits any loop frame. -/
theorem LoopFrame.span (ctx : LoopFrame) {a : Word} {n : Nat}
    (fit : a.toNat + n ≤ 0x1000000) : Span ctx.reserved a n :=
  (kept fit).mono ctx.sub

/-- The operation counter lies outside the saved clear-flag caller. -/
theorem Caller.charge {r : Nat → Word} {m : Memory} (caller : Caller r m) (count : Nat) :
    Caller r (Eval.charged m (child sp) count) := by
  apply caller.change
  intro a fit low gap
  exact (callerAway (p := child sp + 72) (n := 8) fit low gap (by decide)).read_store ..

/-- The clear-flag invocation uses only the original verifier frame. -/
def plainLoop : LoopFrame where
  flags := 0
  reserved := live
  sub := fun _ h => h
  caller := Caller
  read := fun h sub keep => h.read sub keep
  charge := Caller.charge

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
