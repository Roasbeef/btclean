import BtcLean.Impl.ISA.RV64.EvalBothZeroFinish
import BtcLean.Impl.ISA.RV64.EvalZeroKeyPushed

/-!
  # Two occupied null slots in the linked RV64 unlocking interpreter

  Both opcodes can use any complete encoding of zero. The first
  insertion allocates 24 bytes, the second replaces that array with
  48 bytes and neither insertion allocates a payload.

  Checked claims:
  * The actual interpreter return publishes two null headers in order.
  * The corresponding result for an arbitrary signature distinguishes
    null storage from a separately allocated signature payload.
-/

namespace BtcLean.Impl.ISA.RV64.Eval.Payload.Initial

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open StackItems (Items)
open Sequence
open SequencePool (Low headers payload)
open VerifySequencePool (permissions respond)

set_option maxRecDepth 65536

variable {live : Word → Prop} {sp guard canary data stop : Word}
  {r : Nat → Word} {m : Memory} {signature : Script.Token} {firstOp op : UInt8}
  {program : List UInt8}

/-- The two empty pushes require the initial header allocation,
the second reader and a single relocation before the final check. -/
def BothZeroPath (live : Word → Prop) (sp : Word) (s back : State) : Prop :=
  let base := coreRV64EvalScriptBase
  ∃ first read,
    Eval.Copy.ViaCopy permissions live respond base sp (headers 1) s first ∧
    first.pc = base + 372 ∧ CheckedTrace permissions first read ∧
    read.pc = base + 400 ∧ Full.ViaNull live (headers 1) (headers 2) 1 read back ∧
    back.pc = base + 508

/-- Two zero-length pushes return successfully with two occupied
null headers and no payload or reader allocation. -/
theorem returns_bothZero (low : Low live)
    (setup : Setup permissions live m r 0 0x5300 sp guard canary data stop program)
    (seq : Spend.ZeroKeyPush program ⟨firstOp, []⟩ op) :
    ∃ back, BothZeroPath live sp ⟨coreRV64EvalScriptBase, r, m⟩ back ∧
      Returns permissions back (Published permissions live r sp (headers 2) 2
        [(0, []), (0, [])] m) := by
  obtain ⟨tail, rest, rfl, bound, _, parse, push, last⟩ := seq
  obtain ⟨array, first, run, ready⟩ :=
    beginZeroLength setup bound parse (initialArray low sp _)
  have fixed := (VerifySequencePool.headerAddress (count := 1) run (by decide)).1
  subst array
  have src := setup.source.drop parse
  obtain ⟨read, trace, state⟩ := ready.readNull setup src last
  have done := src.drop last
  have endAt := done.view.empty.mpr rfl
  change stop = data + word (Script.Token.mk firstOp []).byteSize +
    word (Script.Token.mk op []).byteSize at endAt
  rw [← endAt] at state done
  obtain ⟨back, growth, pc, regs, frame, head, entries, empty, cur, images⟩ :=
    state.grow setup.context low push
  exact ⟨back, ⟨first, read, run, ready.pc, trace, state.pc, growth, pc⟩,
    finishNullReader setup.context pc regs (by decide) frame le_rfl head entries
      empty cur images done⟩

/-- A nonempty signature owns its payload and an empty one owns
only its null header. The key always occupies the second slot. -/
def zeroKeyItems (bytes : List UInt8) : Items :=
  [(if bytes = [] then 0 else payload 0, bytes), (0, [])]

/-- Whether a reader must be deleted depends on the signature alone. -/
def WithZeroKey (live : Word → Prop) (sp : Word) (bytes : List UInt8) (s back : State) : Prop :=
  if bytes = [] then BothZeroPath live sp s back else ZeroKeyPath live sp bytes s back

/-- Every represented pair ending in an empty key reaches success
with the corresponding two slots and the caller's registers restored. -/
theorem returns_withZeroKey (low : Low live)
    (setup : Setup permissions live m r 0 0x5300 sp guard canary data stop program)
    (seq : Spend.ZeroKeyPush program signature op) :
    ∃ back, WithZeroKey live sp signature.data ⟨coreRV64EvalScriptBase, r, m⟩ back ∧
      Returns permissions back (Published permissions live r sp (headers 2) 2
        (zeroKeyItems signature.data) m) := by
  obtain ⟨firstOp, bytes⟩ := signature
  cases bytes with
  | nil => exact returns_bothZero low setup seq
  | cons head tail =>
    exact returns_zeroKey low setup seq (List.length_pos_of_ne_nil (List.cons_ne_nil _ _))

end BtcLean.Impl.ISA.RV64.Eval.Payload.Initial
