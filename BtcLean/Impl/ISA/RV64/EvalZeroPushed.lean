import BtcLean.Impl.ISA.RV64.EvalZeroBegin
import BtcLean.Impl.ISA.RV64.EvalInitialPushed
import BtcLean.Impl.ISA.Spend.ZeroSignaturePush

/-!
  # The linked RV64 unlocking interpreter on all encodings of an empty push

  The original opcode determines the key's starting address. Once the
  interpreter has installed the first null slot, the key needs the same
  allocation, insertion and release calls at any such address.

  Checked claims:
  * Every encoded empty signature and bounded nonempty key follow the
    checked allocation path and publish exactly two occupied slots.
  * The cursor reaches the original script end before the reader is released.
-/

namespace BtcLean.Impl.ISA.RV64.Eval.Payload.Initial

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Sequence
open VerifySequencePool (permissions respond)
open BtcLean.Impl.ISA.Core.SequencePool (Low headers reader payload)

set_option maxRecDepth 65536

variable {live : Word → Prop} {sp guard canary data stop : Word} {r : Nat → Word}
  {m : Memory} {token : Script.Token} {op : UInt8} {program : List UInt8}

/-- The empty signature and the entire nonempty key return in the
two occupied slots, with a released reader and the original link. -/
theorem returns_zeroSignature (low : Low live)
    (setup : Setup permissions live m r 0 0x5300 sp guard canary data stop program)
    (seq : Spend.ZeroSignaturePush program op token) :
    ∃ back, KeyPath live sp token.data ⟨coreRV64EvalScriptBase, r, m⟩ back ∧
      Returns permissions back (Published permissions live r sp (headers 2) 2
        [(0, []), (payload 1, token.data)] m) := by
  have member : token ∈ Script.Token.readAll program := by rw [seq.readAll]; simp
  obtain ⟨start, suffix, rfl, push, firstRead, key⟩ := seq
  obtain ⟨nextOp, tail, rfl⟩ := List.exists_cons_of_ne_nil
    (show suffix ≠ [] from fun empty => by cases key.nil_iff.mp empty)
  obtain ⟨_, rest, _, eq, parse, pos, bound, later⟩ := key.read
  cases eq
  obtain rfl := later.nil_iff.mpr rfl
  have src := setup.source.drop firstRead
  obtain ⟨array, first, empty, ready⟩ :=
    beginZeroLength setup push firstRead (initialArray low sp _)
  have addr := (VerifySequencePool.headerAddress (count := 1) empty (by decide)).1
  subst array
  obtain ⟨buf, read, called, copied⟩ := ready.readKey setup src parse pos (keyReader low sp _)
  have bufEq := (VerifySequencePool.readerAddress called bound).1
  subst buf
  have last := src.drop parse
  obtain ⟨fresh, ptr, pushed, place, pc, done⟩ := copied.loop.grow setup.context copied.pc
    copied.ok copied.opcode copied.key le_rfl (by decide) le_rfl last parse member
    pos bound (keyInsert low bound _)
  obtain ⟨rfl, rfl⟩ := secondAddress place
  rw [nextPC, ite_eq_left rfl] at pc
  have endAt := last.view.empty.mpr rfl
  change stop = data + word (Script.Token.mk op []).byteSize + word token.byteSize at endAt
  rw [← endAt] at done
  obtain ⟨back, deleted, returned⟩ := finishSlots setup.context done pc
    (VerifySequencePool.releases _ _ _ _ _)
  exact ⟨back, ⟨first, read, pushed, empty, ready.pc, called, copied.pc, place, pc, deleted⟩,
    returned⟩

end BtcLean.Impl.ISA.RV64.Eval.Payload.Initial
