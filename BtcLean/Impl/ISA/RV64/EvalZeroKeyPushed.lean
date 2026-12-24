import BtcLean.Impl.ISA.RV64.EvalEmptyAdvance
import BtcLean.Impl.ISA.Spend.ZeroKeyPush

/-!
  # The RV64 unlocking return for a nonempty signature and an empty key

  The reader for the second token retains the first allocation.
  The stack growth helper appends an independent null header.
  Interpreter cleanup therefore releases only the original reader.

  Checked claims:
  * The caller receives the signature bytes followed by a null key slot.
  * The reader is released at its original capacity before the checked return.
-/

namespace BtcLean.Impl.ISA.RV64.Eval.Payload.Initial

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open StackItems (Items)
open Sequence
open SequencePool (Low headers reader payload)
open VerifySequencePool (permissions respond)

set_option maxRecDepth 65536

variable {live : Word → Prop} {sp guard canary data stop : Word}
  {r : Nat → Word} {m : Memory} {signature : Script.Token} {op : UInt8}
  {program rest tail : List UInt8}

/-- The reader and copy calls for a positive first push publish exactly
one signature before the original cursor reaches the empty key opcode. -/
theorem signatureFirst (low : Low live)
    (setup : Setup permissions live m r 0 0x5300 sp guard canary data stop
      (signature.opcode :: tail))
    (parse : Script.Token.read signature.opcode tail = some (signature, op :: rest))
    (pos : 0 < signature.data.length) (bound : signature.data.length ≤ 520) :
    let base := coreRV64EvalScriptBase
    let bytes := signature.data
    let items : Items := [(payload 0, bytes)]
    ∃ t, Reached permissions live respond base 0x5300 sp ⟨base, r, m⟩
        items (headers 1) 1 (reader bytes.length) bytes.length t ∧
      t.pc = base + 372 ∧ Current permissions live base sp guard canary stop r m
        items (headers 1) 1 (reader bytes.length) bytes.length
          (data + word signature.byteSize) t := by
  have member : signature ∈ Script.Token.readAll (signature.opcode :: tail) := by
    rw [Script.Token.readAll_of_read_some parse]
    simp
  obtain ⟨buf, ⟨site, rs, heap⟩, first, state, refs, policy⟩ :=
    readyWithRefs setup.prog setup.env setup.copy setup.maximum setup.readable setup.small
      setup.off parse pos bound (VerifySequencePool.readerRuntime low sp _)
  have loc := state.1
  dsimp only at loc
  subst site
  obtain ⟨_, _, _, dst, _, _, _, _, _, _, _, _, _, empty, allocBuf, source,
    inputs, _, _, frame, _, kept, _⟩ := id state
  obtain ⟨header, bytes⟩ := VerifySequencePool.initial low bound sp _ _ _ first rfl allocBuf
  have lib : Library permissions live respond 0 0x5300 sp r m signature.data.length := by
    intro many
    obtain ⟨target, code, slot, gap, safe, _⟩ := setup.loader _ member many
    exact ⟨target, code, slot, gap, safe, fun _ _ _ _ => VerifySequencePool.moves _⟩
  have bulk := lib.after first setup.copy.copy.write frame kept allocBuf
  obtain ⟨array, ptr, t, calls, alloc, storage, filled⟩ :=
    Payload.insert inputs (dst.symm ▸ empty) source allocBuf pos bound header bytes bulk
  obtain ⟨u, trace, entry, current⟩ :=
    firstAdvance setup parse pos first state refs policy calls alloc storage filled
  obtain ⟨rfl, rfl, _⟩ := VerifySequencePool.first calls
  have addr := (VerifySequencePool.readerAddress first bound).1
  subst buf
  rw [nextPC, ite_eq_right (List.cons_ne_nil _ _)] at entry
  exact ⟨u, ⟨_, _, _, signature.data, _, _, _, first, calls, trace, .refl⟩, entry, current⟩

/-- The trace includes a positive signature, an in-place reader call,
the growth with a null key and deletion at the signature capacity. -/
def ZeroKeyPath (live : Word → Prop) (sp : Word) (bytes : List UInt8) (s back : State) : Prop :=
  let base := coreRV64EvalScriptBase
  let cap := bytes.length
  let buf := reader cap
  let items : Items := [(payload 0, bytes)]
  ∃ first read pushed,
    Reached permissions live respond base 0x5300 sp s items (headers 1) 1 buf cap first ∧
    first.pc = base + 372 ∧
    Sequence.Read permissions (protect live items (headers 1) 1) respond base sp buf cap buf 0
      first read ∧
    read.pc = base + 400 ∧
    Full.ViaNull (retain live items buf cap) (headers 1) (headers 2) 1 read pushed ∧
    pushed.pc = base + 11122 ∧
    ViaDelete permissions (Sequence.retained live sp (items ++ [(0, [])]) (headers 2) 2)
      respond base sp buf cap pushed back

/-- A nonempty first push and any encoding of the empty second push
return successfully with the signature and null key in script order. -/
theorem returns_zeroKey (low : Low live)
    (setup : Setup permissions live m r 0 0x5300 sp guard canary data stop program)
    (seq : Spend.ZeroKeyPush program signature op) (pos : 0 < signature.data.length) :
    ∃ back, ZeroKeyPath live sp signature.data ⟨coreRV64EvalScriptBase, r, m⟩ back ∧
      Returns permissions back (Published permissions live r sp (headers 2) 2
        [(payload 0, signature.data), (0, [])] m) := by
  obtain ⟨tail, rest, rfl, _, bound, parse, push, last⟩ := seq
  obtain ⟨first, run, pc, current⟩ := signatureFirst low setup parse pos bound
  have src := setup.source.drop parse
  obtain ⟨dest, read, called, entry, ok, opcode, vec, state⟩ :=
    current.read (response := respond) setup pc src last (fun large => by cases large)
  have fixed := (VerifySequencePool.read called (Nat.zero_le _)).1
  subst dest
  have done := src.drop last
  have endAt := done.view.empty.mpr rfl
  change stop = data + word signature.byteSize + word (Script.Token.mk op []).byteSize at endAt
  simp only [List.length_nil, Nat.max_zero] at state vec called
  rw [← endAt] at state done
  have early := low.empty.append (by decide) (data := signature.data) bound
  obtain ⟨pushed, grew, out, result⟩ :=
    (asLoop state).growNull setup.context entry ok opcode push vec (by simp) le_rfl
      early bound done
  obtain ⟨back, deleted, returned⟩ :=
    finishSlots setup.context result out (VerifySequencePool.releases _ _ _ _ _)
  exact ⟨back, ⟨first, read, pushed, run, pc, called, entry, grew, out, deleted⟩, returned⟩

end BtcLean.Impl.ISA.RV64.Eval.Payload.Initial
