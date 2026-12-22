import BtcLean.Impl.ISA.RV64.EvalInitialPool

/-!
  # The linked RV64 unlocking interpreter on OP_0 and a key

  The physical header count includes the empty signature. The checked
  allocation request doubles that count and selects the second payload
  slot even though the first item needed no allocation.

  Checked claims:
  * The returned array holds exactly the null signature and given key.
  * The real reader deletion and interpreter return preserve both slots.
-/

namespace BtcLean.Impl.ISA.RV64.Eval.Payload.Initial

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open StackItems (Items withRegion)
open Sequence
open VerifySequencePool (permissions respond)
open BtcLean.Impl.ISA.Core.SequencePool (Low headers reader payload)

set_option maxRecDepth 65536

variable {live : Word → Prop}
  {base sp guard canary data stop buf fresh ptr array addr : Word} {r : Nat → Word}
  {m out : Memory} {s t : State} {count n : Nat} {token : Script.Token} {op : UInt8}
  {program tail rest suffix : List UInt8} {items : Items}

/-- A checked OP_0 followed by exactly one key. The same pool
answers the array, reader, copy and reader-release requests. -/
def KeyPath (live : Word → Prop) (sp : Word) (key : List UInt8) (s back : State) : Prop :=
  let base := coreRV64EvalScriptBase
  let n := key.length
  let buf := reader n
  let items : Items := [(0, []), (payload 1, key)]
  ∃ first read pushed,
    Eval.Copy.ViaCopy permissions live respond base sp (headers 1) s first ∧
    first.pc = base + 372 ∧
    Allocated permissions (withRegion live (headers 1) 24) respond base sp buf n first read ∧
    read.pc = base + 400 ∧
    Place permissions (retain live [(0, [])] buf n) respond base 0x5300
      (headers 1) (headers 2) buf (payload 1) 1 1 2 n read pushed ∧
    pushed.pc = base + 11122 ∧
    ViaDelete permissions (Sequence.retained live sp items (headers 2) 2)
      respond base sp buf n pushed back

/-- Full growth after the empty item must relocate the array to the
two-slot block and the key to the second payload address. -/
theorem secondAddress {old : Word}
    (path : Place permissions live respond coreRV64EvalScriptBase 0x5300
      old array buf ptr 1 1 2 n s t) :
    array = headers 2 ∧ ptr = payload 1 := by
  obtain ⟨_, calls, _⟩ := path
  rw [ite_eq_left rfl] at calls
  obtain ⟨addr, out, _⟩ := VerifySequencePool.full calls.2 (by decide)
  exact ⟨addr, out⟩

/-- The empty signature and the entire nonempty key return in the
two occupied slots, with a released reader and the original link. -/
theorem returns_emptySignature (low : Low live)
    (setup : Setup permissions live m r 0 0x5300 sp guard canary data stop program)
    (seq : Spend.EmptySignaturePush program token) :
    ∃ back, KeyPath live sp token.data ⟨coreRV64EvalScriptBase, r, m⟩ back ∧
      Returns permissions back (Published permissions live r sp (headers 2) 2
        [(0, []), (payload 1, token.data)] m) := by
  have member : token ∈ Script.Token.readAll program := by rw [seq.readAll]; simp
  obtain ⟨suffix, rfl, key⟩ := seq
  obtain ⟨op, tail, rfl⟩ := List.exists_cons_of_ne_nil
    (show suffix ≠ [] from fun empty => by cases key.nil_iff.mp empty)
  obtain ⟨_, rest, _, eq, parse, pos, bound, later⟩ := key.read
  cases eq
  obtain rfl := later.nil_iff.mpr rfl
  have src := setup.source.drop (Spend.EmptySignaturePush.readZero _)
  obtain ⟨array, first, empty, ready⟩ := beginZero setup (initialArray low sp _)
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
  change stop = data + 1 + word token.byteSize at endAt
  rw [← endAt] at done
  obtain ⟨back, deleted, returned⟩ := finishSlots setup.context done pc
    (VerifySequencePool.releases _ _ _ _ _)
  exact ⟨back, ⟨first, read, pushed, empty, ready.pc, called, copied.pc, place, pc, deleted⟩,
    returned⟩

end BtcLean.Impl.ISA.RV64.Eval.Payload.Initial
