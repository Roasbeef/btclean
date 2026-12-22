import BtcLean.Impl.ISA.X86.VerifyUnlockFlagBackupJoin

/-!
  # Converging at +408 for either consensus P2SH bit

  The checked scriptSig return precedes the bit test in both
  cases. The two paths share the same caller, original pair
  and full incoming flag word.

  Checked claims:
  * A clear P2SH bit reaches +408 with no saved allocation.
  * A set bit reaches +408 with a separate copy of both items.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Core
open VerifyWitness (sp)

set_option maxRecDepth 65536

variable {second : Bool} {b c s t u v : State} {ptr : Word} {n : Nat}

open VerifyWitness (low)
open Core.SplitScript (src)
open BtcLean.Impl.ISA.Scan (Framed)

variable {flags : Script.Flags} {signature key sig pk : List UInt8} {address : Word}
  {m : Memory} {empty : Bool} {left right : Script.Token}

/-- Without P2SH the caller's spill area ends before either stack.
The saved header retains three zero words at the join. -/
theorem skipped
    (h : FlagStack flags signature key ptr address (flagMemory m empty sig pk) t)
    (small : pk.length ≤ 10000) (off : flags.p2sh = false) :
    ∃ u, Joined flags signature key ptr address (flagMemory m empty sig pk) t u := by
  obtain ⟨u, path, pc, tls, regs, writes, bit⟩ := h.skip small off
  have zero := VectorFrame.header writes (separate (by decide) (by decide) (by decide)) h.backup
  have same : Framed u.mem u.mem (sp + 2016) 24 := fun _ _ _ => rfl
  obtain ⟨args, main, frame⟩ := restored h (Heap.of_framed writes) same tls regs
  have route : Route flags.p2sh ptr address signature key t u := by
    rw [Route, off]
    exact path
  refine ⟨u, ⟨args, main, frame, h.supply.path path, ?_, ?_, ?_⟩, route, pc, regs⟩
  · rw [off]
    exact bit
  · rw [off]
    exact zero
  intro onFlag
  rw [off] at onFlag
  contradiction

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Memory)
open BtcLean.Impl.ISA.Tokenizer (word)
open VerifyWitness (sp low)
open Core.SplitScript (src)
open Core.SequencePool (headers)

/-- Starting at the linked VerifyScript entry, a two-push unlocking
script reaches +408 with the original stack and the backup selected
by the supplied consensus flags. -/
theorem flagMemory.join (m : Memory) (empty : Bool) (flags : Script.Flags)
    {sig pk : List UInt8} {left right : Script.Token}
    (seq : Spend.PushSequence sig [left, right]) (small : pk.length ≤ 10000) :
    ∃ ptr address t u,
      UnlockedSequence permissions live respond 0 move sp low 0x6000 0xc0ffee src
        (src + word sig.length) (flagRegisters flags) .unknown
        (flagMemory m empty sig pk) sig (headers 2) 2 [(ptr, left.data), (address, right.data)] t ∧
      FlagStack flags left.data right.data ptr address (flagMemory m empty sig pk) t ∧
      Backup.Joined flags left.data right.data ptr address (flagMemory m empty sig pk) t u := by
  obtain ⟨array, count, ptr, address, t, run⟩ := unlock m empty flags seq small
  obtain ⟨rfl, rfl, stack⟩ := pair small seq run
  have start : ∃ u, Backup.Joined flags left.data right.data ptr address
      (flagMemory m empty sig pk) t u := by
    cases enabled : flags.p2sh
    · exact Backup.skipped stack small enabled
    obtain ⟨s, request⟩ := stack.copy small enabled
    have first := (seq.bounds left (by simp)).2
    have last := (seq.bounds right (by simp)).2
    obtain ⟨_, copies⟩ := Backup.both stack small first last request
    exact copies.install stack small first last enabled
  obtain ⟨u, joined⟩ := start
  exact ⟨ptr, address, t, u, run, stack, joined⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
