import BtcLean.Impl.ISA.X86.VerifyZeroEntry
import BtcLean.Impl.ISA.X86.VerifyNullHashPath

/-!
  # The locking call after a zero-length signature on x86-64

  The original P2SH bit selects a checked backup or a direct branch to
  the second interpreter call. Both paths retain the null signature
  below the key. The locking program then duplicates just the key.

  Checked claims:
  * The locking interpreter receives the original program, flags and saved stack.
  * OP_DUP and OP_HASH160 reach the hash handler with the complete key.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Memory DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open VerifyWitness (low)

set_option maxRecDepth 65536

variable {sig tail hash : List UInt8} {op : UInt8} {key : Script.Token}

private theorem duplicateZero (m : Memory) (empty : Bool) (flags : Script.Flags)
    (seq : Spend.ZeroSignaturePush sig op key) (small : (118 :: tail).length ≤ 10000) :
    ∃ s t u, NullThroughDup flags sig tail key.data
      (flagMemory m empty sig (118 :: tail)) s t u := by
  let supplied : Core.CallerMemory (BitVec 64) := ⟨Core.SequenceWitness.install m empty⟩
  let pk := (118 : UInt8) :: tail
  obtain ⟨b, path, first⟩ := unlockZero m empty flags seq small
  obtain ⟨pos, bound⟩ := seq.bounds
  have next : ∃ c, NullJoined flags key.data (flagMemory m empty sig pk) b c := by
    cases enabled : flags.p2sh
    · exact skippedNull first small enabled
    obtain ⟨_, request⟩ := first.copy small enabled
    obtain ⟨_, copies⟩ := bothNull first small pos bound request
    exact copies.install first small pos bound enabled
  obtain ⟨c, joined⟩ := next
  obtain ⟨s, run, call, state⟩ := joined.call small
  have lock : NullLock flags key.data pk (flagMemory m empty sig pk) s := by
    have res := flagMemory.resources m empty flags sig small
    have old := Split.context (sig := sig) small
    have ctx := LockFrame.context (r := flagRegisters flags) state.frame old res Split.guards
    have short : pk.length ≤ 10000 := small
    have loc : data.toNat = 0x10000 := rfl
    have bytes : Span live data pk.length := held (by omega)
    have gap : DisjointRead low 136 data pk.length :=
      separate (by decide) (by omega) (.inr (by change 0x10000 + _ ≤ 0x27538; omega))
    have reader : Span live (0 + coreAMD64EvalScriptBase + 0xd3b0) coreAMD64GetOp.size :=
      held (by decide +kernel)
    have object : Span live (registers 6) 32 := held (by decide)
    have apart : DisjointRead low 136 (registers 6) 32 :=
      separate (by decide) (by decide) (by decide)
    have lock := Split.locking (sig := sig) small
    have image := LockFrame.locking (r := flagRegisters flags) (bias := 0)
      state.frame lock object apart bytes gap reader
    have prog := image.forCall (s := s) ctx .refl (fun _ _ _ => rfl) call (.inr rfl)
      (ctx.exec.2 523 (by decide +kernel)).1
    refine ⟨state, call, ?_, prog, ?_⟩
    · rw [call.2.2.2.2.2.2.2.1]
      change ((Spend.coreFlagWord flags).zeroExtend 64).truncate 32 = _
      simp [BitVec.truncate, BitVec.zeroExtend]
    exact LockFrame.inputs (r := flagRegisters flags) (bias := 0) state.frame call old res lock
      bytes gap (readable (by omega)) reader
  obtain ⟨t, sent⟩ := lock.dispatch small
  obtain ⟨u, copy⟩ := sent.duplicate lock first.earlier pos bound
  have top := copy.main.storage.2.1.tail
  exact ⟨s, t, u, ⟨b, c, path, first, joined, run⟩, lock, sent, copy,
    (top.head pos).apart (itemSpan top.tail (by simp) pos), ⟨pos, bound⟩, seq.eval flags⟩

/-- After the original unlocking call and either backup decision, the
locking interpreter reaches HASH160 with the key and the unread commitment. -/
theorem enterZeroHash (m : Memory) (empty : Bool) (flags : Script.Flags)
    (seq : Spend.ZeroSignaturePush sig op key) (size : hash.length = 20) :
    ∃ s t u v, NullAtHash flags (flagMemory m empty sig (Script.payToPubKeyHashScript hash))
      sig hash key.data s t u v := by
  rw [Spend.keyHashEncoding size]
  have length := Spend.keyHashLength size
  rw [Spend.keyHashEncoding size] at length
  have small := length.le.trans (by decide : 25 ≤ 10000)
  obtain ⟨s, t, u, path⟩ := duplicateZero m empty flags seq small
  obtain ⟨v, reached⟩ := path.hash small
  obtain ⟨pc, _, _, _, _, cursor, _, _, _, count, _, _, opcode, _⟩ := reached.entry
  refine ⟨s, t, u, v, path, reached, pc, opcode, cursor, count, ?_⟩
  have view := reached.view
  rw [length] at view
  exact view

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
