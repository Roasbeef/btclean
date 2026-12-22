import BtcLean.Impl.ISA.RV64.VerifyBackupCommitFrame
import BtcLean.Impl.ISA.RV64.VerifyKeyHashActive

/-!
  # The flagged RV64 loop after the commitment push

  Keep the caller's register file and the memory just before the
  literal read. The same argument selects both the interpreter word
  and the flag tests on return through the verifier.

  Checked claims:
  * The flagged loop protects the entire saved stack.
  * The commitment insertion preserves the initial code and constants.
  * The cursor advances to EQUALVERIFY with two charged operations.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open VerifyWitness (sp allocate)
open VerifySequencePool (permissions respond)

set_option maxRecDepth 65536

open BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open Verify

variable {r : Nat → Word} {m heap : Memory} {s t : State}
  {slot src buf a : Word} {xs : List UInt8} {n : Nat}
open VerifySequenceFixture (frames live bounded kept outside)
open VerifyWitness (low away fill)
open SequencePool (headers Earlier)
open StackItems (Items)
open BtcLean.Script (Flags)

variable {sig pk : List UInt8} {flags : Flags} {tokens : List Script.Token}
  {array ptr address : Word} {capacity : Nat} {items : Items}
  {signature key : Script.Token}
open StackItems (withRegion withItems Owned)
open Eval.Payload.Sequence (protect retain)
open VerifySequencePool (access)
open SequencePool (reader payload Reserved)

variable {cap d count : Nat}

open VerifySequenceFixture (range regs)

variable {rest hash : List UInt8} {op : UInt8}

variable {u v w : State} {fresh : Word}

variable {x z y out : State} {one two three four : Memory}
open KeyHash (Writing Finalizing RipemdWriting RipemdFinalizing ripemdFinalized
  LoopData HashFrame Hashed)
open KeyHash (Stacked HandlerHistory Continued PreservesCaller)
open Eval.Payload.Sequence (during InsertHeap)
open Eval.Payload (withBuffer)
open KeyHash (Reservation Supply LiteralRead Placed)
open VerifySequencePool (index)
open Eval.Payload (Kept)
open Eval.Payload.Sequence (duringSpan retainedSpan protectSpan)
variable {left right : List UInt8} {next : Memory}
open KeyHash (LoopFrame Active ImageAt Controls hashItems)
open Eval.Payload.Sequence (Registers)
variable [supplied : Core.CallerMemory (BitVec 64)]

omit supplied in
/-- A token read preserves the register file and caller memory
saved at the start of the commitment push. -/
theorem afterRead (s w : State) {r : Nat → Word} {m heap : Memory} {guard : Word → Prop}
    (h : r = s.regs ∧ LockKept w.mem m) (sub : ∀ a, lockLive a → guard a)
    (keep : Kept guard (child sp) m heap) :
    r = s.regs ∧ LockKept w.mem heap :=
  ⟨h.1, h.2.trans (LockKept.read sub keep)⟩

omit supplied in
/-- The opcode charge leaves the saved register file and memory intact. -/
theorem afterCharge (s w : State) {r : Nat → Word} {m : Memory}
    (h : r = s.regs ∧ LockKept w.mem m) (count : Nat) :
    r = s.regs ∧ LockKept w.mem (Eval.charged m (child sp) count) :=
  ⟨h.1, h.2.trans (LockKept.charge _ count)⟩

/-- The original register file and all saved fields survive
another reader call or another opcode charge. -/
def lockingFrame (flags : Flags) (s w : State) : LoopFrame where
  flags := registers flags 13
  reserved := lockLive
  sub := moreLive
  caller := fun r m => r = s.regs ∧ LockKept w.mem m
  read := afterRead s w
  charge := afterCharge s w

/-- The locking script and code tables agree with their initial
contents after both the reader and the spare insertion. -/
theorem Committed.image (run : Committed flags hash left right ptr address array fresh s t out w z)
    (origin : HandlerHistory sig hash left right ptr address array fresh out) :
    ImageAt hash z.mem := by
  obtain ⟨y, stack, _, _, mem, _⟩ := run.published.path
  intro p loc
  unfold KeyHash.staticByte at loc
  have span : Span lockLive p 1 := (VerifySequenceFixture.keptRegion (by omega)).mono moreLive
  have gap {q : Word} {k : Nat} (h : 0x7000 ≤ q.toNat ∧ q.toNat + k ≤ 0x8000) :
      DisjointRead q k p 1 := away (by omega)
  have same := run.kept.outside span (gap (by decide)) (gap (by decide)) (gap (by decide))
  rw [mem] at same
  have eq := same.trans (stack.readFrom origin (by omega))
  rw [readByte, readByte] at eq
  simpa [BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) eq

/-- The two unlocking items, digest and literal reach the loop
with their actual caller, consensus word and reusable reader. -/
theorem Committed.active (run : Committed flags hash left right ptr address array fresh s t out w z)
    (origin : HandlerHistory sig hash left right ptr address array fresh out)
    (size : hash.length = 20) :
    Active hash (hashItems ptr address left right hash) array 2 2 (0x10000 + 23) z
      (lockingFrame flags s w) := by
  obtain ⟨u, literal, placed⟩ := run.path
  obtain ⟨_, _, _, _, _, ctrl, _, r, dst, obj, regs, _, caller, baseVer⟩ := run.published.path
  obtain ⟨count, _, ⟨refs, mask, depth, policy, _⟩, first, last, slots⟩ := ctrl
  have before : Controls w.mem 2 (registers flags 13) :=
    ⟨refs, mask, count, depth, policy, first, last, slots⟩
  have keptRead := literal.2.2.2.1
  have cursor := literal.2.2.2.2.2.2.1
  rw [regs.1.1] at keptRead cursor
  have width : (Script.Token.mk 20 hash).byteSize = 21 := by
    rw [Script.Token.byteSize, size]
    rfl
  rw [width] at cursor
  have middle := before.read
    (protectSpan ((VerifySequenceFixture.kept (by decide)).mono moreLive)) keptRead
  have after := literal.registers regs
  obtain ⟨_, _, hold, flag, result⟩ := placed
  obtain ⟨_, _, _, _, _, _, _, _, _, s5, _⟩ := literal.2.2.1
  have frame := result.frame
  have vec := result.reader.1
  rw [after.1.1] at frame vec
  exact ⟨run.image origin, middle.after fun i hi _ => frame i 8 (by omega),
    (hold 21 (by decide)).trans (s5.trans baseVer),
    ⟨r, dst, obj, ⟨caller.1, run.kept⟩, after.held hold flag⟩,
    (frame 208 8 (by decide)).trans cursor, ⟨_, vec⟩, run.store⟩
end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
