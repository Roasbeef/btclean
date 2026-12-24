import BtcLean.Impl.ISA.X86.VerifySavedPairPushRoute
import BtcLean.Impl.ISA.X86.VerifyUnlockFindObjects
import BtcLean.Impl.ISA.X86.VerifySavedPairFindObjects
import BtcLean.Impl.ISA.X86.VerifyItemBuiltPush

/-!
  # The physical lengths of the two signature helper arguments with optional payloads

  Either operand may be empty. An empty operand occupies its slot with
  a null pointer and owns no allocation.

  Checked claims:
  * The two measured counts select the real inline and external storage.
  * Both complete arguments supply the existing FindAndDelete reader.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.TokenizerImages
open VerifyWitness (sp low)
open Core.SequencePool (reader headers)
open Eval.Deletion

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {array ptr address : Word}
  {s t u v entry z out x y : State} {m heap : Memory}

open Core.SequencePool (signatureBuffer)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Script (payToPubKeyHashScript findAndDelete pushEncoding)

variable {buffer : Word} {last first middle after done : State}
  {flags : Script.Flags} {begin finish : State}

variable [supplied : Core.CallerMemory (BitVec 64)]

omit supplied in
private theorem selfAddress {a : Word} (eq : readLE m a 8 = a) :
    m a = a.truncate 8 := by
  have low : (readLE m a 8).truncate 8 = m a := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp (disch := omega) [readLE]
  rw [eq] at low
  exact low.symm

/-- The first opcode excludes an external pointer back into the
same 25-byte inline object. The size field therefore reads 25. -/
theorem ItemAtPush.inlineCode
    (h : ItemAtPush hash signature key ptr address array buffer s t done last) :
    readLE last.mem (scriptCode + 28) 4 = word 25 := by
  rcases h.locking.1 with ⟨count, _⟩ | ⟨_, bad⟩
  · exact count
  have opcode : last.mem (helperSP + 48) = 118 :=
    h.locking.2.contents 0 (by simp [Script.payToPubKeyHashScript])
  rw [selfAddress bad] at opcode
  exact absurd opcode (by decide)

/-- The original push representation determines both the count read
by FindAndDelete and the data address used by its comparison loop. -/
theorem ItemBuiltPush.count
    (b : ItemBuiltPush hash signature key ptr address array buffer s t done last)
    (limit : signature.length ≤ 520) :
    let n := (Script.pushEncoding signature).length
    readLE last.mem (pushObject + 28) 4 = word (physicalCount n) ∧
    (if n ≤ 28 then buffer = pushObject
      else buffer = signatureBuffer ∧ readLE last.mem pushObject 8 = signatureBuffer) := by
  have store := b.pushed.returned.storage.2
  rw [b.pushed.returned.storage.1] at store
  obtain ⟨_, _, _, _, _, _, _, _, _, route⟩ := b.path
  dsimp only
  rw [physicalCount]
  rcases route with ⟨short, inline, _⟩ | ⟨large, indirect, _⟩
  · have fits := Nat.le_of_not_gt (mt (Spend.signatureGrowth limit).mp (Nat.not_lt.mpr short))
    rw [ite_eq_left fits, ite_eq_left fits]
    rcases store with ⟨count, _⟩ | ⟨_, ptrEq⟩
    · exact ⟨count, inline⟩
    have src := b.pushed.returned.bytes
    rw [inline, Spend.signaturePush limit, Spend.signatureHeader_eq limit,
      ite_eq_left (by omega)] at src
    have first : last.mem pushObject = (UInt8.ofNat signature.length).toBitVec :=
      src.contents 0 (by simp)
    rw [selfAddress (ptrEq.trans inline)] at first
    have e := congrArg BitVec.toNat first
    change 48 = signature.length % 256 at e
    omega
  have big := (Spend.signatureGrowth limit).mpr large
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  rcases store with ⟨_, small, _⟩ | ⟨count, ptrEq⟩
  · omega
  exact ⟨count, indirect, ptrEq.trans indirect⟩

/-- The matched caller supplies the exact two scripts and a nonempty
search pattern, including the final hash-type byte. -/
theorem ItemBuiltPush.objects
    (b : ItemBuiltPush hash signature key ptr address array buffer s t done last)
    (limit : signature.length ≤ 520) : FindObjects hash signature buffer last.mem := by
  obtain ⟨count, data⟩ := b.count limit
  refine ⟨b.pushed.source, b.pushed.inlineCode, b.pushed.locking.2,
    ⟨?_, Spend.signatureTotal limit⟩, count, data, b.pushed.returned.bytes⟩
  rw [Spend.signaturePush_length limit]
  split_ifs <;> omega

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
