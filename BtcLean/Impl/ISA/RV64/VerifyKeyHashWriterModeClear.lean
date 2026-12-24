import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterModeZero

/-!
  # Writing the replacement sequence to the RV64 SHA stream

  The actual stored word determines the request. Every allowed
  reply resumes at the count branch with that word appended.

  Checked claims:
  * The measured four-byte slice encodes zero.
  * The caller slot and both loop counters remain valid at the join.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter.Modes

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access readable writable executable imageIndex)
open VerifyWitness (away)
open Tokenizer (word)
open Scan (Framed)
open Core.Legacy (transaction HeaderAt caller)

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m heap : Memory} {s t u v w : State}
variable {method : UInt8} {body : TxBody} {i j : Nat} {bytes script signature : List UInt8}
  {entry : State}

open Core.Legacy (inputPrefix)
open BtcLean.Serialize
open Core.Legacy (inputCount inputSource selectedInput)
open BtcLean.Script.Sighash (anyoneCanPay isNone isSingle)

/-- One measured zero write followed by its checked return path. -/
def ClearThrough (bytes : List UInt8) (s : State) (next : State → Prop) : Prop :=
  WriteThrough bytes (Codec.encode (0 : UInt32)) (coreRV64SignatureHashBase + 882) s fun back =>
    ∃ out, CheckedTrace permissions back out ∧ next out

variable {P Q : State → Prop}

/-- Extending the successor retains the actual zero request. -/
theorem ClearThrough.extend (h : ClearThrough bytes s P)
    (step : ∀ {out}, P out → Q out) : ClearThrough bytes s Q := by
  apply WriteThrough.extend h
  rintro back ⟨out, run, done⟩
  exact ⟨out, run, step done⟩

/-- The replacement sequence path has a concrete reply and successor. -/
theorem ClearThrough.witness (h : ClearThrough bytes s P) : ∃ out, P out := by
  obtain ⟨_, _, _, _, _, out, _, done⟩ := WriteThrough.witness h
  exact ⟨out, done⟩

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The emitted four zero bytes and the checked count branch
advance the caller to the next effective input position. -/
theorem Cursor.clear (h : Cursor entry body i j method bytes s)
    (pc : s.pc = coreRV64SignatureHashBase + 870)
    (image : ScriptImage script entry.mem) (size : script.length ≤ 10000)
    (limits : Spend.TxLimits body) (active : j < inputCount body method.toUInt32)
    (fits : bytes.length + 4 < 2 ^ 64) :
    ClearThrough bytes s (Position entry body i (j + 1) method
      (bytes ++ Codec.encode (0 : UInt32))) := by
  obtain ⟨mapped, ex⟩ := (h.writes.image image).signatureHash size
  obtain ⟨call, path, target, link, ctx, ptr, len, regs, mem⟩ :=
    zeroCall mapped ex h.regs
  rw [← pc] at path
  have live := h.localStore regs (by
    rw [mem]
    exact fun _ _ gap => (gap.storeField 76 4 (by decide)).read_store _ _)
  have req : Request bytes (Codec.encode (0 : UInt32)) (coreRV64SignatureHashBase + 882) call := by
    refine live.request image size target link ⟨by decide, ex.2.field 882 2 (by decide)⟩
      ctx ptr ?_ fits ?_ ?_
    · rw [len]
      rfl
    · exact ⟨readable (by decide), away (by decide), away (by decide)⟩
    rw [mem, len]
    exact SerializerWord.read32 (v := 0) (readLE_store32 _ _ 0)
  refine ⟨call, path, req, ?_⟩
  intro back reply
  obtain ⟨site, _, after⟩ := live.returned req reply
  have current := ((after.writes.image image).signatureHash size).1
  let atTest := {back with pc := coreRV64SignatureHashBase + 678}
  have jump : CheckedTrace permissions back atTest := by
    have trace := zeroBack (r := back.regs) current ex
    rw [← site] at trace
    exact trace
  have same : Cursor entry body i j method (bytes ++ Codec.encode (0 : UInt32)) atTest :=
    ⟨after.regs, after.saved, after.slots, after.writes, after.stream⟩
  obtain ⟨out, step, done⟩ := same.next image size limits active rfl
  exact ⟨out, jump.trans step, done⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter.Modes
