import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterScriptWrite

/-!
  # RV64 hashes the exact inline signing bytes

  The payload starts at the original inline address and ends at
  the cursor returned by the second scan. The four-byte case uses
  the shortened object as it stands after deletion.

  Checked claims:
  * The measured load reads exactly the processed script.
  * Every response rejoins the same active row for its sequence.
  * A concrete response reaches this continuation.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter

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
variable {body : TxBody} {i j : Nat} {bytes script signature : List UInt8}
  {entry : State}

open Core.Legacy (inputPrefix)
open BtcLean.Serialize
variable {tx : Tx} {coin : Coin} {input : TxIn}

open BtcLean.Impl.ISA.TokenizerImages
variable {code : List UInt8} {pos n : Nat} {second : Bool}
  {base ptr address array : Word} {key : List UInt8} {method : UInt8}


variable {P Q : State → Prop}

/-- The payload path includes the jump after the actual SHA call. -/
def PayloadThrough (bytes code : List UInt8) (s : State) (next : State → Prop) : Prop :=
  WriteThrough bytes code (coreRV64SignatureHashBase + 548) s fun back =>
    ∃ out, CheckedTrace permissions back out ∧ next out

/-- A continuation from the sequence site uses the same payload request. -/
theorem PayloadThrough.extend (h : PayloadThrough bytes code s P)
    (step : ∀ {out}, P out → Q out) : PayloadThrough bytes code s Q := by
  apply WriteThrough.extend h
  rintro back ⟨out, run, done⟩
  exact ⟨out, run, step done⟩

/-- One permitted payload response reaches the sequence site. -/
theorem PayloadThrough.witness (h : PayloadThrough bytes code s P) : ∃ out, P out := by
  obtain ⟨_, _, _, _, _, out, _, done⟩ := WriteThrough.witness h
  exact ⟨out, done⟩

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- After the second complete pass the caller appends the exact
processed code and reaches the common sequence site at +656. -/
theorem ScanDone.write (h : ScanDone base entry body i bytes code true s)
    (source : ScriptSource script code base entry) (fits : bytes.length + code.length < 2 ^ 64) :
    PayloadThrough bytes code s (AtSequence entry body i i (bytes ++ code)) := by
  obtain ⟨pc, iter, live⟩ := h
  obtain ⟨mapped, ex⟩ := (live.live.writes.image source.image).signatureHash source.size
  obtain ⟨len, contents⟩ := source.ready live.live.writes (Nat.zero_le _)
  rw [List.drop_zero] at contents
  obtain ⟨call, run, target, link, ctx, addr, count, regs, mem⟩ :=
    scanWrite mapped ex live.live.regs live.regs len source.pos iter
  rw [← pc] at run
  have cursor : InputCursor entry body i i bytes call :=
    ⟨regs, by rw [mem]; exact live.live.saved, by rw [mem]; exact live.live.slots,
      by rw [mem]; exact live.live.writes, by rw [mem]; exact live.live.stream⟩
  have request : Request bytes code (coreRV64SignatureHashBase + 548) call := by
    refine cursor.request source.image source.size target link
      ⟨by decide, ex.2.field 548 2 (by decide)⟩ ctx addr ?_ fits (scanSlice source.held.1) ?_
    · rw [count]
      exact Nat.mod_eq_of_lt (by omega)
    rw [mem]
    exact ShaReply.reads count (by omega) contents.contents
  refine ⟨call, run, request, ?_⟩
  intro back reply
  obtain ⟨site, _, after⟩ := cursor.returned request reply
  have slot : readLE back.mem hashFrame 8 = word (104 * i) := by
    rw [request.keeps reply (by rw [regs.1]; exact away (by decide)) (away (by decide)), mem]
    exact live.slot
  have loaded := ((after.writes.image source.image).signatureHash source.size).1
  obtain ⟨out, jump, dest, held, same⟩ := scanReturn loaded ex after.regs
  rw [← site] at jump
  exact ⟨out, jump, dest, by rw [same]; exact slot, held, by rw [same]; exact after.saved,
    by rw [same]; exact after.slots, by rw [same]; exact after.writes,
    by rw [same]; exact after.stream⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter
