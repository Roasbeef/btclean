import BtcLean.Impl.ISA.X86.VerifyUnlockModePayload
import BtcLean.Impl.ISA.X86.VerifyUnlockScanSelected

/-!
  # The selected length-prefixed script for a regular method

  The two real reader traversals feed the actual length and payload writes.

  Checked claims:
  * The receiver gains the exact counted script under either input selection.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate Segment)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Eval.LegacyHash
open Core.Legacy (checker transaction BodyAt)
open VerifyWitness (sp)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {ptr address array : Word} {m heap : Memory}
  {v u t d ctor back call out : State} {tx : Tx} {input : TxIn} {i : Nat} {coin : Coin}
  {j n : Nat} {bytes data : List UInt8} {start s y next : State} {scratch first second : Memory}

open BtcLean.Serialize

variable {body : TxBody} {mid : State}

open BtcLean.Impl.ISA.TokenizerImages
variable {pos : Nat} {counting : Bool}

variable {method : UInt8}

/-- The two real scans enclose the length write, then the payload
write returns directly to the original sequence load. -/
def ModeScriptWrites (s out : State) (i j : Nat) (bytes code : List UInt8)
    (first second : Memory) : Prop :=
  ∃ counted call back walked, ModePass true i j code.length s counted ∧
    InputLength counted call back (coreAMD64SignatureHashBase + 553)
      code.length bytes first first ∧
    ModePass false i j code.length back walked ∧
    InputWrite walked out j (coreAMD64SignatureHashBase + 903)
      (bytes ++ CompactSize.encode (UInt64.ofNat code.length)) code second ∧
    readLE out.mem (hashSP + 16) 8 = word (104 * i)

/-- The measured payload write returns to the sequence load. -/
theorem ModeScriptWrites.site (h : ModeScriptWrites s out i j bytes data first second) :
    out.pc = coreAMD64SignatureHashBase + 903 := by
  obtain ⟨_, _, _, _, _, _, _, write, _⟩ := h
  exact write.pc

/-- The selected program's two scans, count and payload contribute
exactly the length-prefixed script with two independent scratch areas. -/
theorem ModeCursor.writeScript
    (h : ModeCursor method body i coin hash signature j bytes s)
    (site : s.pc = coreAMD64SignatureHashBase + 397)
    (offset : readLE s.mem (hashSP + 16) 8 = word (104 * i))
    (fits : bytes.length ≤ 2 ^ 22 + 36) (first second : Memory) :
    let code := Spend.keyHashCode hash signature
    ∃ out, ModeScriptWrites s out i j bytes code first second ∧
      readLE out.mem (hashSP + 16) 8 = word (104 * i) ∧
      ModeCursor method body i coin hash signature j (scriptChunk bytes code) out := by
  intro code
  obtain ⟨counted, pass, ready⟩ := h.countScript site offset
  obtain ⟨call, back, size, pc, atRecord, ptr, refs, live⟩ :=
    ready.scriptLength pass (by omega) first
  obtain ⟨walked, scan, done⟩ := live.spanScript pc atRecord ptr refs
  have space : (bytes ++ CompactSize.encode (UInt64.ofNat code.length)).length +
      code.length < 2 ^ 64 := by
    have len : code.length = 4 ∨ code.length = 25 := h.source.inlineCode.2.1
    have width : (CompactSize.encode (UInt64.ofNat code.length)).length = 1 := by
      rcases len with len | len <;> rw [len] <;> rfl
    rw [List.length_append, width]
    omega
  obtain ⟨out, written, record, cursor⟩ := done.scriptPayload scan space second
  exact ⟨out, ⟨counted, call, back, walked, pass, size, scan, written, record⟩, record, cursor⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
