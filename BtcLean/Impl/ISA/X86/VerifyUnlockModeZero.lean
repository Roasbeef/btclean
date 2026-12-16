import BtcLean.Impl.ISA.SerializerWord
import BtcLean.Impl.ISA.X86.VerifyUnlockModePort
import BtcLean.Impl.ISA.X86.EvalLegacyModeZero

/-!
  # Submitting four zero bytes after the empty script

  This call uses the separate +148 local. The effective cursor only
  advances after the write has returned.

  Checked claims:
  * The writer reads the four-byte zero and extends the stream.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate Segment)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Eval.LegacyHash hiding inputCount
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

open BtcLean.Script.Sighash (anyoneCanPay isSingle isNone)
open Core.Legacy (inputCount inputSource selectedInput inputSource_selected inputSource_valid)
variable {work : Fin 5 → Memory} {x : TxIn}

/-- The zero-sequence branch writes the actual local value and
obtains a return with the same input cursor. -/
theorem ModeCursor.zeroSequence
    (h : ModeCursor method body i coin hash signature j bytes s)
    (pc : s.pc = coreAMD64SignatureHashBase + 798)
    (fits : bytes.length + 4 < 2 ^ 64) (scratch : Memory) :
    let seq := Codec.encode (0 : UInt32)
    ∃ out, InputWrite s out j (coreAMD64SignatureHashBase + 830) bytes seq scratch ∧
      ModeCursor method body i coin hash signature j (bytes ++ seq) out := by
  intro seq
  obtain ⟨sp, arg, index, script, ctx, _, _⟩ := h.regs
  obtain ⟨_, call, path, site, fs, mem, top, txPtr, r14, bx, r13, obj, src, len⟩ :=
    zeroSequenceCall (f := s.flags) (fs := s.fsBase) h.source.text.1 h.source.text.2 sp
      (writable (by decide) (by decide)) (writable (by decide) (by decide)) (by decide)
  rw [← pc] at path
  have change (a : Word) (k : Nat) (link : DisjointRead writerLink 8 a k)
      (temp : DisjointRead (hashSP + 148) 4 a k) : readLE call.mem a k = readLE s.mem a k := by
    rw [mem, zeroSequenceFrame]
    exact (link.read_store ..).trans (temp.read_store ..)
  have frame : InputFrame s.mem call.mem :=
    fun a k lo _ hi => change a k (lo.storeField 4160 8 (by decide))
      (hi.storeField 76 4 (by decide))
  have below : Scan.Framed s.mem call.mem writerLink 632 := by
    intro a k gap
    exact change a k (by simpa using gap.storeField 0 8 (by decide))
      (gap.storeField 156 4 (by decide))
  have port : InputPort s call j (coreAMD64SignatureHashBase + 830) bytes seq := by
    refine h.prepare path site fs top ?_ (by decide) (obj.trans ctx)
      ⟨txPtr.trans arg, r14.trans index, bx.trans script, r13.trans ctx⟩ frame below ?_ ?_ ?_ ?_
    · rw [mem, zeroSequenceFrame, writerLink, Scan.read_eight]
    all_goals rw [src, len]
    · exact readable (by decide)
    · exact separate (by decide) (by decide) (by decide)
    · exact separate (by decide) (by decide) (by decide)
    have link : DisjointRead (hashSP - 8) 8 (hashSP + 148) 4 :=
      separate (by decide) (by decide) (by decide)
    apply SerializerWord.read32 (v := 0)
    rw [mem, zeroSequenceFrame, link.read_store, readWriterWord]
    rfl
  exact h.write port fits scratch

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
