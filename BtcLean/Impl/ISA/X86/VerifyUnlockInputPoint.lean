import BtcLean.Impl.ISA.X86.VerifyUnlockInputTxid
import BtcLean.Impl.ISA.X86.VerifyUnlockInputVout
import BtcLean.Impl.ISA.X86.VerifyUnlockInputStart

/-!
  # The complete outpoint in the ordinary Core signing stream

  The output-number write starts at the actual transaction-ID reply.
  Both source fields belong to the current input. The checker may
  have selected a different input for the signing script.

  Checked claims:
  * The linked cursor reaches the selection comparison at offset 709
    with the whole outpoint buffered and its record offset still live.
  * Both intermediate receiver states equal prefixes of the independent
    legacy signing preimage.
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

variable {body : TxBody} {x : TxIn} {mid : State}

/-- The checked traversal, first 32-byte transaction-ID write and next
four-byte output-number write use one current input and receiver. -/
def PointWrites (s mid out : State) (j : Nat) (bytes : List UInt8) (x : TxIn)
    (first second : Memory) : Prop :=
  (∃ arm, CheckedTrace permissions s arm ∧ arm.mem = s.mem ∧
    arm.pc = coreAMD64SignatureHashBase + 640 ∧
    InputWrite arm mid j (coreAMD64SignatureHashBase + 681) bytes x.prevout.txid.bytes first) ∧
  InputWrite mid out j (coreAMD64SignatureHashBase + 709) (bytes ++ x.prevout.txid.bytes)
    (Codec.encode x.prevout.vout) second ∧
  readLE out.mem (hashSP + 16) 8 = word (104 * j)

/-- The two measured outpoint writes change only the permitted loop frame. -/
theorem PointWrites.frame (h : PointWrites s mid out j bytes x first second) :
    InputFrame s.mem out.mem := by
  obtain ⟨⟨arm, _, same, _, a⟩, b, _⟩ := h
  rw [← same]
  exact a.frame.trans b.frame

/-- The output number returns to the comparison against the selected index. -/
theorem PointWrites.pc (h : PointWrites s mid out j bytes x first second) :
    out.pc = coreAMD64SignatureHashBase + 709 := h.2.1.pc

/-- Each active input writes its original outpoint regardless of which
position the checker selected. Both replies have their own scratch. -/
theorem InputCursor.point (size : hash.length = 20)
    (h : InputCursor body i coin hash signature j (inputBytes body i hash signature size j) s)
    (pc : s.pc = coreAMD64SignatureHashBase + 324) (active : j < body.inputs.val.length)
    (first second : Memory) :
    let prefixBytes := inputBytes body i hash signature size j
    let x := body.inputs.val[j]
    ∃ mid out, PointWrites s mid out j prefixBytes x first second ∧
      InputCursor body i coin hash signature j
        (prefixBytes ++ x.prevout.txid.bytes ++ Codec.encode x.prevout.vout) out := by
  intro prefixBytes x
  obtain ⟨arm, path, site, same, start, vector⟩ := h.vector pc
  have lim : prefixBytes.length ≤ 2 ^ 22 := Spend.SerializerInputs.bound h.source.limits size j
  obtain ⟨mid, prior, ptr, offset, hashed⟩ := vector.writeTxid site start active lim first
  have fit : (prefixBytes ++ x.prevout.txid.bytes).length ≤ 2 ^ 22 + 32 := by
    rw [List.length_append]
    exact Nat.add_le_add lim x.prevout.txid.property.le
  obtain ⟨out, next, pos, done⟩ := hashed.writeVout prior.pc ptr offset active fit second
  exact ⟨mid, out, ⟨⟨arm, path, same, site, prior⟩, next, pos⟩, done⟩

/-- The intermediate and final SHA states represent exactly the Script
prefix through this transaction ID and this full outpoint, respectively. -/
theorem PointWrites.preimage (valid : i < body.inputs.val.length) (size : hash.length = 20)
    (active : j < body.inputs.val.length)
    (h : PointWrites s mid out j (inputBytes body i hash signature size j)
      body.inputs.val[j] first second) :
    let pre := Script.Sighash.legacyPreimage (Spend.keyHashCode hash signature) body i 1
    let n := (inputBytes body i hash signature size j).length
    Core.Sha.Buffered mid.mem writerContext (pre.take (n + 32)) ∧
      Core.Sha.Buffered out.mem writerContext (pre.take (n + 36)) := by
  intro pre n
  obtain ⟨⟨_, _, _, _, _, _, a⟩, ⟨_, _, b⟩, _⟩ := h
  have txid := Core.Legacy.recordTxid_take (sig := signature) valid size active
  have point := Core.Legacy.recordPoint_take (sig := signature) valid size active
  dsimp only at txid point
  have txidLen : body.inputs.val[j].prevout.txid.bytes.length = 32 :=
    body.inputs.val[j].prevout.txid.property
  have numberLen : (Codec.encode body.inputs.val[j].prevout.vout).length = 4 := rfl
  simp only [List.length_append, txidLen, numberLen, Nat.add_assoc] at txid point
  exact ⟨txid.symm ▸ a.data, point.symm ▸ b.data⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
