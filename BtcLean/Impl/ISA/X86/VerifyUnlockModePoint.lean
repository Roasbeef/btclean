import BtcLean.Impl.ISA.Core.LegacyInputProgress
import BtcLean.Impl.ISA.X86.VerifyUnlockModeIndex

/-!
  # Both outpoint writes at an effective x86-64 input position

  Checked claims:
  * The two actual writer calls use one original input record.
  * Both intermediate hash states agree with the independent preimage.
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
open Core.Legacy (inputSource inputCount inputSource_valid)
open BtcLean.Script.Sighash (anyoneCanPay)

variable {method : UInt8} {body : TxBody} {x : TxIn} {mid : State}

/-- The checked traversal, first 32-byte transaction-ID write and next
four-byte output-number write use one current input and receiver. -/
def ModePointWrites (method : UInt8) (i : Nat) (s mid out : State) (j : Nat)
    (bytes : List UInt8) (x : TxIn) (first second : Memory) : Prop :=
  (∃ arm, CheckedTrace permissions s arm ∧ arm.mem = s.mem ∧
    arm.pc = coreAMD64SignatureHashBase + idSite method ∧
    InputWrite arm mid j (coreAMD64SignatureHashBase + idReturn method)
      bytes x.prevout.txid.bytes first) ∧
  InputWrite mid out j (coreAMD64SignatureHashBase + pointReturn method)
    (bytes ++ x.prevout.txid.bytes)
    (Codec.encode x.prevout.vout) second ∧
  PointOffset method i j out

/-- The two measured outpoint writes change only the permitted loop frame. -/
theorem ModePointWrites.frame
    (h : ModePointWrites method i s mid out j bytes x first second) :
    InputFrame s.mem out.mem := by
  obtain ⟨⟨arm, _, same, _, a⟩, b, _⟩ := h
  rw [← same]
  exact a.frame.trans b.frame

/-- The second return targets the script selection for that same mode. -/
theorem ModePointWrites.pc
    (h : ModePointWrites method i s mid out j bytes x first second) :
    out.pc = coreAMD64SignatureHashBase + pointReturn method := h.2.1.pc

/-- Each active input writes its original outpoint regardless of which
position the checker selected. Both replies have their own scratch. -/
theorem ModeCursor.point (size : hash.length = 20)
    (h : ModeCursor method body i coin hash signature j
      (modeBytes method body i hash signature size j) s)
    (pc : s.pc = coreAMD64SignatureHashBase + 324)
    (saved : anyoneCanPay method.toUInt32 → readLE s.mem (hashSP + 72) 8 = word (104 * i))
    (active : j < inputCount body method.toUInt32)
    (first second : Memory) :
    let prefixBytes := modeBytes method body i hash signature size j
    let x := body.inputs.val[inputSource i j method.toUInt32]'
      (inputSource_valid h.source.valid active)
    ∃ mid out, ModePointWrites method i s mid out j prefixBytes x first second ∧
      ModeCursor method body i coin hash signature j
        (prefixBytes ++ x.prevout.txid.bytes ++ Codec.encode x.prevout.vout) out := by
  intro prefixBytes x
  obtain ⟨arm, path, site, same, start, vector⟩ := h.vector pc
  have lim : prefixBytes.length ≤ 2 ^ 22 := Spend.SerializerInputs.bound h.source.limits size j
  have pos := inputSource_valid h.source.valid active
  have keep : anyoneCanPay method.toUInt32 → readLE arm.mem (hashSP + 72) 8 = word (104 * i) :=
    by rw [same]; exact saved
  obtain ⟨mid, prior, ptr, offset, hashed⟩ := vector.writeTxid site start keep pos lim first
  have fit : (prefixBytes ++ x.prevout.txid.bytes).length ≤ 2 ^ 22 + 32 := by
    rw [List.length_append]
    exact Nat.add_le_add lim x.prevout.txid.property.le
  obtain ⟨out, next, pos, done⟩ := hashed.writeVout prior.pc ptr offset pos fit second
  exact ⟨mid, out, ⟨⟨arm, path, same, site, prior⟩, next, pos⟩, done⟩

/-- The intermediate and final SHA states represent exactly the Script
prefix through this transaction ID and this full outpoint, respectively. -/
theorem ModePointWrites.preimage (valid : i < body.inputs.val.length) (size : hash.length = 20)
    (regular : ¬(Script.Sighash.isSingle method.toUInt32 ∧ body.outputs.val.length ≤ i))
    (active : j < inputCount body method.toUInt32)
    (h : ModePointWrites method i s mid out j (modeBytes method body i hash signature size j)
      (body.inputs.val[inputSource i j method.toUInt32]'(inputSource_valid valid active))
      first second) :
    let pre :=
      Script.Sighash.legacyPreimage (Spend.keyHashCode hash signature) body i method.toUInt32
    let n := (modeBytes method body i hash signature size j).length
    Core.Sha.Buffered mid.mem writerContext (pre.take (n + 32)) ∧
      Core.Sha.Buffered out.mem writerContext (pre.take (n + 36)) := by
  intro pre n
  obtain ⟨⟨_, _, _, _, _, _, a⟩, ⟨_, _, b⟩, _⟩ := h
  let row := body.inputs.val[inputSource i j method.toUInt32]'(inputSource_valid valid active)
  let id := modeBytes method body i hash signature size j ++ row.prevout.txid.bytes
  have eq : pre.take (id ++ Codec.encode row.prevout.vout).length =
      id ++ Codec.encode row.prevout.vout :=
    Core.Legacy.sourceOutpoint_take valid regular size active
  have width : id.length = n + 32 := by
    exact (List.length_append ..).trans (congrArg (n + ·) row.prevout.txid.property)
  have len : (Codec.encode row.prevout.vout).length = 4 := rfl
  have initial : id <+: pre := (List.prefix_append _ _).trans
    (show id ++ Codec.encode row.prevout.vout <+: pre by rw [← eq]; exact List.take_prefix _ _)
  obtain ⟨tail, all⟩ := initial
  rw [List.length_append, width, len, Nat.add_assoc] at eq
  refine ⟨?_, eq.symm ▸ b.data⟩
  rw [← all, ← width, List.take_left]
  exact a.data

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
