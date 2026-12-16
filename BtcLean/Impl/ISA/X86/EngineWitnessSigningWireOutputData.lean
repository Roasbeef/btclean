import BtcLean.Impl.ISA.X86.EngineWitnessSigningWireWalk
import BtcLean.Impl.ISA.Spend.TxCopyOutputIndexed
import BtcLean.Impl.ISA.Spend.SerializerOutputs

/-!
  # The measured x86-64 output vector

  Checked claims:
  * All original output scripts survive the ordered input writes.
  * The edited length is the actual count in the working header.
  * Every active output slot addresses its effective amount and script.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead storeLE readLE_store64)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.EngineWitness (old live window separate outside interval)
open BtcLean.Impl.ISA.X86.NewEngine BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.RV64 (Span Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (Loaded)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {body : TxBody} {i n : Nat} {method : UInt8} {ptr : Word} {code : List UInt8}
  {m heap scratch first second third fourth : Memory}
  {s t u v a b c d e f g j k x y z : State} {p : Permissions}

variable {tx : Tx} {hash sig : List UInt8} {w : State}
  {input : TxIn} {signature key : Script.Token}

open BtcLean.Impl.ISA.SerializerChannel (buffer)
open BtcLean.Serialize

variable {q r : State} {link : Word} {prior payload : List UInt8}

variable {sp : Word}

/-- The original output scripts fit below the hash objects, even when
the final script is empty and the preceding scripts fill the pool. -/
theorem outputScriptRange (limits : TxLimits body) (j : Nat) (hj : j < body.outputs.val.length) :
    0x3200000 ≤ (TxFixture.outputScript body j).toNat ∧
      (TxFixture.outputScript body j).toNat + body.outputs.val[j].scriptPubKey.code.val.length ≤
        0x3300000 := by
  let xs := body.outputs.val.map (fun x => x.scriptPubKey.code.val)
  have bound : xs.flatten.length ≤ 2 ^ 20 := by
    simpa only [xs, List.length_flatten, List.map_map, Function.comp_def]
      using limits.locking
  have fit : j < xs.length := by simpa only [xs, List.length_map] using hj
  have sum : (xs.take j).flatten.length + body.outputs.val[j].scriptPubKey.code.val.length ≤
      xs.flatten.length := by
    have eq : xs[j].length = body.outputs.val[j].scriptPubKey.code.val.length := by
      simp only [xs, List.getElem_map]
    conv => rhs; rw [← List.take_append_drop j xs]
    rw [List.flatten_append, List.drop_eq_getElem_cons fit, List.flatten_cons,
      List.length_append, List.length_append, eq]
    omega
  have address : (TxFixture.outputScript body j).toNat =
      0x3200000 + (xs.take j).flatten.length := by
    rw [TxFixture.outputScript, TxFixture.scriptPtr, BitVec.toNat_add, word, BitVec.toNat_ofNat]
    change (0x3200000 + (xs.take j).flatten.length % _) % _ = _
    omega
  omega

/-- The retained heap contains the original bytes at every script address. -/
theorem WireBody.outputBytes (ctx : WireBody tx i hash sig method ptr q m)
    (j : Nat) (hj : j < tx.body.outputs.val.length)
    (k : Nat) (hk : k < tx.body.outputs.val[j].scriptPubKey.code.val.length) :
    m (TxFixture.outputScript tx.body j + word k) =
      tx.body.outputs.val[j].scriptPubKey.code.val[k].toBitVec := by
  obtain ⟨lo, hi⟩ := outputScriptRange ctx.space.bounds j hj
  have keep := ctx.frame (TxFixture.outputScript tx.body j + word k) 1
  have range : 0x3200000 ≤ (TxFixture.outputScript tx.body j + word k).toNat ∧
      (TxFixture.outputScript tx.body j + word k).toNat + 1 ≤ 0x3300000 := by
    simp only [BitVec.toNat_add, word, BitVec.toNat_ofNat]
    omega
  have same := keep
    (separate (by decide) (range.2.trans (by decide)) (.inl (le_trans (by decide) range.1)))
    (separate (by decide) (range.2.trans (by decide)) (.inr (range.2.trans (by decide))))
  rw [BtcLean.Impl.Btcd.RiscV.readByte, BtcLean.Impl.Btcd.RiscV.readByte] at same
  apply Eq.trans _ ((ctx.data.original.output j hj).2.2 k hk)
  simpa [BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) same

/-- The actual effective output count can only shorten the original list. -/
theorem WireBody.outputLength (ctx : WireBody tx i hash sig method ptr q m)
    (regular : ¬(Script.Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    ctx.effective.outputs.val.length =
      TxCopy.outputCount i tx.body.outputs.val.length method.toUInt32 ∧
    ctx.effective.outputs.val.length ≤ 2 ^ 17 := by
  obtain ⟨len, upper⟩ := (ctx.frame.serializerArrays ctx.data.arrays).outputs.measured regular
    ((ctx.frame.serializerHeader ctx.data.header).outputSlice regular) ctx.outputBytes
  exact ⟨len, upper.trans ctx.space.bounds.outputs⟩

/-- Each active slot identifies the actual copied row, carrying the
blank or original output selected by the signing method. -/
theorem WireBody.outputIndexed (ctx : WireBody tx i hash sig method ptr q m)
    (regular : ¬(Script.Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i))
    (active : n < ctx.effective.outputs.val.length) :
    TxCopy.OutputIndexed m (signingSP + 72 + 32) tx.body i n method.toUInt32
      ctx.effective.outputs.val[n] :=
  (ctx.frame.serializerArrays ctx.data.arrays).outputs.indexed
    (code := LegacyInputs.keyHashScript hash sig ctx.size) regular
    ((ctx.frame.serializerHeader ctx.data.header).outputSlice regular) ctx.outputBytes active

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
