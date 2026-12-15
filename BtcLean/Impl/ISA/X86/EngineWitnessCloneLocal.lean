import BtcLean.Impl.ISA.X86.EngineWitnessClonePair

/-!
  # Fields of the copied transaction header

  Checked claims:
  * The eight live fields survive later stores and allocation responses.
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

/-- The local message preserves both scalars and identifies the
newly allocated tables with their original bounds. -/
structure CloneLocal (body : TxBody) (m : Memory) : Prop where
  /-- The transaction version survives the four-byte load and store. -/
  version : (readLE m (cloneSP + 136) 4).truncate 32 = body.version.toBitVec
  /-- The first nonempty pointer table has been saved. -/
  inputs : readLE m (cloneSP + 144) 8 = TxCopy.inputTable
  /-- The input length matches the source. -/
  count : readLE m (cloneSP + 152) 8 = word body.inputs.val.length
  /-- The input capacity is the input count. -/
  capacity : readLE m (cloneSP + 160) 8 = word body.inputs.val.length
  /-- The second table may instead be the empty slice placeholder. -/
  outputs : readLE m (cloneSP + 168) 8 = CloneArray.outPtrs.address body.outputs.val.length
  /-- The output length matches the source. -/
  length : readLE m (cloneSP + 176) 8 = word body.outputs.val.length
  /-- The output capacity is the output count. -/
  room : readLE m (cloneSP + 184) 8 = word body.outputs.val.length
  /-- The last field contains the source lock time. -/
  lock : (readLE m (cloneSP + 192) 4).truncate 32 = body.lockTime.toBitVec

/-- A later write outside this header preserves all the local fields. -/
theorem CloneLocal.after (fields : CloneLocal body m)
    (same : ∀ (off : Word) (n : Nat), 136 ≤ off.toNat → off.toNat + n ≤ 200 →
      readLE heap (cloneSP + off) n = readLE m (cloneSP + off) n) :
    CloneLocal body heap := by
  cases fields
  constructor <;> rw [same _ _ (by decide) (by decide)] <;> assumption

/-- Any saved word above or below the 64-byte header preserves all eight fields. -/
theorem CloneLocal.save (fields : CloneLocal body m) {pos val : Word}
    (gap : pos.toNat + 8 ≤ 136 ∨ 200 ≤ pos.toNat) (fit : pos.toNat + 8 ≤ 248) :
    CloneLocal body (storeLE 8 m (cloneSP + pos) val) := by
  apply fields.after
  intro off n lo hi
  apply DisjointRead.read_field
  intro j
  rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- The header is above the allocator's private stack and below each fresh range. -/
theorem CloneReply.localFields {p : Permissions} {site : CloneArray} {n : Nat}
    {space : TxCopy.Allocation p site.base (site.width * n)}
    (reply : CloneReply site n space scratch a b) (header : CloneLocal body a.mem) :
    CloneLocal body b.mem := by
  apply header.after
  intro off n lo hi
  apply reply.read
  · rw [BitVec.toNat_add]
    have : cloneSP.toNat + 200 < 2 ^ 64 := by decide
    omega
  rw [BitVec.toNat_add]
  have : cloneSP.toNat + 200 ≤ site.base.toNat := by cases site <;> decide
  omega

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
