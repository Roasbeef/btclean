import BtcLean.Impl.ISA.RV64.EngineWitnessClonePair
import BtcLean.Impl.ISA.RV64.ExecuteCloneInputs

/-!
  # The local transaction header

  Checked claims:
  * The clear and eight writes affect only the 64-byte header.
  * Both pointer tables retain their measured length and capacity.
  * The narrow version and lock time fields match the source bits.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {m heap scratch : Memory} {t c a b u v : State}
  {body : TxBody} {i : Nat} {method : UInt8} {ptr : Word} {code : List UInt8}

/-- The helper zeroes the header and then installs its eight fields. -/
def cloneLocal (m : Memory) (out : Word) : Memory :=
  cloneHeader (storeLE 64 m (cloneSP + 136) 0) cloneSP (window 0 + 8) out

private theorem localWrite {off v : Word} {n : Nat} (fits : (off - 136).toNat + n ≤ 64)
    (prev : Framed m heap (cloneSP + 136) 64) :
    Framed m (storeLE n heap (cloneSP + off) v) (cloneSP + 136) 64 := by
  have eq : cloneSP + 136 + (off - 136) = cloneSP + off := by
    rw [BitVec.add_assoc, BitVec.add_comm (136 : Word), BitVec.sub_add_cancel]
  exact eq ▸ (Framed.write (v := v) fits prev)

/-- The entire initialized object lies between the saved counts and the saved pointers. -/
theorem cloneLocal_frame {out : Word} :
    Framed m (cloneLocal m out) (cloneSP + 136) 64 := by
  unfold cloneLocal cloneHeader
  iterate 8 apply localWrite (by decide)
  exact fun _ _ gap => gap.read_store ..

/-- The original transaction supplies the scalar bits. The two new arrays
supply the pointers, with their own counts as both length and capacity. -/
structure CloneLocal (body : TxBody) (m : Memory) : Prop where
  /-- The transaction version survives the signed load and low word store. -/
  version : readLE m (cloneSP + 136) 4 = body.version.toBitVec.zeroExtend 64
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
  lock : readLE m (cloneSP + 192) 4 = body.lockTime.toBitVec.zeroExtend 64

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

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
