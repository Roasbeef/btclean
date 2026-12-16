import BtcLean.Impl.ISA.RV64.EngineWitnessSigningWireOutputWalk
import BtcLean.Impl.ISA.RV64.ExecuteWireLockReturn

/-!
  # The RV64 lock-time writer frame

  Checked claims:
  * The four scratch stores preserve the working body and return link.
  * The SHA effect preserves the active defer and all original signing fields.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {baseMem : Memory}

variable {m heap scratch : Memory} {t c a b u v : State}
  {body : TxBody} {i : Nat} {method : UInt8} {ptr : Word} {code : List UInt8}

open BtcLean.Script.Sighash

variable {y z j s w x : State} {h sig : List UInt8} {input : TxIn}
  {signature key : Script.Token} {tx : Tx}

variable {d e f g k : State}

open BtcLean.Impl.ISA.SerializerChannel (buffer)
open BtcLean.Serialize

variable {prior payload : List UInt8} {n extent : Nat} {sp link dst : Word}

/-- The scratch-buffer write is separate from all live caller data. -/
theorem WireBody.buffered (ctx : WireBody baseMem tx i h sig method ptr m)
    (frame : Framed m heap buffer 8) : WireBody baseMem tx i h sig method ptr heap := by
  have data : BodyFrame m heap := fun a k _ safe => frame a k safe
  refine ctx.restore data.kept ?_ (frame _ _ (separate (by decide) (by decide) (by decide)))
    (frame _ _ (separate (by decide) (by decide) (by decide)))
    (data.transaction ctx.space.bounds ctx.size ctx.source ctx.data)
  intro a k _ hi
  exact frame _ _ (separate (by decide) (hi.trans hashPtr.isLt.le)
    (.inr (hi.trans (by decide))))

/-- The saved body link below the SHA spills remains available, together
with the earlier signing records, caller and deferred release. -/
theorem WireBody.written (ctx : WireBody baseMem tx i h sig method ptr s.mem)
    (reply : ShaWriteGrant scratch link prior payload s t)
    (top : s.regs 2 = bodySP) (obj : s.regs 10 = hashPtr) :
    WireBody baseMem tx i h sig method ptr t.mem := by
  have above : WireAbove s.mem t.mem (bodySP.toNat + 40) :=
    reply.above top obj (by decide) (by decide)
  refine ctx.restore (reply.driver top obj (by decide) (by decide)).kept
    (fun lo hi => above (le_trans (by decide) lo) hi)
    (reply.savedLink top obj (by decide) (by decide)) (above (by decide) (by decide)) ?_
  apply ctx.data.afterWriter ctx.space.bounds ctx.source
  intro a k stack region
  exact reply.driver top obj (by decide) (by decide) a k stack
    (region.storeField 0 _ (by decide))

/-- The full edited output vector leaves space for the four lock-time bytes. -/
theorem WireBody.lockRoom (ctx : WireBody baseMem tx i h sig method ptr m) :
    (SerializerOutputs.bytes ctx.effective ctx.effective.outputs.val.length).length + 4 <
      2 ^ 64 :=
  lt_of_le_of_lt (Nat.add_le_add_right (SerializerOutputs.bound (i := i)
    (sig := sig) (method := method.toUInt32) ctx.space.bounds ctx.size
      ctx.effective.outputs.val.length) 4) (by decide)

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
