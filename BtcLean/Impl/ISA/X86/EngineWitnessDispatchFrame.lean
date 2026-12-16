import BtcLean.Impl.ISA.X86.EngineWitnessDispatchCall

/-!
  # Frame of the checker record

  Checked claims:
  * Only the 160-byte temporary changes before the checker.
  * The call supplies the precise return address and retains the image.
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

open BtcLean.Impl.ISA.RV64.EngineWitness (low)
variable {o j l z result out dest : State} {link : Word} {bytes : List UInt8}


/-- Both sets of stores and the final pushed link fit below the original BP. -/
theorem DispatchCall.frame (call : DispatchCall y d) : Framed y.mem d.mem removalSP 160 := by
  intro addr n gap
  have upper := gap.storeField 8 152 le_rfl
  erw [call.mem, dispatchMem, (gap.storeField 0 8 (by decide)).read_store]
  exact (dispatchFields_frame _ _ upper).trans (checkBlankMem_frame _ _ upper)

/-- The earlier frame survives the record build. -/
theorem DispatchCall.upper (call : DispatchCall y d) (old : CheckUpper j.mem y.mem) :
    CheckUpper j.mem d.mem := by
  intro addr n lo hi
  exact (call.frame _ _ (separate (by decide) (hi.trans (by decide)) (.inl
    (le_trans (by decide) lo)))).trans (old _ _ lo hi)

/-- The linked text and external objects survive the record build. -/
theorem DispatchCall.kept (call : DispatchCall y d) :
    Core.Heap.Preserved live old 296 y.mem d.mem :=
  fun _ _ held gap => call.frame _ _ (outside (by decide) (by decide) held gap)

/-- The link points to the instruction immediately after the checker call. -/
theorem DispatchCall.pushed (call : DispatchCall y d) :
    readLE d.mem (d.regs 4) 8 = btcdAMD64BaseSigVerifierVerifyBase + 269 := by
  rw [call.caller.1, call.mem, dispatchMem, readLE_store64]

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
