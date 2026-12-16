import BtcLean.Impl.ISA.X86.EngineWitnessSigningWireSecondBytes

/-!
  # The original x86-64 signing routine across both hash calls

  Checked claims:
  * The measured signing function and its earlier helper mappings survive both SHA responses.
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

variable {sp : Word} {origin : Memory}

/-- The first digest and its private caller words stay outside all
image ranges retained from the original selected transaction. -/
theorem WireSumGrant.kept (grant : WireSumGrant p scratch prior s t) :
    Core.Heap.Preserved live old 296 s.mem t.mem := by
  have frame : HashFrame s.mem t.mem 544 := by
    intro a k stack digest
    exact grant.read (stack.storeField 0 (shaScratch driverSP) (by decide))
      (stack.storeField (shaScratch driverSP + 8) 32 (by decide))
      (digest.storeField 512 32 (by decide))
  exact frame.kept (by decide)

/-- The second response stays within the ordinary call stack and result slots. -/
theorem SecondGrant.kept (grant : SecondGrant p scratch prior u v) :
    Core.Heap.Preserved live old 296 u.mem v.mem :=
  fun _ _ seen safe => grant.read (outside (by decide) (by decide) seen safe)
    (outside (by decide) (by decide) seen safe)

/-- Both pushes and the interim SHA response retain the original
signing routine, without another image installation premise. -/
theorem WireSumGrant.retained (grant : WireSumGrant p scratch prior s t)
    (state : MessageReady origin prior z)
    (one : Framed z.mem s.mem driverSP 8) (two : Framed t.mem u.mem driverSP 8) :
    PatternCode u.mem := by
  have kept {m heap : Memory} (push : Framed m heap driverSP 8) :
      Core.Heap.Preserved live old 296 m heap :=
    fun _ _ seen safe => push _ _ (outside (by decide) (by decide) seen safe)
  exact state.data.code.after ((kept one).trans (grant.kept.trans (kept two)))

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
