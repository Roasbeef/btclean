import BtcLean.Impl.ISA.X86.EngineWitnessSigningWireSecondReply

/-!
  # The x86-64 frame after the second SHA result

  Checked claims:
  * The original two callers and pinned code survive the result, three spills and private bytes.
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

/-- The service alters only its own private stack, the 32-byte
result and its three subsequent argument words. -/
theorem SecondGrant.read (grant : SecondGrant p scratch prior u v) {a : Word} {k : Nat}
    (lower : DisjointRead 0x7000 (shaScratch driverSP) a k)
    (upper : DisjointRead (driverSP + 8) 56 a k) :
    readLE v.mem a k = readLE u.mem a k := by
  rw [← grant.call.caller.1] at lower upper
  rw [grant.mem, shaEffect, clobber_frame _ _ _ _ _ lower,
    shaResult_frame _ _ _ _ _ _ _ upper]

/-- The actual driver and return slots still describe the same signing invocation. -/
theorem SecondGrant.held (grant : SecondGrant p scratch prior u v) : DriverHeld v.mem := by
  have kept : Core.Heap.Preserved live old 296 u.mem v.mem :=
    fun _ _ seen safe => grant.read (outside (by decide) (by decide) seen safe)
      (outside (by decide) (by decide) seen safe)
  apply grant.call.held.after kept
  · exact grant.read (separate (by decide) (by decide) (by decide))
      (separate (by decide) (by decide) (by decide))
  intro a lo hi
  exact grant.read (separate (by decide) (hi.trans (by decide)) (.inl (le_trans (by decide) lo)))
    (separate (by decide) (hi.trans (by decide)) (.inl (le_trans (by decide) lo)))

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
