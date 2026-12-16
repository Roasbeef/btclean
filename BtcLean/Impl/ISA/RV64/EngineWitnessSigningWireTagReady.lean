import BtcLean.Impl.ISA.RV64.EngineWitnessSigningWireTagFrame

/-!
  # The hash type allocation reaches its checked continuation

  Checked claims:
  * The same request supplies the size, saved writer and original method pointer.
  * Every scratch choice produces the exact fresh slice at the +98 continuation.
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

/-- The writer can continue with the new slice and all three interfaces. -/
structure TagReady (baseMem : Memory) (method : UInt8) (prior : List UInt8) (b : State) : Prop where
  /-- All earlier writer and SHA fields survive. -/
  ready : WireWriter b.mem prior
  /-- The caller and its support remain live. -/
  support : WriterSupport baseMem b.mem
  /-- All interface pairs and both prior links are retained. -/
  slots : TagSlots method b.mem
  /-- The returned allocation is accessible. -/
  fresh : Allocated permissions (bufferLive tagSP tagPtr) tagSP tagPtr 4
  /-- The saved length is still four. -/
  saved : readLE b.mem (tagSP + 88) 8 = 4
  /-- BinaryWrite resumes at the instruction following the allocation call. -/
  pc : b.pc = btcdRV64BinaryWriteBase + 98
  /-- The actual caller stack and thread resume. -/
  caller : b.regs 2 = tagSP ∧ b.regs 27 = 0x6000
  /-- The first return register names the allocated buffer. -/
  ptr : b.regs 10 = tagPtr

/-- The actual grant restores the caller with its size and interface values. -/
theorem TagGrant.resumeAt (grant : TagGrant scratch a b)
    (call : TagRequest baseMem method prior a) :
    TagReady baseMem method prior b := by
  refine ⟨grant.writer call.ready, call.support.after grant.kept ?_, grant.slots call.slots,
    grant.fresh, ?_, grant.caller.1.trans call.link,
    ⟨grant.caller.2.1.trans call.caller.1, grant.caller.2.2.1.trans call.caller.2⟩, grant.ptr⟩
  · intro p k lo hi
    exact grant.read (le_trans (by decide) lo) (hi.trans (by decide))
  rw [grant.read (by decide) (by decide), call.saved]

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
