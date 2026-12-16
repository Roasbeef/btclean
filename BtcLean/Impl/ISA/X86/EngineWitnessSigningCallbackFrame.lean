import BtcLean.Impl.ISA.X86.EngineWitnessSigningCallbackCall

/-!
  # The preserved callback resources

  Checked claims:
  * The pushed +165 link leaves all installed methods, the two
    return slots and the callback data intact.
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


/-- The pushed link lies in the stack part of the assertion frame. -/
theorem CallbackCall.push (call : CallbackCall x e c) : WriterFrame e.mem c.mem := by
  intro a n stack _
  rw [call.mem]
  exact DisjointRead.read_store (stack.storeField (shaScratch driverSP) 8 (by omega)) _ _

/-- The digest and dynamic writer table stay inside the original
160-byte range even after the checked link write. -/
theorem CallbackCall.frame (call : CallbackCall x e c) (state : TableState x e) :
    HashFrame x.mem c.mem 160 := by
  intro a n stack gap
  exact (call.push.widen a n stack gap).trans (state.frame a n stack gap)

/-- The callback can read the executable entry, actual copied header
address and full method directly through its DX closure pointer. -/
theorem CallbackCall.capture (call : CallbackCall x e c) (state : TableState x e)
    (writer : SigningWriter tx i hash sig method w g x) :
    readLE c.mem (c.regs 2) 8 = c.pc ∧
    readLE c.mem (c.regs 2 + 8) 8 = signingSP + 72 ∧
    (readLE c.mem (c.regs 2 + 16) 4).truncate 32 = method.toUInt32.toBitVec := by
  have frame := call.frame state
  obtain ⟨pc, addr, kind, _⟩ := writer.capture
  rw [call.closure, call.pc, writer.call.arg]
  rw [writer.call.arg] at pc addr kind
  rw [frame.read (by decide) (by decide) (by decide),
    frame.read (addr := signingSP + 208 + 8) (by decide) (by decide) (by decide),
    frame.read (addr := signingSP + 208 + 16) (by decide) (by decide) (by decide)]
  exact ⟨pc, addr, kind⟩

/-- The same four table words are readable through the actual AX
argument at callback entry. -/
theorem CallbackCall.table (call : CallbackCall x e c) (grant : WriterGrant scratch d e) :
    readLE c.mem (c.regs 0) 8 = btcdAMD64WriterTypeBase ∧
    readLE c.mem (c.regs 0 + 8) 8 = btcdAMD64ShaDigestPointerTypeBase ∧
    readLE c.mem (c.regs 0 + 16) 8 = 0 ∧
    readLE c.mem (c.regs 0 + 24) 8 = btcdAMD64ShaWriteBase := by
  rw [call.args.1, call.mem]
  simp (disch := exact separate (by decide) (by decide) (by decide))
    only [DisjointRead.read_store]
  exact grant.fields

/-- The callback and driver have their actual return links in the
stack. The driver can still reload its saved BP. -/
theorem CallbackCall.links (call : CallbackCall x e c) (state : TableState x e) :
    readLE c.mem driverSP 8 = btcdAMD64DoubleHashRawBase + 165 ∧
    readLE c.mem (driverSP + 104) 8 = signingSP + 240 ∧
    readLE c.mem signingSP 8 = btcdAMD64CalcSignatureHashBase + 668 := by
  refine ⟨by rw [call.mem, readLE_store64], ?_, ?_⟩
  · exact (call.push.read (by decide) (by decide)).trans state.saved.1
  exact (call.push.read (by decide) (by decide)).trans state.saved.2

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
