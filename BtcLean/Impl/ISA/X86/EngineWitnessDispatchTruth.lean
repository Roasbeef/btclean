import BtcLean.Impl.ISA.X86.ExecuteDispatchByte
import BtcLean.Impl.ISA.X86.EngineWitnessDispatchHandler

/-!
  # The one-byte CHECKSIG allocation request

  Checked claims:
  * The linked caller reloads its arguments and requests the original array type.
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


open BtcLean.Impl.ISA.RV64.EngineWitness (Segment)

/-- Checked instructions on the true arm reach newobject with a
pointer-free one-byte array descriptor and the correct caller link. -/
structure TrueRequest (signature : Script.Token) (t k : State) : Prop where
  /-- Both Boolean tests and the direct CALL were checked. -/
  trace : CheckedTrace permissions t k
  /-- The reached callee is the measured allocator. -/
  pc : k.pc = btcdAMD64NewObjectBase
  /-- Stack and ABI agree with the handler. -/
  caller : k.regs 4 = issueSP ∧ k.regs 5 = t.regs 5 ∧ k.regs 14 = 0x6000 ∧
    k.fsBase = t.fsBase ∧ k.regs 46 = 0 ∧ k.regs 47 = 0
  /-- The argument identifies the measured array descriptor. -/
  typ : k.regs 0 = btcdAMD64TrueTypeBase
  /-- The other two registers came from the two saved caller slots. -/
  saved : k.regs 3 = word signature.data.length ∧ k.regs 9 = window 0
  /-- Only the pushed word changes. -/
  mem : k.mem = storeLE 8 t.mem issueSP (btcdAMD64OpcodeCheckSigBase + 2493)
  /-- The actual allocator entry is executable. -/
  image : Loaded live old k.mem btcdAMD64NewObjectBase btcdAMD64NewObject
    (UserSpan permissions.executable btcdAMD64NewObjectBase btcdAMD64NewObject.size)
  /-- The array and its element both came from this image. -/
  info : TrueInfo k.mem btcdAMD64TrueTypeBase btcdAMD64ByteTypeBase
  /-- Both descriptors and the pushed word are readable. -/
  read : UserSpan permissions.readable btcdAMD64TrueTypeBase 72 ∧
    UserSpan permissions.readable btcdAMD64ByteTypeBase 24 ∧
    UserSpan permissions.readable issueSP 8
  /-- The runtime guard survives the call. -/
  guard : readLE k.mem (0x6000 + 16) 8 = 0x7000

/-- The returned verification bit selects the allocation. The request
comes from the same input, code and originally installed descriptors. -/
theorem DispatchHandler.requestWith {bits : Word}
    (entered : DispatchHandler a t signature bits)
    (yes : t.regs 0 = 1) (code : CheckSigCode a.mem)
    (call : CheckSigCall m sig hash signature key z a)
    (ok : Segment.Installed m (DigestLayout.parts i n sig (Script.payToPubKeyHashScript hash))) :
    ∃ k, TrueRequest signature t k := by
  have image := code.handler.after entered.origin.higher.kept
  have test := dispatchPositive (r := t.regs) (f := t.flags) (fs := t.fsBase)
    image.1 image.2.1 (by rw [entered.top]; exact readable (by decide))
    (by rw [entered.top]; exact readable (by decide))
    (sp := issueSP) (writable (by decide) (by decide)) entered.top yes
  rw [← entered.pc] at test
  obtain ⟨_, k, path, pc, sp, bp, thread, tls, lo, hi, typ, width, vm, mem⟩ := test
  rw [entered.top, entered.width] at width
  rw [entered.top, entered.engine] at vm
  obtain ⟨⟨_, _, _, _, _, _, start⟩, _⟩ := call
  have hold : Core.Heap.Preserved live old 296 m k.mem := by
    apply (start.kept.trans entered.origin.higher.kept).trans
    intro x n held gap
    have away : DisjointRead issueSP 8 x n := outside (by decide) (by decide) held gap
    rw [mem, away.read_store]
  have array := (equalCodeIn ok).truth.after hold
  have byte := (DigestLayout.typesIn ok).2.after hold
  refine ⟨k, path, pc, ⟨sp, bp, thread.trans entered.thread, tls,
    lo.trans entered.origin.abi.2.1, hi.trans entered.origin.abi.2.2⟩, typ, ⟨width, vm⟩, mem,
    (DigestLayout.setupIn ok).allocator.after hold, TrueInfo.amd64 array.1 byte.1,
    ⟨array.2.1, byte.2.1, readable (by decide)⟩, ?_⟩
  exact (CheckSigCode.ofImage ok hold).guard

/-- The clear-flag verifier requests the same byte after a true result. -/
theorem DispatchHandler.request (entered : DispatchHandler a t signature)
    (yes : t.regs 0 = 1) (code : CheckSigCode a.mem)
    (call : CheckSigCall m sig hash signature key z a)
    (ok : Segment.Installed m (DigestLayout.parts i n sig (Script.payToPubKeyHashScript hash))) :
    ∃ k, TrueRequest signature t k :=
  entered.requestWith yes code call ok

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
