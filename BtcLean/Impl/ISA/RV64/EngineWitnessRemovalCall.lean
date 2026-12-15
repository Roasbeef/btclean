import BtcLean.Impl.ISA.RV64.EngineWitnessLegacyInputs
import BtcLean.Impl.ISA.RV64.EngineWitnessLegacyImages
import BtcLean.Impl.ISA.RV64.ExecuteRemovalCall

/-!
  # The RV64 base verifier's two removal operands

  The checked call forwards the script pointer and the full
  signature header. The source is the first push, including its
  final hash-type byte.

  Checked claims:
  * The reached call preserves every disjoint read, including the
    selected caller's program, signature and executable ranges.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {i : Nat} {sig h : List UInt8} {signature key : Script.Token}
  {body : TxBody} {input : TxIn} {method : UInt8}
  {m heap : Memory} {a s t u v w out : State}

variable {y b d z r x j : State}

/-- The base verifier reserves 160 bytes below the wrapper. -/
def removalSP : Word := methodSP - 160

/-- Both measured input slices, the enclosing links and every
legacy verification target are present at removeSignature. -/
structure RemovalCall (m : Memory) (h : List UInt8) (signature : Script.Token)
    (t x j : State) : Prop where
  /-- The base method follows only checked instructions. -/
  trace : CheckedTrace permissions x j
  /-- The target is the linked removal helper. -/
  pc : j.pc = btcdRV64RemoveSignatureBase
  /-- The return link follows the actual call. -/
  link : j.regs 1 = btcdRV64BaseSigVerifierVerifyBase + 54
  /-- The callee enters with the base method's frame. -/
  stack : j.regs 2 = removalSP
  /-- The current goroutine is unchanged. -/
  thread : j.regs 27 = 0x6000
  /-- The base verifier saved the receiver and its return link. -/
  mem : j.mem = removalSetup x.mem removalSP x.regs
  /-- The split stack bound still belongs to the same goroutine. -/
  guard : readLE j.mem (0x6000 + 16) 8 = 0x7000
  /-- The original handler will return to dispatchOpcode. -/
  dispatch : readLE j.mem checkSigSP 8 = btcdRV64DispatchOpcodeBase + 2760
  /-- The wrapper will return to the original handler. -/
  handler : readLE j.mem methodSP 8 = btcdRV64OpcodeCheckSigBase + 2048
  /-- The base method will return to the wrapper. -/
  wrapper : readLE j.mem removalSP 8 = btcdRV64SigVerifierVerifyBase + 68
  /-- The saved receiver is exactly the incoming embedded verifier. -/
  saved : readLE j.mem (removalSP + 168) 8 = x.regs 10
  /-- The first argument is the full locking script. -/
  program : j.regs 10 = 0x9000 ∧ j.regs 11 = 25 ∧ j.regs 12 = 25
  /-- Each script byte is read from that same argument. -/
  bytes : ∀ k (hk : k < (Script.payToPubKeyHashScript h).length),
    j.mem (j.regs 10 + word k) = (Script.payToPubKeyHashScript h)[k].toBitVec
  /-- The second argument uses the parser's original signature slice. -/
  original : j.regs 13 = t.regs 13 ∧ j.regs 14 = t.regs 14 ∧ j.regs 15 = t.regs 15
  /-- The full signature, including its method, is available at that slice. -/
  input : ParserSlice m j.mem (j.regs 13) (j.regs 14) signature.data
  /-- The backing capacity accommodates the entire signature. -/
  capacity : (j.regs 14).toNat ≤ (j.regs 15).toNat
  /-- The actual helper code is present and executable. -/
  code : ∀ {a : Word} {bytes : Array (BitVec 8)} (k : Nat),
    legacyImages[k]? = some (.image a bytes) →
    Loaded live old j.mem a bytes (TextAccess permissions a bytes.size)

/-- All stores stay in the new frame and the receiver argument word. -/
theorem RemovalCall.frame (call : RemovalCall m h signature t x j) :
    Framed x.mem j.mem removalSP 176 := by
  rw [call.mem]
  exact removalSetup_frame

/-- Protected caller bytes outside of the stack survive the removal call. -/
theorem RemovalCall.kept (call : RemovalCall m h signature t x j) :
    Core.Heap.Preserved live old 296 x.mem j.mem :=
  fun _ _ held safe => call.frame _ _ (outside (by decide) (by decide) held safe)

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
