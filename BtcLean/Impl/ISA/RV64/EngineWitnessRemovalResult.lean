import BtcLean.Impl.ISA.RV64.EngineWitnessRemovalUpper

/-!
  # Caller facts after the two RV64 signature-removal returns

  Checked claims:
  * Each pair of earlier allocation choices reaches the base method
    with the observed scriptCode equal to independent deletion on
    the two original arguments.
  * The three enclosing links, saved receiver and protected memory
    remain available for the next call.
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

variable {y b d z r x j k l : State} {bytes : List UInt8}
variable {sp buf : Word} {n : Nat} {scratch : Memory}

variable {f g c e : State} {idx len : Nat}

variable {output : List UInt8} {changed : Bool}

variable {cut : Nat} {link : Word}

/-- The removal result and caller's continuation refer to the same
entry, cursor trace and two original return links. -/
structure RemovalResult (h bytes : List UInt8) (j s t : State) : Prop where
  /-- The inner loop and both checked returns reached the base method. -/
  removed : Removed h bytes s t
  /-- The measured output matches deletion on the measured inputs. -/
  code : ShaReply.argument t.mem (t.regs 10) (t.regs 11) =
    Script.findAndDelete (ShaReply.argument j.mem (j.regs 10) (j.regs 11))
      (Script.pushEncoding (ShaReply.argument j.mem (j.regs 13) (j.regs 14)))
  /-- The protected caller memory outside the stack survives. -/
  kept : Core.Heap.Preserved live old 296 j.mem t.mem
  /-- The caller keeps its link and upper stack outside the argument slots. -/
  upper : RemovalUpper j.mem t.mem
  /-- The oldest return goes to the dispatcher. -/
  dispatch : readLE t.mem checkSigSP 8 = btcdRV64DispatchOpcodeBase + 2760
  /-- The wrapper returns to CHECKSIG. -/
  handler : readLE t.mem methodSP 8 = btcdRV64OpcodeCheckSigBase + 2048
  /-- The current method returns to the wrapper. -/
  wrapper : readLE t.mem removalSP 8 = btcdRV64SigVerifierVerifyBase + 68
  /-- The original embedded verifier pointer remains in its saved word. -/
  receiver : readLE t.mem (removalSP + 168) 8 = readLE j.mem (removalSP + 168) 8

/-- Both independent allocation responses preserve the actual base
caller's links and input correspondence through the entire scan. -/
theorem FindAt.finish {before after : State} {stack : Memory}
    (state : FindAt h signature.data 0 0 [] false s)
    (call : RemovalCall m h signature before x j)
    (start : PatternCall j k) (request : PatternRequest signature.data k l)
    (alloc : PatternAllocation scratch signature.data l u)
    (fill : PatternFilled j signature.data u v)
    (move : PatternMove j signature.data v w) (copy : PatternCopy signature.data w y)
    (pattern : PatternOutput j signature.data y z) (find : PatternFind h signature.data z f)
    (ask : FindRequest f g) (grant : FindAllocation stack g after) (same : s.mem = after.mem) :
    ∃ t, RemovalResult h signature.data j s t := by
  have upper := pattern.upper start request alloc fill move copy
  have oldLen := grant.original ask find pattern
  rw [← same] at oldLen
  obtain ⟨result, done⟩ := state.returned
  obtain ⟨t, back⟩ := done.back oldLen
  have kept := pattern.kept
  rw [← find.mem] at kept
  have kept' := kept.trans (ask.kept.trans grant.kept)
  rw [← same] at kept'
  have frame := upper.trans (back.upper grant ask find same)
  refine ⟨t, back, back.program.trans (call.codeOfInputs state.view.size).symm,
    kept'.trans back.frame.kept, frame, ?_, ?_, ?_, ?_⟩
  all_goals rw [frame _ _ (by decide) (by decide) (separate (by decide) (by decide) (by decide))]
  · exact call.dispatch
  · exact call.handler
  exact call.wrapper

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
