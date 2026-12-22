import BtcLean.Impl.ISA.X86.EngineWitnessZeroCall
import BtcLean.Impl.ISA.X86.ExecuteEncodingCheck

/-!
  # The x86-64 checked key return for an empty signature

  The key check reads the original consensus word at the engine.
  This call has its own frame and link, outside the signature parser.

  Checked claims:
  * The tested mask is clear and the linked helper returns nil.
  * The handler's saved receiver and return link survive the check.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment old live window separate outside initial)
open BtcLean.Impl.ISA.X86.NewEngine BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 65536

open BtcLean.Impl.ISA.RV64.NewEngine (Loaded SliceAt)
open BtcLean.Impl.Btcd.RiscV (storeLE readLE_store64)
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.EngineWitness (prior priorSpan)

variable {op : UInt8} {sig h : List UInt8} {key : Script.Token} {m heap : Memory}
  {a s t u v w e f z : State} {i count : Nat} {flags : Script.Flags}

/-- The three checked signature-header writes and the nested link
stay inside the active handler frame. -/
theorem ZeroEncodingCall.frameWrites (call : ZeroEncodingCall sig op key a s t) :
    Framed s.mem t.mem (checkFrame + 240) 472 := by
  intro x n away
  erw [call.memory, (away.storeField 48 8 (by decide)).read_store]
  exact saveSignature_framed _ _ _ _ _ x n (away.storeField 408 64 (by decide))

/-- At a direct call after a zero-length push the checked key method reads the
original consensus word and returns nil for every allowed flag combination. -/
theorem ZeroEncodingCall.returns
    (call : ZeroEncodingCall sig op key a s t)
    (pops : CheckSigPopped m sig ⟨op, []⟩ key a s)
    (code : CheckSigCode a.mem)
    (wordAt : readLE s.mem (window 0 + 0) 4 = btcdFlagArgument flags) :
    ∃ e, EncodingReturned permissions (checkFrame + 240) t e := by
  have guard : readLE t.mem (0x6000 + 16) 8 = 0x7000 := by
    rw [call.frameWrites _ _ (separate (by decide) (by decide) (by decide)),
      pops.path.keep (separate (by decide) (by decide) (by decide))
        (separate (by decide) (by decide) (by decide)), code.guard]
  have image := Eval.preserve (pops.path.trace.trans call.path) code.encoding.1 code.encoding.2.1
  have site : EncodingSite btcdAMD64CheckPubKeyEncodingBase btcdAMD64CheckPubKeyEncoding 252 :=
    .inr ⟨rfl, rfl, rfl⟩
  exact site.checkedWith (bits := btcdFlagArgument flags) image code.encoding.2.1
    (readable (by decide)) (writable (by decide) (by decide))
    (by rw [call.frame.2.1]; exact readable (by decide))
    (by rw [call.frame.2.1, guard]; decide) call.pc call.frame.1
    (by rw [call.args.1]; exact readable (by decide))
    (by rw [call.args.1, call.frameWrites _ _ (separate (by decide) (by decide) (by decide))]
        simpa using wordAt)
    (by rw [btcdFlagArgument_stored]; exact (btcdFlagArgument_skipKey flags).2)
    (by rw [call.args.1]; exact separate (by decide) (by decide) (by decide))
    (by change (readLE t.mem (checkFrame + 288) 8).toNat < 2 ^ 47
        rw [call.link]; decide)

/-- The direct key check preserves the original VM, saved base
pointer, dispatcher link and reads beyond the handler's scratch space. -/
theorem ZeroEncodingCall.held (call : ZeroEncodingCall sig op key a s t)
    (pops : CheckSigPopped m sig ⟨op, []⟩ key a s)
    (check : CheckSigCall m sig h ⟨op, []⟩ key z a)
    (back : EncodingReturned permissions (checkFrame + 240) t e) :
    SigLocals s.mem e.mem ∧ readLE e.mem (resultSP + 1096) 8 = window 0 ∧
    readLE e.mem (resultSP + 1048) 8 = a.regs 5 ∧
    readLE e.mem (resultSP + 1056) 8 = btcdAMD64DispatchOpcodeBase + 2543 := by
  obtain ⟨bp, link⟩ := pops.links check
  have keep : Framed s.mem e.mem (checkFrame + 240) 472 := by
    intro x n away
    exact (back.frame _ _ (away.storeField 0 72 (by decide))).trans (call.frameWrites _ _ away)
  exact ⟨SigLocals.frame keep (by decide) (by decide),
    (keep _ _ (separate (by decide) (by decide) (by decide))).trans pops.empty.1,
    (keep _ _ (separate (by decide) (by decide) (by decide))).trans bp,
    (keep _ _ (separate (by decide) (by decide) (by decide))).trans link⟩

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
