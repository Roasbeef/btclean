import BtcLean.Impl.ISA.RV64.VerifyPositiveSpend
import BtcLean.Impl.ISA.RV64.EvalPositiveNops
import BtcLean.Impl.ISA.Spend.PositiveNops

/-!
  # Core RV64 VerifyScript after a leading OP_NOP sequence

  The second interpreter counts up to 201 leading OP_NOPs. The
  verifier retests the original locking script after the final
  small number has allocated its payload and stack element.

  Checked claims:
  * With an empty unlocking script, the linked verifier returns
    the selected input's verdict, including unexpected witnesses.
  * Both template calls use the original bytes when reached.
  * The return preserves the saved registers and protected reads.
-/

namespace BtcLean.Impl.ISA.RV64.Verify

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open Eval.Numeric (Allocations Success Both)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {r : Nat → Word}
  {bias sp low guard fn canary data stop : Word} {n : Nat} {op : UInt8}
  {live remaining : Word → Prop} {response : State → Option State}

/-- With the empty work stacks ready at the second interpreter,
a bounded OP_NOP prefix and a positive constant give the same
framed return for every path to that call. -/
theorem fromNopPk {count : Nat} {flags : BtcLean.Script.Flags}
    {witness : List (List UInt8)} {s : State}
    (limit : count ≤ 201)
    (pos : 0 < n) (bound : n ≤ 16) (opcode : op.toNat = 80 + n)
    (loaded : Loaded p m bias sp (r 15) fn) (frames : Frames p sp)
    (env : Environment p m (bias + coreRV64EvalScriptBase) sp (r 15) guard canary)
    (stack : r 2 = sp + 720) (link : r 1 &&& ~~~1 = r 1)
    (locking : Locking p m (bias + coreRV64EvalScriptBase) sp (r 15) guard
      (r 11) data stop (List.replicate count 97 ++ [op]))
    (reach : DisjointRead low 144 (r 11) 32)
    (keep : DisjointRead low 144 data (count + 1))
    (readable : Span p.readable data (count + 1))
    (object : Span live (r 11) 32) (script : Span live data (count + 1))
    (read : DataAccess p.readable
      (bias + coreRV64EvalScriptBase + 1318 + 0x365c6e#64 + BitVec.ofNat 64 (4 * 18)) 4)
    (num : Numeric p live m (bias + coreRV64EvalScriptBase) sp low guard canary r n)
    (suffix : Suffix p live remaining m bias sp low guard r flags witness)
    (call : EvalCall (bias + coreRV64VerifyScriptBase) sp guard r 328 (r 11) 344 s)
    (ptr : s.regs 18 = selectedWitness (bias + coreRV64VerifyScriptBase) (r 12))
    (bit : readLE s.mem (sp + 8) 8 = r 13 &&& 1)
    (intact : Intact r sp canary m s.mem)
    (alloc : Allocations p live response (bias + coreRV64EvalScriptBase) low s)
    (release : ReleasePair p live remaining response (bias + coreRV64VerifyScriptBase)
      (bias + coreRV64EvalScriptBase) sp low s) :
    FromPk p live remaining response (bias + coreRV64VerifyScriptBase)
      (bias + coreRV64EvalScriptBase) sp low (templateLow sp) guard r n s
      (!(flags.witness && !witness.isEmpty)) := by
  have prog := locking.program loaded frames env call intact.1
  have helpers := num.positive env call intact
  have apart : DisjointRead (child sp + -112) 112 (r 11) 32 := by
    have top : child sp = low + 144 := helpers.number.stack
    rw [top, BitVec.add_assoc]
    exact reach.storeField 32 112 (by decide)
  have input : Nonmatching p m (r 11)
      (Slots (templateLow sp) sp (Protected live sp low (r 15))) := by
    obtain ⟨no, miss⟩ := Spend.noTemplates count op
    refine .inr ⟨data, stop, _, locking.storage, locking.view, locking.ptr, ?_,
      ⟨locking.object.templates, locking.object.clear, object, reach, locking.object⟩,
      ⟨locking.script.templates, locking.script.clear, ?_, ?_, locking.script⟩, no, miss⟩
    · simpa using readable
    · simpa using script
    · simpa using keep
  have resume := suffix.continuationFor loaded frames env locking input stack link ptr bit intact
  have target := call.1
  rw [eval_location] at target
  have entry : (⟨bias + coreRV64EvalScriptBase, s.regs, s.mem⟩ : State) = s := by rw [← target]
  have result := Eval.Numeric.returns_positiveNops prog (by rw [call.2.2.2.1]; exact apart)
    readable read limit pos bound opcode helpers (by rw [entry]; exact alloc)
  rw [entry] at result
  obtain ⟨before, t, buf, fresh, body, _, step, done⟩ := result
  have run := body.append (.single step)
  obtain ⟨mapped, ex, reserve⟩ := truthPrefix resume.tests.code resume.keep.verifier
  obtain ⟨u, scan, choice⟩ :=
    testPositive call done pos bound resume.tests.frame.1 resume.tests.align
      (run.mapped mapped ex reserve) ex
  refine ⟨t, u, buf, fresh, run, done, scan, choice,
    resume.finish call helpers.number.stack done run choice ?_⟩
  intro start trace dest
  obtain ⟨_, _, _, byte, stack, _⟩ := done
  exact release buf fresh start (run.append (scan.trans trace)) byte stack dest


/-- For up to 201 OP_NOPs followed by one OP_1 through OP_16,
the verifier returns the selected Script verdict, with success or
unexpected witness status when an error destination was supplied. -/
theorem returns_positiveNops {count : Nat} {flags : BtcLean.Script.Flags} {coins : List Coin}
    {tx : Tx} {input : TxIn} {coin : Coin} {i : Nat}
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (sig : input.scriptSig.code.val = [])
    (pk : coin.output.scriptPubKey.code.val = List.replicate count 97 ++ [op])
    (limit : count ≤ 201)
    (pos : 0 < n) (bound : n ≤ 16) (opcode : op.toNat = 80 + n)
    (loaded : Loaded p m bias sp (r 15) fn) (frames : Frames p sp)
    (env : Environment p m (bias + coreRV64EvalScriptBase) sp (r 15) guard canary)
    (runtime : Memset.Runtime p fn response) (ready : WitnessReady p m bias sp)
    (stack : r 2 = sp + 720) (link : r 1 &&& ~~~1 = r 1) (off : r 13 &&& 32 = 0)
    (unlock : EmptyScript p m sp (r 15) (r 10))
    (locking : Locking p m (bias + coreRV64EvalScriptBase) sp (r 15) guard
      (r 11) data stop (List.replicate count 97 ++ [op]))
    (reach : DisjointRead low 144 (r 11) 32)
    (keep : DisjointRead low 144 data (count + 1))
    (readable : Span p.readable data (count + 1))
    (object : Span live (r 11) 32) (script : Span live data (count + 1))
    (read : DataAccess p.readable
      (bias + coreRV64EvalScriptBase + 1318 + 0x365c6e#64 + BitVec.ofNat 64 (4 * 18)) 4)
    (num : Numeric p live m (bias + coreRV64EvalScriptBase) sp low guard canary r n)
    (suffix : Suffix p live remaining m bias sp low guard r flags (tx.inputWitness i))
    (heap : PositiveHeap p live remaining fn response bias sp low guard r m) :
    let ok := BtcLean.Script.scriptCheck flags coins i tx
    ∃ s t u buf fresh,
      Memset.Via p fn response [sp + 217, sp + 258, sp + 345, sp + 386]
        ⟨bias + coreRV64VerifyScriptBase, r, m⟩ s ∧
      Both p live response (bias + coreRV64EvalScriptBase + 1318) low buf fresh s t ∧
      Success p live s.regs s.mem low (child sp) n buf fresh t ∧
      CheckedTrace p t u ∧
      ThroughCleanup p remaining response (bias + coreRV64VerifyScriptBase) sp fresh buf 1 u
        (Returned r remaining m sp low ok (finalCode ok)) := by
  rw [Spend.scriptCheck_positiveNops flags ordered selected spent sig pk limit pos bound opcode]
  obtain ⟨s, path, call, ptr, bit, intact⟩ :=
    reachPk loaded frames env runtime ready stack off unlock
  have prog := locking.program loaded frames env call intact.1
  have helpers := num.positive env call intact
  have apart : DisjointRead (child sp + -112) 112 (r 11) 32 := by
    have top : child sp = low + 144 := helpers.number.stack
    rw [top, BitVec.add_assoc]
    exact reach.storeField 32 112 (by decide)
  have input : Nonmatching p m (r 11)
      (Slots (templateLow sp) sp (Protected live sp low (r 15))) := by
    obtain ⟨no, miss⟩ := Spend.noTemplates count op
    refine .inr ⟨data, stop, _, locking.storage, locking.view, locking.ptr, ?_,
      ⟨locking.object.templates, locking.object.clear, object, reach, locking.object⟩,
      ⟨locking.script.templates, locking.script.clear, ?_, ?_, locking.script⟩, no, miss⟩
    · simpa using readable
    · simpa using script
    · simpa using keep
  have resume := suffix.continuationFor loaded frames env locking input stack link ptr bit intact
  obtain ⟨alloc, release⟩ := heap s path call
  have target := call.1
  rw [eval_location] at target
  have entry : (⟨bias + coreRV64EvalScriptBase, s.regs, s.mem⟩ : State) = s := by rw [← target]
  have result := Eval.Numeric.returns_positiveNops prog (by rw [call.2.2.2.1]; exact apart)
    readable read limit pos bound opcode helpers (by rw [entry]; exact alloc)
  rw [entry] at result
  obtain ⟨before, t, buf, fresh, body, _, step, done⟩ := result
  have run := body.append (.single step)
  obtain ⟨mapped, ex, reserve⟩ := truthPrefix resume.tests.code resume.keep.verifier
  obtain ⟨u, scan, choice⟩ :=
    testPositive call done pos bound resume.tests.frame.1 resume.tests.align
      (run.mapped mapped ex reserve) ex
  apply FromPk.returned (s := s) (guard := guard) _ path call intact.1 suffix.subset
  refine ⟨t, u, buf, fresh, run, done, scan, choice,
    resume.finish call helpers.number.stack done run choice ?_⟩
  intro start trace dest
  obtain ⟨_, _, _, byte, stack, _⟩ := done
  exact release buf fresh start (run.append (scan.trans trace)) byte stack dest

end BtcLean.Impl.ISA.RV64.Verify
