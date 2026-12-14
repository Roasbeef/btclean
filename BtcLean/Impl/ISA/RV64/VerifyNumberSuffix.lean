import BtcLean.Impl.ISA.RV64.VerifyReaderInputs
import BtcLean.Impl.ISA.RV64.EvalNumberSuffix

/-!
  # Core RV64 VerifyScript on a positive number followed by NOPs

  The first allocation protects the active reader and all subsequent
  dispatch-table loads. After the stack test the verifier rereads the
  locking bytes for the enabled template checks, including 23-byte
  scripts where the length alone does not rule out P2SH.

  Checked claims:
  * The entry inputs supply the second interpreter's NOP loop.
  * With an empty unlocking script, one OP_1 through OP_16 and at
    most 201 trailing OP_NOPs, the checked verifier returns the
    selected input's Script verdict and optional status through
    the actual releases of both allocated objects.
-/

namespace BtcLean.Impl.ISA.RV64.Verify

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.TokenizerImages
open Eval.Numeric (Success Both retained retainedSpan)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {r : Nat → Word}
  {bias sp low guard fn canary data stop : Word} {n : Nat} {op : UInt8}
  {live remaining : Word → Prop} {response : State → Option State}

/-- The caller's frame keeps the interpreter's initialization writes
live. The linked reader, dispatch table and locking bytes remain
available for every NOP after the numeric push. -/
theorem numberSuffixInputs
    {bytes : List UInt8} {s : State}
    (caller : Span live sp 720)
    (locking : Locking p m (bias + coreRV64EvalScriptBase) sp (r 15) guard
      (r 11) data stop bytes)
    (num : Numeric p live m (bias + coreRV64EvalScriptBase) sp low guard canary r n)
    (table : Span live (bias + coreRV64EvalScriptBase + 1318 + 0x365c6e#64)
      coreRV64EvalDispatch.size)
    (safeTable : DisjointRead low 144 (bias + coreRV64EvalScriptBase + 1318 + 0x365c6e#64)
      coreRV64EvalDispatch.size)
    (reader : Span live (bias + coreRV64EvalScriptBase + 0xa50a) coreRV64GetOp.size)
    (object : Span live (r 11) 32) (reach : DisjointRead low 144 (r 11) 32)
    (script : Span live data bytes.length) (keep : DisjointRead low 144 data bytes.length)
    (readable : Span p.readable data bytes.length)
    (read : DataAccess p.readable
      (bias + coreRV64EvalScriptBase + 1318 + 0x365c6e#64 + BitVec.ofNat 64 (4 * 18)) 4)
    (call : EvalCall (bias + coreRV64VerifyScriptBase) sp guard r 328 (r 11) 344 s)
    (helpers : Eval.Numeric.Positive p live s.mem s.regs (bias + coreRV64EvalScriptBase)
      (child sp) low guard canary n) :
    Eval.Copy.Suffix p (retained live low) s.mem s.regs (bias + coreRV64EvalScriptBase)
      (child sp) data bytes.length := by
  have ⟨_, _, dst, obj, _, _, _, record, _⟩ := call
  have top : child sp = low + 144 := helpers.number.stack
  have frame := retainedSpan caller (scratchApart top)
  have text := Protected.ofText num.number.write locking.reader.exec reader locking.text
  refine ⟨?_, ?_, retainedSpan reader text.2.1, ?_, ?_, helpers.nopInputs read,
    retainedSpan table safeTable, ?_⟩
  · rw [record, BitVec.add_assoc]
    exact frame.field 380 4 (by decide)
  · rw [record, BitVec.add_assoc]
    exact frame.field 377 1 (by decide)
  · rw [obj, dst, Eval.Numeric.readerBase top]
    exact ⟨retainedSpan object reach, reach.storeField 32 112 (by decide),
      locking.object.1.storeField 56 24 (by decide)⟩
  · rw [dst]
    exact ⟨retainedSpan script keep, readable, locking.script.1.storeField 56 24 (by decide)⟩
  · rw [dst]
    exact num.tableSafe.1.storeField 56 24 (by decide)

/-- The verifier suffix keeps the caller's frame live, as required
by the interpreter's loop after pushing a positive number. -/
theorem Suffix.numberInputs {flags : BtcLean.Script.Flags} {witness : List (List UInt8)}
    {bytes : List UInt8} {s : State}
    (suffix : Suffix p live remaining m bias sp low guard r flags witness)
    (locking : Locking p m (bias + coreRV64EvalScriptBase) sp (r 15) guard
      (r 11) data stop bytes)
    (num : Numeric p live m (bias + coreRV64EvalScriptBase) sp low guard canary r n)
    (table : Span live (bias + coreRV64EvalScriptBase + 1318 + 0x365c6e#64)
      coreRV64EvalDispatch.size)
    (safeTable : DisjointRead low 144 (bias + coreRV64EvalScriptBase + 1318 + 0x365c6e#64)
      coreRV64EvalDispatch.size)
    (reader : Span live (bias + coreRV64EvalScriptBase + 0xa50a) coreRV64GetOp.size)
    (object : Span live (r 11) 32) (reach : DisjointRead low 144 (r 11) 32)
    (script : Span live data bytes.length) (keep : DisjointRead low 144 data bytes.length)
    (readable : Span p.readable data bytes.length)
    (read : DataAccess p.readable
      (bias + coreRV64EvalScriptBase + 1318 + 0x365c6e#64 + BitVec.ofNat 64 (4 * 18)) 4)
    (call : EvalCall (bias + coreRV64VerifyScriptBase) sp guard r 328 (r 11) 344 s)
    (helpers : Eval.Numeric.Positive p live s.mem s.regs (bias + coreRV64EvalScriptBase)
      (child sp) low guard canary n) :
    Eval.Copy.Suffix p (retained live low) s.mem s.regs (bias + coreRV64EvalScriptBase)
      (child sp) data bytes.length :=
  numberSuffixInputs (suffix.frame.1.mono suffix.subset) locking num table safeTable reader object
    reach script keep readable read call helpers

/-- For an initial OP_1 through OP_16 and up to 201 following OP_NOPs,
the verifier returns the selected Script verdict, with success or
unexpected witness status when an error destination was supplied. -/
theorem returns_numberSuffix {count : Nat} {flags : BtcLean.Script.Flags} {coins : List Coin}
    {tx : Tx} {input : TxIn} {coin : Coin} {i : Nat}
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (sig : input.scriptSig.code.val = [])
    (pk : coin.output.scriptPubKey.code.val = op :: List.replicate count 97)
    (limit : count ≤ 201)
    (pos : 0 < n) (bound : n ≤ 16) (opcode : op.toNat = 80 + n)
    (loaded : Loaded p m bias sp (r 15) fn) (frames : Frames p sp)
    (env : Environment p m (bias + coreRV64EvalScriptBase) sp (r 15) guard canary)
    (runtime : Memset.Runtime p fn response) (ready : WitnessReady p m bias sp)
    (stack : r 2 = sp + 720) (link : r 1 &&& ~~~1 = r 1) (off : r 13 &&& 32 = 0)
    (unlock : EmptyScript p m sp (r 15) (r 10))
    (locking : Locking p m (bias + coreRV64EvalScriptBase) sp (r 15) guard
      (r 11) data stop (op :: List.replicate count 97))
    (reach : DisjointRead low 144 (r 11) 32)
    (keep : DisjointRead low 144 data (count + 1))
    (readable : Span p.readable data (count + 1))
    (object : Span live (r 11) 32) (script : Span live data (count + 1))
    (read : DataAccess p.readable
      (bias + coreRV64EvalScriptBase + 1318 + 0x365c6e#64 + BitVec.ofNat 64 (4 * 18)) 4)
    (table : Span live (bias + coreRV64EvalScriptBase + 1318 + 0x365c6e#64)
      coreRV64EvalDispatch.size)
    (safeTable : DisjointRead low 144 (bias + coreRV64EvalScriptBase + 1318 + 0x365c6e#64)
      coreRV64EvalDispatch.size)
    (reader : Span live (bias + coreRV64EvalScriptBase + 0xa50a) coreRV64GetOp.size)
    (status : r 15 ≠ 0 → DisjointRead low 144 (r 15) 4)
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
  rw [Spend.scriptCheck_numberSuffix flags ordered selected spent sig pk limit pos bound opcode]
  obtain ⟨s, path, call, ptr, bit, intact⟩ :=
    reachPk loaded frames env runtime ready stack off unlock
  have prog := locking.program loaded frames env call intact.1
  have helpers := num.positive env call intact
  have extra := suffix.numberInputs locking num table safeTable reader object reach
    (by simpa using script) (by simpa using keep) (by simpa using readable) read call helpers
  rw [List.length_cons, List.length_replicate] at extra
  have separate : s.regs 16 ≠ 0 → DisjointRead low 144 (s.regs 16) 4 := by
    obtain ⟨_, _, _, _, _, _, _, _, err, _⟩ := call
    rw [err]
    exact status
  have input : Nonmatching p m (r 11)
      (Slots (templateLow sp) sp (Protected live sp low (r 15))) := by
    obtain ⟨no, miss⟩ := Spend.noTemplates_numberSuffix count opcode bound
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
  have result := Eval.Numeric.returns_numberSuffix prog limit pos bound opcode helpers extra
    separate (by rw [entry]; exact alloc)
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
