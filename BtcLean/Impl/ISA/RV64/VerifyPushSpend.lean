import BtcLean.Impl.ISA.RV64.VerifyPushEntry

/-!
  # The linked RV64 verifier spends a single nonempty data push

  The unlocking script is empty. The locking script contains one
  successful push of 1 to 520 bytes. The linked verifier executes
  both interpreter calls and runs the truth test on the copied
  element. Negative zero fails even with an unexpected witness.

  Checked claims:
  * The first four fills, all allocation and release calls and the
    optional memmove are explicit in the execution.
  * The verdict equals the selected input's scriptCheck.
  * The saved registers, optional status and caller's protected
    memory agree with the outcome through both final releases.
-/

namespace BtcLean.Impl.ISA.RV64.Verify

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {r : Nat → Word}
  {bias sp low guard canary fn move data stop : Word}
  {live remaining : Word → Prop} {response : State → Option State}
  {op : UInt8} {tail : List UInt8} {token : Script.Token}

/-- After the four fills and the second interpreter call, heap
requests must return at their actual links. The outer verifier
releases the two allocations created by the stack constructor. -/
def PushHeap (p : Permissions) (live remaining : Word → Prop) (fn move : Word)
    (response : State → Option State) (bias sp guard : Word) (r : Nat → Word)
    (m : Memory) (n : Nat) : Prop :=
  let eval := bias + coreRV64EvalScriptBase
  let base := bias + coreRV64VerifyScriptBase
  ∀ s, Memset.Via p fn response [sp + 217, sp + 258, sp + 345, sp + 386]
      ⟨base, r, m⟩ s → EvalCall base sp guard r 328 (r 11) 344 s →
    Eval.Payload.Runtime p live response eval (child sp) s ∧
    Eval.Payload.Allocations p live response eval (child sp) n s ∧
    Eval.Payload.Cleanup p live response eval move (child sp) n s ∧
    ∀ buf fresh ptr back start,
      Eval.Payload.Calls p live response eval move (child sp) buf fresh ptr n s back →
      StackMove.Allocation live p fresh →
      Heap.Fresh (StackCopy.withHeader live fresh) p.readable p.writable 0 0 ptr n →
      CheckedTrace p back start → start.pc = base + 380 →
      Releases p remaining response base sp fresh ptr (word n) start

/-- For an empty unlocking script and a single nonempty push in
the selected spent coin, the pinned verifier returns scriptCheck.
The optional status is two for a false stack item, 42 for unexpected
witness data on a true item, and zero on success. -/
theorem returns_payload {flags : BtcLean.Script.Flags} {coins : List Coin} {tx : Tx}
    {input : TxIn} {coin : Coin} {i : Nat}
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (sig : input.scriptSig.code.val = []) (pk : coin.output.scriptPubKey.code.val = op :: tail)
    (parse : Script.Token.read op tail = some (token, []))
    (pos : 0 < token.data.length) (bound : token.data.length ≤ 520)
    (loaded : Loaded p m bias sp (r 15) fn) (frames : Frames p sp)
    (env : Environment p m (bias + coreRV64EvalScriptBase) sp (r 15) guard canary)
    (runtime : Memset.Runtime p fn response) (ready : WitnessReady p m bias sp)
    (stack : r 2 = sp + 720) (link : r 1 &&& ~~~1 = r 1)
    (off : r 13 &&& 32 = 0) (minimal : r 13 &&& 64 = 0)
    (unlock : EmptyScript p m sp (r 15) (r 10))
    (locking : Locking p m (bias + coreRV64EvalScriptBase) sp (r 15) guard
      (r 11) data stop (op :: tail))
    (space : child sp = low + 144) (reach : DisjointRead low 144 (r 11) 32)
    (apart : DisjointRead low 144 data (op :: tail).length)
    (readable : Span p.readable data (op :: tail).length)
    (object : Span live (r 11) 32) (script : Span live data (op :: tail).length)
    (text : Span live (bias + coreRV64EvalScriptBase + 0xa50a) TokenizerImages.coreRV64GetOp.size)
    (maximum : Span live (bias + coreRV64VectorMaxBase) coreRV64VectorMax.size)
    (copy : Zero p live remaining m bias sp guard canary r)
    (suffix : Suffix p live remaining m bias sp low guard r flags (tx.inputWitness i))
    (lib : PushLibrary p live response bias move sp (r 15) m token.data.length)
    (heap : PushHeap p live remaining fn move response bias sp guard r m token.data.length) :
    let ok := BtcLean.Script.scriptCheck flags coins i tx
    ∃ s t u buf fresh ptr,
      Memset.Via p fn response [sp + 217, sp + 258, sp + 345, sp + 386]
        ⟨bias + coreRV64VerifyScriptBase, r, m⟩ s ∧
      Pushed p live response (bias + coreRV64EvalScriptBase) move sp buf fresh ptr token.data s t ∧
      CheckedTrace p t u ∧
      ThroughCleanup p remaining response (bias + coreRV64VerifyScriptBase) sp fresh ptr
        (word token.data.length) u
        (Returned r remaining m sp low ok (pushStatus (Script.castToBool token.data) ok)) := by
  have small := Spend.payloadLength parse bound
  rw [Spend.scriptCheck_payload flags ordered selected spent sig pk parse small pos bound]
  obtain ⟨s, path, call, witness, bit, intact⟩ :=
    reachPk loaded frames env runtime ready stack off unlock
  have prog := locking.program loaded frames env call intact.1
  have inputs := copy.inputs env call intact
  have reader := copy.reader (s := s) text script intact.1
  have input := locking.payload object script reach apart readable parse pos
  have resume :=
    suffix.continuationFor loaded frames env locking input stack link witness bit intact
  obtain ⟨first, alloc, cleanup, release⟩ := heap s path call
  have target := call.1
  rw [eval_location] at target
  have entry : (⟨bias + coreRV64EvalScriptBase, s.regs, s.mem⟩ : State) = s := by rw [← target]
  have policy : s.regs 12 &&& 64 = 0 := by rw [call.2.2.2.2.1, minimal]
  have table : Span live (bias + coreRV64EvalScriptBase + -0x4b752 + 0x2f9a5a#64)
      coreRV64VectorMax.size := by
    rw [(Eval.copyTarget bias).1]
    rw [← (StackCopy.addresses bias).2.1] at maximum
    exact maximum
  have result := Eval.Payload.returns_single prog reader inputs table readable small policy
    parse pos bound (by rw [entry]; exact first) (by rw [entry]; exact alloc)
    (lib.after call intact.1) (by rw [entry]; exact cleanup)
  rw [entry] at result
  obtain ⟨buf, fresh, ptr, back, calls, element, storage, before, t, tail, ret, step, ok⟩ := result
  have pushed : Pushed p live response (bias + coreRV64EvalScriptBase) move sp
      buf fresh ptr token.data s t := ⟨⟨back, before, calls, tail, ret, step⟩, element, storage, ok⟩
  obtain ⟨mapped, ex, reserve⟩ := truthPrefix resume.tests.code resume.keep.verifier
  obtain ⟨u, scan, choice⟩ :=
    pushed.test call bound resume.tests.frame.1 resume.tests.align
      (pushed.mapped inputs.copy.write mapped ex reserve) ex
  refine ⟨s, t, u, buf, fresh, ptr, path, pushed, scan,
    pushed.finish resume call space inputs.copy.write intact.1 choice ?_⟩
  intro start trace dest
  exact release buf fresh ptr back start calls element storage
    ((tail.tail step).trans (scan.trans trace)) dest

end BtcLean.Impl.ISA.RV64.Verify
