import BtcLean.Impl.ISA.RV64.VerifyStackExcessReturn
import BtcLean.Impl.ISA.RV64.VerifySequenceSetup
import BtcLean.Impl.ISA.RV64.EvalPayloadExcess

/-!
  # The RV64 verifier at the first excess push

  The depth test follows publication of the last header. The
  interpreter records the error, releases its reader and returns
  false. VerifyScript then releases all the occupied slots.

  Checked claims:
  * With exactly 1,001 nonempty pushes the verifier returns false
    with the stack size error, in agreement with scriptCheck.
-/

namespace BtcLean.Impl.ISA.RV64.Verify

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.Core.StackItems
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages

set_option maxRecDepth 65536

variable {p : Permissions} {r : Nat → Word} {live : Word → Prop}
  {base sp guard canary verdict array slot ptr : Word} {capacity : Nat}
  {response : State → Option State} {s t : State} {rest : Items} {bytes : List UInt8}

variable {m heap : Memory} {remaining : Word → Prop} {items : Items}
  {low code : Word} {regs : Nat → Word}

variable {bias fn move data stop witness : Word} {op : UInt8} {tail : List UInt8}
  {enabled empty p2sh : Bool} {u : State} {tokens : List Script.Token}

/-- The verifier rejects at the first excess item and releases all
1,001 payloads and the array. The caller observes false, optional
status seven and its protected bytes. -/
theorem returns_sequenceOverLimit {flags : BtcLean.Script.Flags} {coins : List Coin} {tx : Tx}
    {input : TxIn} {coin : Coin} {i : Nat}
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (sig : input.scriptSig.code.val = []) (pk : coin.output.scriptPubKey.code.val = op :: tail)
    (seq : Spend.PushSequence (op :: tail) tokens)
    (small : (op :: tail).length ≤ 10000) (depth : tokens.length = 1001)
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
    (tables : PairTables p live m bias sp (r 15))
    (library : ∀ token ∈ tokens, PairLibrary p live bias move sp (r 15) m token.data.length)
    (away : r 15 ≠ 0 → DisjointRead (child sp + -112) 112 (r 15) 4)
    (heap : ExcessResources p live remaining fn move response bias sp guard r m tokens) :
    let ok := BtcLean.Script.scriptCheck flags coins i tx
    ∃ s t array items,
      Memset.Via p fn response [sp + 217, sp + 258, sp + 345, sp + 386]
        ⟨bias + coreRV64VerifyScriptBase, r, m⟩ s ∧
      ExcessPushed p live response bias move sp array items tokens s t ∧
      ThroughStack p remaining response (bias + coreRV64VerifyScriptBase) sp array 1024 items t
        (Returned r remaining m sp low ok 7) := by
  rw [Spend.scriptCheck_pushSequenceOverLimit flags ordered selected spent sig pk seq small depth]
  obtain ⟨s, path, call, witness, bit, intact⟩ :=
    reachPk loaded frames env runtime ready stack off unlock
  have input := locking.pair object script reach apart readable seq
  have resume :=
    suffix.continuationFor loaded frames env locking input stack link witness bit intact
  obtain ⟨requests, release⟩ := heap s path call
  have setup := setupSequence loaded frames env minimal locking space reach readable object
    script text maximum copy tables library seq small call intact
  have target := call.1
  rw [eval_location] at target
  have entry : (⟨bias + coreRV64EvalScriptBase, s.regs, s.mem⟩ : State) = s := by rw [← target]
  have safe : s.regs 16 ≠ 0 → DisjointRead (child sp + -112) 112 (s.regs 16) 4 := by
    obtain ⟨_, _, _, _, _, _, _, _, err, _⟩ := call
    rwa [err]
  have result := Eval.Payload.returns_excess setup seq depth safe
    (response := response) (by rw [entry]; exact requests)
  obtain ⟨array, items, back, run, order, before, t, tail, ret, step, post⟩ := result
  rw [entry] at run
  refine ⟨s, t, array, items, path, ⟨⟨back, before, run, tail, ret, step⟩, order, post⟩, ?_⟩
  exact finishExcess call space intact.1 resume post
    (fun image ex span => CheckedTrace.mapped (tail.tail step)
      (run.mapped image ex span (Eval.writableApart copy.copy.write ex.2)) ex.2)
    (fun start trace pc => release array items back start run order
      ((tail.tail step).trans trace) pc)

end BtcLean.Impl.ISA.RV64.Verify
