import BtcLean.Impl.ISA.RV64.VerifyDiscardFrame
import BtcLean.Impl.ISA.Spend.Oversize

/-!
  # The RV64 verifier rejects a first push above 520 bytes

  The scriptSig is empty. A complete oversized first push in the
  locking script fails even if it has a nonempty suffix. Neither
  the stack truth test nor any witness rule runs on that suffix.

  Checked claims:
  * The linked verifier releases the one reader allocation, returns
    false in agreement with scriptCheck and reports status five.
  * The caller recovers its saved registers and all protected reads
    outside the verifier, interpreter, reader and optional status.
-/

namespace BtcLean.Impl.ISA.RV64.Verify

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {r : Nat → Word} {live : Word → Prop}
  {bias sp guard fn canary data stop : Word} {op : UInt8} {tail rest : List UInt8}
  {response : State → Option State} {token : Script.Token}

/-- The reached reader allocation and matching release share one
response function with the four verifier fills. -/
def OversizeHeap (p : Permissions) (live : Word → Prop) (fn : Word)
    (response : State → Option State) (bias sp guard : Word) (r : Nat → Word)
    (m : Memory) (n : Nat) : Prop :=
  let eval := bias + coreRV64EvalScriptBase
  let base := bias + coreRV64VerifyScriptBase
  ∀ s, Memset.Via p fn response [sp + 217, sp + 258, sp + 345, sp + 386]
      ⟨base, r, m⟩ s → EvalCall base sp guard r 328 (r 11) 344 s →
    Eval.Payload.Runtime p live response eval (child sp) s ∧
    Eval.Payload.Discard p live response eval (child sp) n s

/-- For every suffix after a complete oversized first push, the verifier
returns the selected input's scriptCheck verdict and optional status five. -/
theorem returns_oversize {flags : BtcLean.Script.Flags} {coins : List Coin} {tx : Tx}
    {input : TxIn} {coin : Coin} {i : Nat}
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (sig : input.scriptSig.code.val = [])
    (pk : coin.output.scriptPubKey.code.val = op :: tail)
    (parse : Script.Token.read op tail = some (token, rest))
    (large : 520 < token.data.length) (size : (op :: tail).length ≤ 10000)
    (loaded : Loaded p m bias sp (r 15) fn) (frames : Frames p sp)
    (env : Environment p m (bias + coreRV64EvalScriptBase) sp (r 15) guard canary)
    (runtime : Memset.Runtime p fn response) (ready : WitnessReady p m bias sp)
    (stack : r 2 = sp + 720) (link : r 1 &&& ~~~1 = r 1) (off : r 13 &&& 32 = 0)
    (unlock : EmptyScript p m sp (r 15) (r 10))
    (locking : Locking p m (bias + coreRV64EvalScriptBase) sp (r 15) guard (r 11)
      data stop (op :: tail))
    (readable : Span p.readable data (op :: tail).length)
    (inputs : Eval.Payload.Inputs p live m (bias + coreRV64EvalScriptBase) (child sp)
      guard data (op :: tail).length)
    (eval : Span live (bias + coreRV64EvalScriptBase) coreRV64EvalScript.size)
    (cell : Span live (bias + coreRV64EvalScriptBase + 0x6bba48#64) 8)
    (verifier : Span live (bias + coreRV64VerifyScriptBase) coreRV64VerifyScript.size)
    (span : Span live sp 720)
    (status : r 15 ≠ 0 → Span live (r 15) 4 ∧ DisjointRead (child sp + -112) 112 (r 15) 4)
    (heap : OversizeHeap p live fn response bias sp guard r m token.data.length) :
    ∃ s buf back, Memset.Via p fn response [sp + 217, sp + 258, sp + 345, sp + 386]
        ⟨bias + coreRV64VerifyScriptBase, r, m⟩ s ∧
      Eval.Payload.Discarded p live response (bias + coreRV64EvalScriptBase) (child sp)
        buf token.data.length s back ∧
      Returns p back (fun t => t.pc = r 1 ∧ GetOp.Restored r t.regs ∧ t.regs 10 = 0 ∧
        (t.regs 10 != 0) = BtcLean.Script.scriptCheck flags coins i tx ∧
        (r 15 ≠ 0 → (readLE t.mem (r 15) 4).truncate 32 = 5) ∧
        ∀ a k, Span live a k → Outside sp (r 15) a k → DisjointRead (child sp + -112) 112 a k →
          readLE t.mem a k = readLE m a k) := by
  obtain ⟨s, path, call, _, _, intact⟩ :=
    reachPk loaded frames env runtime ready stack off unlock
  have prog := locking.program loaded frames env call intact.1
  have reader := readerInputs frames env inputs intact.1
  have target := call.1
  rw [eval_location] at target
  have entry : (⟨bias + coreRV64EvalScriptBase, s.regs, s.mem⟩ : State) = s := by rw [← target]
  have err := call.2.2.2.2.2.2.2.2.1
  obtain ⟨alloc, release⟩ := heap s path call
  have run := Eval.Payload.returns_oversize prog reader eval cell (by rw [err]; exact status)
    readable size parse large (by rw [entry]; exact alloc) (by rw [entry]; exact release)
  rw [entry] at run
  obtain ⟨buf, back, calls, before, t, body, _, step, failed⟩ := run
  have trace := body.tail step
  obtain ⟨headers, saved, keep⟩ := discardFrame env call intact span failed
  have image := discardMapped calls trace prog.reader.write
    (intact.1.mapped loaded.2.2.1 loaded.1) loaded.2.1 verifier
  have key := (keep _ _ inputs.key env.value.2.2 prog.reader.key.2.1).trans env.value.2.1
  obtain ⟨addr, restored, no, reported, _⟩ := failed
  obtain ⟨last, out, rest, ret, go, dest, abi, val, same⟩ :=
    returnAfterFailure image loaded.2.1 frames stack link call addr restored no headers saved
      env.value.1 key
  refine ⟨s, buf, back, path, calls, last, out, trace.trans rest, ret, go, dest, abi, val,
    ?_, ?_, ?_⟩
  · rw [val, Spend.scriptCheck_oversize flags ordered selected spent sig pk parse large size]
    rfl
  · rw [same, ← err]
    exact reported
  · rwa [same]

end BtcLean.Impl.ISA.RV64.Verify
