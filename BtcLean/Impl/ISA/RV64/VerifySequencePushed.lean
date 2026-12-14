import BtcLean.Impl.ISA.RV64.VerifySequenceFinish
import BtcLean.Impl.ISA.RV64.EvalPayloadSequenceRuntime

/-!
  # RV64 locking call and its reached heap operations

  The interpreter returns the complete stack to VerifyScript.
  Runtime obligations describe reads, allocations and releases
  along the checked execution.

  Checked claims:
  * The occupied array represents independent Script execution
    in the order in which the interpreter pushed the payloads.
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

/-- A completed locking call includes the reached heap operations,
its checked return and the payloads in the original script order. -/
def SequencePushed (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (bias move sp array : Word) (capacity : Nat) (items : Items) (tokens : List Script.Token)
    (s t : State) : Prop :=
  (∃ back before, Eval.Payload.Sequence.Run p live response bias move (child sp) s
      array capacity items back ∧
    CheckedTrace p back before ∧ (∃ width, fetch before = some (.jalr 0 1 0, width)) ∧
    CheckedStep p before t) ∧
  items.map Prod.snd = tokens.map Script.Token.data ∧
  Eval.Payload.Sequence.Success p live s.regs (child sp) array capacity items s.mem t

/-- The occupied stack on interpreter return contains the complete
result of independent Script execution in reverse stack order. -/
theorem SequencePushed.agrees
    (run : SequencePushed p live response bias move sp array capacity items tokens s t)
    (call : EvalCall (bias + coreRV64VerifyScriptBase) sp guard r 328 (r 11) 344 s)
    (seq : Spend.PushSequence (op :: tail) tokens) (size : (op :: tail).length ≤ 10000)
    (limit : tokens.length ≤ 1000) (flags : Script.Flags) (checker : Script.SignatureChecker) :
    MainStack p live t.mem sp array capacity items ∧
      Script.eval flags .base checker 0 (op :: tail) [] = .ok (items.map Prod.snd).reverse := by
  refine ⟨sequenceStack seq run.2.1 call run.2.2, ?_⟩
  rw [run.2.1]
  exact Spend.eval_pushSequence flags checker seq size limit

/-- The runtime contracts apply to the actual locking call and to
the destructor entry reached from the end of its heap operations. -/
def SequenceResources (p : Permissions) (live remaining : Word → Prop) (fn move : Word)
    (response : State → Option State) (bias sp guard : Word) (r : Nat → Word) (m : Memory)
    (tokens : List Script.Token) : Prop :=
  let base := bias + coreRV64VerifyScriptBase
  ∀ s, Memset.Via p fn response [sp + 217, sp + 258, sp + 345, sp + 386]
      ⟨base, r, m⟩ s → EvalCall base sp guard r 328 (r 11) 344 s →
    Eval.Payload.Sequence.Runtime p live response bias move (child sp) s tokens ∧
    ∀ array capacity items back start,
      Eval.Payload.Sequence.Run p live response bias move (child sp) s array capacity items back →
      items.map Prod.snd = tokens.map Script.Token.data →
      CheckedTrace p back start → start.pc = base + 380 →
      StackReleases p remaining response base sp array capacity items start

end BtcLean.Impl.ISA.RV64.Verify
