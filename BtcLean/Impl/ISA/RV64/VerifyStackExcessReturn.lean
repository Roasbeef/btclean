import BtcLean.Impl.ISA.RV64.VerifyStackFailed
import BtcLean.Impl.ISA.RV64.EvalPayloadExcessPath

/-!
  # The RV64 verifier after the first excess push

  At the first depth error the interpreter has already published
  the 1,001st element. The verifier must free the entire 1,024-slot
  allocation and preserve the depth error across the return.

  Checked claims:
  * An interpreter depth failure returns false and status seven
    after the verifier releases all the payloads and their array.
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

/-- The locking call has inserted every payload, released the
temporary reader and returned to the failure branch. -/
def ExcessPushed (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (bias move sp array : Word) (items : Items) (tokens : List Script.Token)
    (s t : State) : Prop :=
  (∃ back before, Eval.Payload.Excess.Run p live response bias move (child sp) s
      array items back ∧
    CheckedTrace p back before ∧ (∃ width, fetch before = some (.jalr 0 1 0, width)) ∧
    CheckedStep p before t) ∧
  items.map Prod.snd = tokens.map Script.Token.data ∧
  Eval.Payload.Excess.Failed p live s.regs (child sp) array items s.mem t

/-- The heap supplies responses along the reached locking path
and at the destructor reached from the failed interpreter. -/
def ExcessResources (p : Permissions) (live remaining : Word → Prop) (fn move : Word)
    (response : State → Option State) (bias sp guard : Word) (r : Nat → Word) (m : Memory)
    (tokens : List Script.Token) : Prop :=
  let base := bias + coreRV64VerifyScriptBase
  ∀ s, Memset.Via p fn response [sp + 217, sp + 258, sp + 345, sp + 386]
      ⟨base, r, m⟩ s → EvalCall base sp guard r 328 (r 11) 344 s →
    Eval.Payload.Excess.Runtime p live response bias move (child sp) s tokens ∧
    ∀ array items back start,
      Eval.Payload.Excess.Run p live response bias move (child sp) s array items back →
      items.map Prod.snd = tokens.map Script.Token.data →
      CheckedTrace p back start → start.pc = base + 380 →
      StackReleases p remaining response base sp array 1024 items start

/-- The verifier bypasses the truth scan and returns the stack size
error even when the final payload would cast to true. -/
theorem finishExcess {eval : Word}
    (call : EvalCall base sp guard r 328 (r 11) 344 s)
    (stack : child sp = low + 144) (before : Preserved sp (r 15) m s.mem)
    (h : Continuation p live remaining base eval sp low (templateLow sp) guard canary witness r
      enabled empty p2sh s)
    (post : Eval.Payload.Excess.Failed p live s.regs (child sp) array items s.mem t)
    (mapped : ∀ {a image}, Text.Mapped a image s.mem → TextAccess p a image.size →
      Span live a image.size → Text.Mapped a image t.mem)
    (runtime : ∀ start, CheckedTrace p t start → start.pc = base + 380 →
      StackReleases p remaining response base sp array 1024 items start) :
    ThroughStack p remaining response base sp array 1024 items t
      (Returned r remaining m sp low false 7) := by
  obtain ⟨ret, restore, no, status, depth, header, ⟨entries, owned, slots⟩, effects⟩ := post
  rw [call.2.2.1] at header
  have view : MainStack p live t.mem sp array 1024 items :=
    ⟨List.ne_nil_of_length_pos (by omega), by omega, header, slots, owned, entries⟩
  exact view.failed call stack before h ret restore no status effects mapped runtime

end BtcLean.Impl.ISA.RV64.Verify
