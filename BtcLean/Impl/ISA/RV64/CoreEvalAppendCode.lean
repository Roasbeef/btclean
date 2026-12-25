import BtcLean.Impl.ISA.RV64.CoreEvalAppendRoom
import BtcLean.Impl.ISA.RV64.CoreEvalGrowCode
import BtcLean.Impl.ISA.RV64.CoreEvalRows

/-!
  # The code that adds an element on RV64

  The five places in EvalScript that add an element have the same steps in
  different registers. This states what each step does. A handler proves
  these steps for its own code, and one theorem joins them with the storage
  calls.

  1. With room the code clears the new header and requests a block. An empty
     vector needs none.
  2. The header receives the block. Up to one byte is copied by the code
     itself, and memmove copies more.
  3. The header receives the end of the contents, and the stack ends one
     header later.
  4. A full stack goes to the growing insertion instead.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE put)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSha (saved)
open CoreSpend
open StackBlock (spots)

/-- Some registers have these values. -/
def Regs (vals : List (Nat × Word)) (r : Nat → Word) : Prop := ∀ v ∈ vals, r v.1 = v.2

/-- The finished header of the new element. -/
def Written (E : EvalCall) (place b : Word) (len : Nat) (m : Memory) : Prop :=
  readLE m place 8 = b ∧ readLE m (place + 8#64) 8 = b + word len ∧
    readLE m (place + 16#64) 8 = b + word len ∧ readLE m (E.vec + 8#64) 8 = place + 24#64

/-- The code of one place that adds an element. The three calls return to
`ask`, `copied` and `grew`. The code spills the words `spill` to its slots
`os` and keeps the values `one`, `two` and `three` in registers over the
three calls. In the end `Fin` holds. -/
structure AppendCode (p : Permissions) (E : EvalCall) (out : Word) (cap n : Nat) (item ptr : Word)
    (len : Nat) (u : State) (ask copied grew : Word) (os : List (Word × Nat))
    (spill : List (Word × Nat × Word)) (one two three : List (Nat × Word)) (Fin : State → Prop) :
    Prop where
  /-- The return addresses are even. -/
  even : ask.toNat % 2 = 0 ∧ copied.toNat % 2 = 0 ∧ grew.toNat % 2 = 0
  /-- The values are in callee-saved registers. -/
  kept : ∀ v ∈ one ++ (two ++ three), v.1 ∈ saved
  /-- The first step. -/
  enter : Appending p E out cap n item ptr len u.mem → AppendRoom p E out cap n item →
    CheckedArrives p u fun t =>
      Changes ((placeAt out n, 24) :: spots E.sp os) u.mem t.mem ∧ Cells t.mem E.sp spill ∧
      EvalHold E t.regs ∧ Regs one t.regs ∧
      if len = 0 then t.pc = ask + 2#64 ∧ t.regs 15 = 0
      else t.pc = (HeapService.new).base ∧ t.regs 1 = ask ∧ t.regs 10 = word len
  /-- The new block goes to X15. -/
  taken : ∀ r m, Linked p m → CheckedArrives p ⟨ask, r, m⟩ fun t =>
    t = ⟨ask + 2#64, put r 15 (r 10), m⟩
  /-- The second step. -/
  store : ∀ r m b, Appending p E out cap n item ptr len m → AppendRoom p E out cap n item →
    Cells m E.sp spill → EvalHold E r → Regs one r → r 15 = b →
    (len = 1 → DataAccess p.readable ptr 1 ∧ DataAccess p.writable b 1 ∧
      Apart (b, 1) E.range ∧ Apart (b, 1) (E.vec, 24) ∧ Apart (b, 1) (placeAt out n, 24) ∧
      Apart (b, 1) (thirdAt, 8) ∧ Apart (b, 1) (ptr, 1) ∧ Apart (b, 1) (item, 24) ∧
      Apart (placeAt out n, 24) (ptr, 1)) →
    CheckedArrives p ⟨ask + 2#64, r, m⟩ fun t =>
      if len ≤ 1 then
        Changes [(b, len), (placeAt out n, 24), (E.vec + 8#64, 8)] m t.mem ∧
          Written E (placeAt out n) b len t.mem ∧ (len = 1 → t.mem b = m ptr) ∧ Fin t
      else Changes [(placeAt out n, 24)] m t.mem ∧ readLE t.mem (placeAt out n) 8 = b ∧
        readLE t.mem (placeAt out n + 16#64) 8 = b + word len ∧ EvalHold E t.regs ∧
        Regs two t.regs ∧ t.pc = (HeapService.move).base ∧ t.regs 1 = copied ∧ t.regs 10 = b ∧
        t.regs 11 = ptr ∧ t.regs 12 = word len
  /-- The third step. -/
  finish : ∀ r m b, Appending p E out cap n item ptr len m → AppendRoom p E out cap n item →
    readLE m (placeAt out n) 8 = b → readLE m (placeAt out n + 16#64) 8 = b + word len →
    EvalHold E r → Regs two r → r 10 = b → CheckedArrives p ⟨copied, r, m⟩ fun t =>
      Changes [(placeAt out n, 24), (E.vec + 8#64, 8)] m t.mem ∧
        Written E (placeAt out n) b len t.mem ∧ Fin t
  /-- The call for a full stack. -/
  full : n = cap → Appending p E out cap n item ptr len u.mem →
    CheckedArrives p u fun t => t.mem = u.mem ∧ EvalHold E t.regs ∧ Regs three t.regs ∧
      t.pc = growEntry ∧ t.regs 1 = grew ∧ t.regs 10 = E.vec ∧ t.regs 11 = placeAt out n ∧
      t.regs 12 = item
  /-- The steps after this call. -/
  after : ∀ r m out cap, Appending p E out cap (n + 1) item ptr len m → EvalHold E r →
    Regs three r → CheckedArrives p ⟨grew, r, m⟩ fun t => t.mem = m ∧ Fin t

end BtcLean.Impl.ISA.RV64.CoreEval
