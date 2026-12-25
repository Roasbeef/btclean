import BtcLean.Impl.ISA.RV64.CoreEvalAppendCode
import BtcLean.Impl.ISA.RV64.CoreEvalAppendStore
import BtcLean.Impl.ISA.RV64.CoreEvalSaveCode

/-!
  # The parts of an inlined push on RV64

  `AppendCode` says what the code of a push does to the memory. The handlers
  that push several vectors store the words in the same order. `PushSite`
  names the stores, so that only the steps are left for each use.

  Checked claims:
  * `PushSite.code`: with room for a header the parts satisfy `AppendCode`.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE put)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSha (saved)
open CoreSpend
open StackBlock (spots)

/-- The header on the stack names a new block without contents. -/
def placed (m : Memory) (place b : Word) (len : Nat) : Memory :=
  storeLE 8 (storeLE 8 (storeLE 8 m place b) (place + 8#64) b) (place + 16#64) (b + word len)

/-- The end of the contents and the new end of the stack are stored. -/
def pushed (m : Memory) (vec place b : Word) (len : Nat) : Memory :=
  storeLE 8 (storeLE 8 m (place + 8#64) (b + word len)) (vec + 8#64) (place + 24#64)

/-- The code of one push. The names are those of `AppendCode`. A block of at
most one byte is copied at `small`, where the registers `tiny` are known. -/
structure PushSite (p : Permissions) (E : EvalCall) (out : Word) (cap n : Nat) (item ptr : Word)
    (len : Nat) (u : State) (ask copied small grew : Word) (os : List (Word × Nat))
    (spill : List (Word × Nat × Word)) (one two three : List (Nat × Word))
    (tiny : Word → List (Nat × Word)) (Fin : State → Prop) : Prop where
  /-- The return addresses are even. -/
  even : ask.toNat % 2 = 0 ∧ copied.toNat % 2 = 0 ∧ grew.toNat % 2 = 0
  /-- The values are in callee-saved registers. -/
  kept : ∀ v ∈ one ++ (two ++ three), v.1 ∈ saved
  /-- The next header is cleared, and a block is requested. -/
  enter : Appending p E out cap n item ptr len u.mem → AppendRoom p E out cap n item →
    CheckedArrives p u fun t =>
      Changes ((placeAt out n, 24) :: spots E.sp os) u.mem t.mem ∧ Cells t.mem E.sp spill ∧
      EvalHold E t.regs ∧ Regs one t.regs ∧
      if len = 0 then t.pc = ask + 2#64 ∧ t.regs 15 = 0
      else t.pc = (HeapService.new).base ∧ t.regs 1 = ask ∧ t.regs 10 = word len
  /-- The new block goes to X15. -/
  taken : ∀ r m, Linked p m → CheckedArrives p ⟨ask, r, m⟩ fun t =>
    t = ⟨ask + 2#64, put r 15 (r 10), m⟩
  /-- The header names the block, and the size decides about the copy. -/
  hold : ∀ r m b, Appending p E out cap n item ptr len m → AppendRoom p E out cap n item →
    Cells m E.sp spill → EvalHold E r → Regs one r → r 15 = b →
    CheckedArrives p ⟨ask + 2#64, r, m⟩ fun t =>
      t.mem = placed m (placeAt out n) b len ∧ EvalHold E t.regs ∧
      if len ≤ 1 then t.pc = small ∧ Regs (tiny b) t.regs
      else Regs two t.regs ∧ t.pc = (HeapService.move).base ∧ t.regs 1 = copied ∧
        t.regs 10 = b ∧ t.regs 11 = ptr ∧ t.regs 12 = word len
  /-- At most one byte is copied, and the element becomes part of the stack. -/
  few : len ≤ 1 → ∀ r m b, Appending p E out cap n item ptr len m →
    Appending p E out cap n item ptr len (copiedOne m b ptr len) →
    AppendRoom p E out cap n item → EvalHold E r → Regs (tiny b) r →
    (len = 1 → SingleByte p E (placeAt out n) item ptr b) →
    CheckedArrives p ⟨small, r, m⟩ fun t =>
      t.mem = pushed (copiedOne m b ptr len) E.vec (placeAt out n) b len ∧ Fin t
  /-- The same after a call to memmove. -/
  finish : 1 < len → ∀ r m b, Appending p E out cap n item ptr len m →
    AppendRoom p E out cap n item → EvalHold E r → Regs two r → r 10 = b →
    CheckedArrives p ⟨copied, r, m⟩ fun t =>
      t.mem = pushed m E.vec (placeAt out n) b len ∧ Fin t
  /-- The call for a full stack. The code may use its slots before it. -/
  full : n = cap → Appending p E out cap n item ptr len u.mem →
    CheckedArrives p u fun t => Changes (spots E.sp os) u.mem t.mem ∧ EvalHold E t.regs ∧
      Regs three t.regs ∧ t.pc = growEntry ∧ t.regs 1 = grew ∧ t.regs 10 = E.vec ∧
      t.regs 11 = placeAt out n ∧ t.regs 12 = item
  /-- The steps after this call. -/
  after : ∀ r m out cap, Appending p E out cap (n + 1) item ptr len m → EvalHold E r →
    Regs three r → CheckedArrives p ⟨grew, r, m⟩ fun t => t.mem = m ∧ Fin t

variable {p : Permissions} {E : EvalCall} {out item ptr ask copied small grew : Word}
  {cap n len : Nat} {u : State} {os : List (Word × Nat)} {spill : List (Word × Nat × Word)}
  {one two three : List (Nat × Word)} {tiny : Word → List (Nat × Word)} {Fin : State → Prop}

/-- With room the parts are the code of a push. -/
theorem PushSite.code (h : PushSite p E out cap n item ptr len u ask copied small grew os spill
    one two three tiny Fin) (some : n ≠ cap) :
    AppendCode p E out cap n item ptr len u ask copied grew os spill one two three Fin := by
  refine ⟨h.even, h.kept, h.enter, h.taken, fun r m b at_ ranges cells hold regs block byte => ?_,
    fun r m b many at_ ranges first stop hold regs block => ?_,
    fun full => absurd full some, h.after⟩
  · obtain ⟨z, path, memZ, holdZ, rest⟩ := h.hold r m b at_ ranges cells hold regs block
    obtain ⟨built, first, stop, now⟩ := at_.headed ranges memZ
    obtain ⟨pcZ, rZ, mZ⟩ := z
    dsimp only at *
    by_cases few : len ≤ 1
    · rw [ite_eq_left few] at rest
      obtain ⟨rfl, regsZ⟩ := rest
      obtain ⟨now', first', stop', final⟩ :=
        at_.short ranges byte built first stop few (last := copiedOne mZ b ptr len) rfl
      obtain ⟨v, more, memV, fin⟩ := h.few few rZ mZ b now now' ranges holdZ regsZ byte
      obtain ⟨keep, written⟩ := Appending.written ranges first' stop' memV
      refine ⟨v, path.trans more, ?_⟩
      dsimp only
      rw [ite_eq_left few]
      exact ⟨(final _ keep).1, written, (final _ keep).2, fin⟩
    · rw [ite_eq_right few] at rest
      refine ⟨_, path, ?_⟩
      dsimp only
      rw [ite_eq_right few]
      exact ⟨built, first, stop, holdZ, rest⟩
  · obtain ⟨v, path, memV, fin⟩ := h.finish many r m b at_ ranges hold regs block
    obtain ⟨keep, written⟩ := Appending.written ranges first stop memV
    exact ⟨v, path, keep, written, fin⟩

end BtcLean.Impl.ISA.RV64.CoreEval
