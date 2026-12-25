import BtcLean.Impl.ISA.RV64.CoreEvalPushSite

/-!
  # The end of an inlined copy on RV64

  A copy of at most one byte and a copy through memmove go on with code that
  stores the end of the contents. For most uses this is the same code.

  Checked claims:
  * `accessSpan`: an access is within the permitted bytes.
  * `SaveCode.ofTail` and `PushSite.ofTail`: the copy of a byte and the last
    part can be proved apart from each other.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE put)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSha (saved)
open CoreSpend
open StackBlock (spots)

/-- The code is at the offset `o` of EvalScript, and these registers are
known. -/
def Reach (E : EvalCall) (o : Nat) (regs : List (Nat × Word)) (t : State) : Prop :=
  EvalSite E (evalEntry + BitVec.ofNat 64 o) t ∧ Regs regs t.regs

/-- An access needs the permission for its bytes. -/
theorem accessSpan {permit : Word → Prop} {a : Word} {k : Nat} (h : DataAccess permit a k) :
    Span permit a k := h.2

/-- The code is still there after stores to the frame and to a header. -/
macro "still_linked " linked:ident room:ident : tactic => `(tactic| (
  repeat with_reducible refine Linked.write ?_ (by first
    | exact Room.own $room _ _ (by decide)
    | exact accessSpan (by assumption))
  exact $linked))

variable {p : Permissions} {E : EvalCall} {out src slot item ptr ask copied small grew : Word}
  {cap n len count : Nat} {u : State} {os : List (Word × Nat)} {spill : List (Word × Nat × Word)}
  {one two three : List (Nat × Word)} {tiny : Word → List (Nat × Word)} {Fin : State → Prop}
  {Ready Last : Word → State → Prop}

/-- At most one byte is copied without a call. -/
def ByteCode (p : Permissions) (E : EvalCall) (small ptr : Word) (len : Nat)
    (tiny : Word → List (Nat × Word)) (Ready : Word → State → Prop) : Prop :=
  len ≤ 1 → ∀ r m b, Linked p m → EvalHold E r → Regs (tiny b) r →
    (len = 1 → DataAccess p.readable ptr 1 ∧ DataAccess p.writable b 1) →
    CheckedArrives p ⟨small, r, m⟩ fun t => t.mem = copiedOne m b ptr len ∧ Ready b t

/-- The code after memmove. -/
def BackCode (p : Permissions) (E : EvalCall) (copied : Word) (two : List (Nat × Word))
    (Ready : Word → State → Prop) : Prop :=
  ∀ r m b, Linked p m → EvalHold E r → Regs two r → r 10 = b →
    CheckedArrives p ⟨copied, r, m⟩ fun t => t.mem = m ∧ Ready b t

/-- The new block goes to X15, or to another register `held`. -/
def TakenCode (p : Permissions) (ask : Word) (held : Nat := 15) : Prop :=
  ∀ r m, Linked p m → CheckedArrives p ⟨ask, r, m⟩ fun t => t = ⟨ask + 2#64, put r held (r 10), m⟩

/-- A copy to the frame from its parts. -/
theorem SaveCode.ofTail (even : ask.toNat % 2 = 0 ∧ copied.toNat % 2 = 0)
    (kept : ∀ v ∈ one ++ two, v.1 ∈ saved)
    (enter : Body p u.mem E out count cap → readLE u.mem src 8 = ptr →
      readLE u.mem (src + 8#64) 8 = ptr + word len → CheckedArrives p u fun t =>
        Changes [(E.sp + slot, 24)] u.mem t.mem ∧ EvalHold E t.regs ∧ Regs one t.regs ∧
        if len = 0 then t.pc = ask + 2#64 ∧ t.regs 15 = 0
        else t.pc = (HeapService.new).base ∧ t.regs 1 = ask ∧ t.regs 10 = word len)
    (taken : TakenCode p ask)
    (hold : ∀ r m b, Body p m E out count cap → readLE m src 8 = ptr →
      readLE m (src + 8#64) 8 = ptr + word len → EvalHold E r → Regs one r → r 15 = b →
      CheckedArrives p ⟨ask + 2#64, r, m⟩ fun t =>
        t.mem = headed m (E.sp + slot) b len ∧ EvalHold E t.regs ∧
        if len ≤ 1 then t.pc = small ∧ Regs (tiny b) t.regs
        else Regs two t.regs ∧ t.pc = (HeapService.move).base ∧ t.regs 1 = copied ∧
          t.regs 10 = b ∧ t.regs 11 = ptr ∧ t.regs 12 = word len)
    (byte : ByteCode p E small ptr len tiny Ready) (back : BackCode p E copied two Last)
    (tail : len ≤ 1 → ∀ t b, Body p t.mem E out count cap → Ready b t → CheckedArrives p t fun v =>
      v.mem = storeLE 8 t.mem (E.sp + slot + 8#64) (b + word len) ∧ Fin v)
    (end_ : 1 < len → ∀ t b, Body p t.mem E out count cap → Last b t → CheckedArrives p t fun v =>
      v.mem = storeLE 8 t.mem (E.sp + slot + 8#64) (b + word len) ∧ Fin v) :
    SaveCode p E out count cap src slot ptr len u ask copied small one two tiny Fin := by
  refine ⟨even, kept, enter, taken, hold, fun few r m b body body1 hold regs access => ?_,
    fun many r m b body hold regs block => ?_⟩
  · obtain ⟨t, path, same, ready⟩ := byte few r m b body.linked hold regs fun one =>
      ⟨(access one).1, (access one).2.1⟩
    obtain ⟨v, more, memV, fin⟩ := tail few t b (same ▸ body1) ready
    exact ⟨v, path.trans more, same ▸ memV, fin⟩
  · obtain ⟨t, path, same, ready⟩ := back r m b body.linked hold regs block
    obtain ⟨v, more, memV, fin⟩ := end_ many t b (same ▸ body) ready
    exact ⟨v, path.trans more, same ▸ memV, fin⟩

/-- A push from its parts. -/
theorem PushSite.ofTail
    (even : ask.toNat % 2 = 0 ∧ copied.toNat % 2 = 0 ∧ grew.toNat % 2 = 0)
    (kept : ∀ v ∈ one ++ (two ++ three), v.1 ∈ saved)
    (enter : Appending p E out cap n item ptr len u.mem → AppendRoom p E out cap n item →
      CheckedArrives p u fun t =>
        Changes ((placeAt out n, 24) :: spots E.sp os) u.mem t.mem ∧ Cells t.mem E.sp spill ∧
        EvalHold E t.regs ∧ Regs one t.regs ∧
        if len = 0 then t.pc = ask + 2#64 ∧ t.regs 15 = 0
        else t.pc = (HeapService.new).base ∧ t.regs 1 = ask ∧ t.regs 10 = word len)
    (taken : TakenCode p ask)
    (hold : ∀ r m b, Appending p E out cap n item ptr len m → AppendRoom p E out cap n item →
      Cells m E.sp spill → EvalHold E r → Regs one r → r 15 = b →
      CheckedArrives p ⟨ask + 2#64, r, m⟩ fun t =>
        t.mem = placed m (placeAt out n) b len ∧ EvalHold E t.regs ∧
        if len ≤ 1 then t.pc = small ∧ Regs (tiny b) t.regs
        else Regs two t.regs ∧ t.pc = (HeapService.move).base ∧ t.regs 1 = copied ∧
          t.regs 10 = b ∧ t.regs 11 = ptr ∧ t.regs 12 = word len)
    (few : len ≤ 1 → ∀ r m b, Appending p E out cap n item ptr len m →
      Appending p E out cap n item ptr len (copiedOne m b ptr len) →
      AppendRoom p E out cap n item → EvalHold E r → Regs (tiny b) r →
      (len = 1 → SingleByte p E (placeAt out n) item ptr b) →
      CheckedArrives p ⟨small, r, m⟩ fun t =>
        t.mem = pushed (copiedOne m b ptr len) E.vec (placeAt out n) b len ∧ Fin t)
    (back : BackCode p E copied two Last)
    (end_ : 1 < len → ∀ t b, Appending p E out cap n item ptr len t.mem →
      AppendRoom p E out cap n item → Last b t → CheckedArrives p t fun v =>
        v.mem = pushed t.mem E.vec (placeAt out n) b len ∧ Fin v)
    (full : n = cap → Appending p E out cap n item ptr len u.mem →
      CheckedArrives p u fun t => Changes (spots E.sp os) u.mem t.mem ∧ EvalHold E t.regs ∧
        Regs three t.regs ∧
        t.pc = growEntry ∧ t.regs 1 = grew ∧ t.regs 10 = E.vec ∧ t.regs 11 = placeAt out n ∧
        t.regs 12 = item)
    (after : ∀ r m out cap, Appending p E out cap (n + 1) item ptr len m → EvalHold E r →
      Regs three r → CheckedArrives p ⟨grew, r, m⟩ fun t => t.mem = m ∧ Fin t) :
    PushSite p E out cap n item ptr len u ask copied small grew os spill one two three tiny
      Fin := by
  refine ⟨even, kept, enter, taken, hold, few, fun many r m b at_ ranges hold regs block => ?_,
    full, after⟩
  obtain ⟨t, path, same, ready⟩ := back r m b at_.linked hold regs block
  obtain ⟨v, more, memV, fin⟩ := end_ many t b (same ▸ at_) ranges ready
  exact ⟨v, path.trans more, same ▸ memV, fin⟩

end BtcLean.Impl.ISA.RV64.CoreEval
