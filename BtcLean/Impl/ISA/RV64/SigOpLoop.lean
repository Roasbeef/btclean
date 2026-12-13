import BtcLean.Impl.ISA.RV64.SigOpCall

/-!
  # The RV64 signature counter loop

  The loop measures progress by the unread byte count. Each successful
  read removes the full token, including its payload. A failed read
  exits immediately, regardless of how far it advanced the iterator.

  Checked claims:
  * From any tested cursor, a finite trace reaches the guard check
    with the accumulated low word of sigOpCountFrom.
  * At loop exit, reads outside the nested frame and the low 24
    bytes of the counter frame retain their initial values.
-/

namespace BtcLean.Impl.ISA.RV64.SigOps

open BtcLean.Script BtcLean.Impl.ISA.Core.Count
open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word extend_small word_sub)

set_option maxRecDepth 8192

variable {p stop base sp guard : Word} {m : Memory} {op prev : UInt8} {acc : Nat}
  {r initial : Nat → Word} {accurate : Bool}

/-- The loop reaches the guard check with the computed count and
preserves the caller's saved words and all other disjoint memory. -/
def Complete (base sp guard : Word) (initial : Nat → Word) (accurate : Bool)
    (m : Memory) (total : Nat) (t : State) : Prop :=
  t.pc = base + 148 ∧ Held sp guard initial accurate t.regs ∧
    Changes sp 112 m t.mem ∧ t.regs 9 = sx (word total)

private theorem update (live : Live base sp guard initial m stop)
    (keep : Held sp guard initial accurate r) (old : r 18 = word prev.toNat)
    (count : r 9 = sx (word acc)) (code : readLE m (sp + 12) 4 = word op.toNat) :
    Arrives ⟨base + 106, r, m⟩ (Tested base sp guard initial accurate m
      (readLE m (sp + 16) 8) stop op (acc + opcodeSigOps accurate prev op)) := by
  obtain ⟨⟨pc, t, heap⟩, path, atNext, held, mem, value, total⟩ :=
    increment live.1.counter keep old count code
  dsimp only at atNext held mem value total
  subst pc heap
  exact Arrives.prepend path (next live.1.counter held live.1.last rfl value total)

/-- The counter stops at exhaustion or the first failed read. From every
tested cursor, it accumulates the Lean count for the remaining bytes. -/
theorem loop {m : Memory} {p : Word} {prev : UInt8} {acc : Nat}
    (bytes : List UInt8) (s : State) (live : Live base sp guard initial m stop)
    (view : ScriptRange m p stop bytes) (data : Outside sp 112 p bytes.length)
    (pos : readLE m (sp + 16) 8 = p)
    (test : Tested base sp guard initial accurate m p stop prev acc s) :
    Arrives s (Complete base sp guard initial accurate m
      (acc + sigOpCountFrom accurate prev bytes)) := by
  obtain ⟨pc, t, heap⟩ := s
  obtain ⟨pcEq, keep, mem, last, old, count⟩ := test
  dsimp only at pcEq keep mem last old count
  subst pc heap
  cases bytes with
  | nil =>
    have eq := view.empty.mpr rfl
    rw [ite_eq_right (by rw [eq]; omega : ¬ p.toNat < stop.toNat), sigOpCountFrom]
    exact ⟨_, .refl, rfl, keep, fun _ _ _ => rfl, count⟩
  | cons op tail =>
    rw [ite_eq_left view.live]
    obtain ⟨⟨pc, u, out⟩, path, pcEq, held, before, total, frame, result⟩ :=
      call live keep old count view data pos last
    dsimp only at pcEq held before total frame result
    subst pc
    apply Arrives.prepend path
    have again := live.after frame
    have hm := again.1.counter
    rv_block hm
    cases parsed : Token.read op tail with
    | none =>
      rw [ReadResult, Scan.read, parsed] at result
      rw [result.1, ite_eq_left (by decide), sigOpCountFrom_of_read_none parsed]
      exact ⟨_, .refl, rfl, held, frame, total⟩
    | some pair =>
      obtain ⟨token, rest⟩ := pair
      obtain ⟨ok, code, suffixView⟩ := result.next view parsed
      rw [ok, ite_eq_right (by decide), sigOpCountFrom_of_read_some parsed, ← Nat.add_assoc]
      have shorter := Token.read_progress parsed
      have away := Count.suffix data view suffixView shorter.le
      have input := suffixView.after (out := out) (fun _ => frame.byte away)
      obtain ⟨tested, steps, ready⟩ := update again held before total code
      obtain ⟨done, trace, pcDone, saved, writes, answer⟩ :=
        loop rest tested again input away rfl ready
      exact ⟨done, steps.trans trace, pcDone, saved, Count.join frame writes, answer⟩
termination_by bytes.length
decreasing_by
  subst_vars
  exact Token.read_progress parsed

end BtcLean.Impl.ISA.RV64.SigOps
