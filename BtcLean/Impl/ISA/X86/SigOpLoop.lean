import BtcLean.Impl.ISA.X86.SigOpCall

/-!
  # The x86-64 signature counter loop

  The loop measures progress by the unread byte count. Each successful
  read removes the full token, including its payload. A failed read
  exits immediately, regardless of how far it advanced the iterator.

  Checked claims:
  * From any tested cursor, a finite trace reaches the guard check
    with the accumulated low word of sigOpCountFrom.
  * At loop exit, reads outside the nested frame and the low 24
    bytes of the counter frame retain their initial values.
-/

namespace BtcLean.Impl.ISA.X86.SigOps

open BtcLean.Script BtcLean.Impl.ISA.Core.Count
open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE store64 DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word extend_small word_sub)

set_option maxRecDepth 8192

variable {p stop base sp fs : Word} {m : Memory} {op prev : UInt8} {acc : Nat}
  {r initial : Nat → Word} {accurate : Bool}

/-- The loop reaches the guard check with the computed count and
preserves the caller's saved words and all other disjoint memory. -/
def Complete (base sp fs : Word) (initial : Nat → Word) (accurate : Bool)
    (m : Memory) (total : Nat) (t : State) : Prop :=
  t.pc = base + 163 ∧ Held sp initial accurate t.regs ∧
    Changes sp 96 m t.mem ∧ t.fsBase = fs ∧ t.regs 3 = zx (word total)

private theorem prepend {s t : State} {post : State → Prop}
    (path : Reaches s t) (done : Arrives t post) : Arrives s post := by
  obtain ⟨u, trace, result⟩ := done
  exact ⟨u, path.trans trace, result⟩

private theorem update (f : Flags) (live : Live base sp fs initial m stop)
    (keep : Held sp initial accurate r) (old : r 5 = word prev.toNat)
    (count : r 3 = zx (word acc)) (code : readLE m (sp + 12) 4 = word op.toNat) :
    Arrives ⟨base + 107, r, f, m, fs⟩ (Tested base sp fs initial accurate m
      (readLE m (sp + 16) 8) stop op (acc + opcodeSigOps accurate prev op)) := by
  obtain ⟨⟨pc, t, fl, heap, seg⟩, path, atNext, held, mem, eq, value, total⟩ :=
    increment (fs := fs) f live.counter keep old count code
  dsimp only at atNext held mem eq value total
  subst pc heap seg
  exact prepend path (next fl live.counter held live.last rfl value total)

/-- The counter stops at exhaustion or the first failed read. From every
tested cursor, it accumulates the Lean count for the remaining bytes. -/
theorem loop {m : Memory} {p : Word} {prev : UInt8} {acc : Nat}
    (bytes : List UInt8) (s : State) (live : Live base sp fs initial m stop)
    (view : ScriptRange m p stop bytes) (data : Outside sp 96 p bytes.length)
    (pos : readLE m (sp + 16) 8 = p)
    (test : Tested base sp fs initial accurate m p stop prev acc s) :
    Arrives s (Complete base sp fs initial accurate m
      (acc + sigOpCountFrom accurate prev bytes)) := by
  obtain ⟨pc, t, fl, heap, seg⟩ := s
  obtain ⟨pcEq, keep, mem, eq, last, old, count⟩ := test
  dsimp only at pcEq keep mem eq last old count
  subst pc heap seg
  cases bytes with
  | nil =>
    have eq := view.empty.mpr rfl
    rw [ite_eq_right (by rw [eq]; omega : ¬ p.toNat < stop.toNat), sigOpCountFrom]
    exact ⟨_, .refl, rfl, keep, fun _ _ _ => rfl, rfl, count⟩
  | cons op tail =>
    rw [ite_eq_left view.live]
    obtain ⟨⟨pc, u, flags, out, segment⟩, path, pcEq, held, eq, before, total, frame, result⟩ :=
      call fl live keep old count view data pos last
    dsimp only at pcEq held eq before total frame result
    subst pc segment
    apply prepend path
    have again := live.after frame
    have hm := again.counter
    x86_block hm
    cases parsed : Token.read op tail with
    | none =>
      rw [ReadResult, Scan.read, parsed] at result
      rw [result.1, ite_eq_left (by decide), sigOpCountFrom_of_read_none parsed]
      exact ⟨_, .refl, rfl, held, frame, rfl, total⟩
    | some pair =>
      obtain ⟨token, rest⟩ := pair
      obtain ⟨ok, code, suffixView⟩ := result.next view parsed
      rw [ok, ite_eq_right (by decide), sigOpCountFrom_of_read_some parsed, ← Nat.add_assoc]
      have shorter := Token.read_progress parsed
      have away := Count.suffix data view suffixView shorter.le
      have input := suffixView.after (out := out) (fun _ => frame.byte away)
      obtain ⟨tested, steps, ready⟩ :=
        update (.logic false 1) again held before total code
      obtain ⟨done, trace, pcDone, saved, writes, same, answer⟩ :=
        loop rest tested again input away rfl ready
      exact ⟨done, steps.trans trace, pcDone, saved, Count.join frame writes, same, answer⟩
termination_by bytes.length
decreasing_by
  subst_vars
  exact Token.read_progress parsed

end BtcLean.Impl.ISA.X86.SigOps
