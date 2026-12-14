import BtcLean.Impl.ISA.X86.SigOpCall
import BtcLean.Impl.ISA.X86.GetOpReuse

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
  * Every suffix passed to the reader inherits the original read permissions.
-/

namespace BtcLean.Impl.ISA.X86.SigOps

open BtcLean.Script BtcLean.Impl.ISA.Core.Count
open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE store64 DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word extend_small word_sub)
open BtcLean.Impl.ISA.RV64 (Permissions)

set_option maxRecDepth 8192

variable {p stop base sp fs : Word} {m : Memory} {op prev : UInt8} {acc : Nat}
  {r initial : Nat → Word} {accurate : Bool}

/-- The loop reaches the guard check with the computed count and
preserves the caller's saved words and all other disjoint memory. -/
def Complete (base sp fs : Word) (initial : Nat → Word) (accurate : Bool)
    (m : Memory) (total : Nat) (t : State) : Prop :=
  t.pc = base + 163 ∧ Held sp initial accurate t.regs ∧
    Changes sp 96 m t.mem ∧ t.fsBase = fs ∧ t.regs 3 = zx (word total)

private theorem update {mode : Option Permissions}
    (ex : Need mode (fun a => UserSpan a.executable base coreAMD64SigOps.size))
    (access : Need mode (fun a => Access a base sp fs (initial 7)))
    (f : Flags) (live : Live base sp fs initial m stop)
    (keep : Held sp initial accurate r) (old : r 5 = word prev.toNat)
    (count : r 3 = zx (word acc)) (code : readLE m (sp + 12) 4 = word op.toNat) :
    ArrivesWith mode ⟨base + 107, r, f, m, fs⟩ (Tested base sp fs initial accurate m
      (readLE m (sp + 16) 8) stop op (acc + opcodeSigOps accurate prev op)) := by
  have added : ArrivesWith mode ⟨base + 107, r, f, m, fs⟩
      (Added base sp fs initial accurate m op (acc + opcodeSigOps accurate prev op)) := by
    cases mode with
    | none => exact increment f live.counter keep old count code
    | some _ =>
      exact incrementWithAccess ex (fun a h => (access a h).read.field 12 4 (by decide))
        f live.counter keep old count code
  apply GetOp.continueWithAccess added
  rintro ⟨pc, t, fl, heap, seg⟩ ⟨atNext, held, mem, eq, value, total⟩
  dsimp only at atNext held mem eq value total
  subst pc heap seg
  cases mode with
  | none => exact next fl live.counter held live.last rfl value total
  | some _ =>
    exact nextWithAccess ex (fun a h => ⟨(access a h).pointer, (access a h).tag,
      (access a h).read.field 16 8 (by decide)⟩) fl live.counter held live.last rfl value total

/-- Each successful token reduces the unread suffix and preserves
access to its remaining bytes. The first unsuccessful read or exhaustion
reaches the guard with the accumulated Lean count. -/
theorem loopWithAccess {mode : Option Permissions}
    {m : Memory} {p : Word} {prev : UInt8} {acc : Nat}
    (bytes : List UInt8) (s : State)
    (access : Need mode (fun a => Access a base sp fs (initial 7) ∧
      UserSpan a.readable p bytes.length))
    (live : Live base sp fs initial m stop)
    (view : ScriptRange m p stop bytes) (data : Outside sp 96 p bytes.length)
    (pos : readLE m (sp + 16) 8 = p)
    (test : Tested base sp fs initial accurate m p stop prev acc s) :
    ArrivesWith mode s (Complete base sp fs initial accurate m
      (acc + sigOpCountFrom accurate prev bytes)) := by
  obtain ⟨pc, t, fl, heap, seg⟩ := s
  obtain ⟨pcEq, keep, mem, eq, last, old, count⟩ := test
  dsimp only at pcEq keep mem eq last old count
  subst pc heap seg
  have ex : Need mode (fun a => UserSpan a.executable base coreAMD64SigOps.size) :=
    fun a h => (access a h).1.text
  cases bytes with
  | nil =>
    have eq := view.empty.mpr rfl
    rw [ite_eq_right (by rw [eq]; omega : ¬ p.toNat < stop.toNat), sigOpCountFrom]
    refine ArrivesWith.refl ?_ ⟨rfl, keep, fun _ _ _ => rfl, rfl, count⟩
    exact fun a h => ((ex a h).2 163 (by decide +kernel)).1
  | cons op tail =>
    rw [ite_eq_left view.live]
    have called : ArrivesWith mode ⟨base + 88, t, fl, m, fs⟩
        (ReadBack base sp fs initial accurate m p (op :: tail) prev acc) := by
      cases mode with
      | none => exact call fl live keep old count view data pos last
      | some _ => exact callWithAccess access fl live keep old count view data pos last
    apply GetOp.continueWithAccess called
    rintro ⟨pc, u, flags, out, segment⟩ ⟨pcEq, held, eq, before, total, frame, result⟩
    dsimp only at pcEq held eq before total frame result
    subst pc segment
    have again := live.after frame
    have hm := again.counter
    x86_block hm
    cases parsed : Token.read op tail with
    | none =>
      rw [ReadResult, Scan.read, parsed] at result
      rw [result.1, ite_eq_left (by decide), sigOpCountFrom_of_read_none parsed]
      refine ArrivesWith.refl ?_ ⟨rfl, held, frame, rfl, total⟩
      exact fun a h => ((ex a h).2 163 (by decide +kernel)).1
    | some pair =>
      obtain ⟨token, rest⟩ := pair
      obtain ⟨ok, code, suffixView⟩ := result.next view parsed
      rw [ok, ite_eq_right (by decide), sigOpCountFrom_of_read_some parsed, ← Nat.add_assoc]
      have shorter := Token.read_progress parsed
      have away := Count.suffix data view suffixView shorter.le
      have input := suffixView.after (out := out) (fun _ => frame.byte away)
      have remaining : Need mode (fun a => Access a base sp fs (initial 7) ∧
          UserSpan a.readable (readLE out (sp + 16) 8) rest.length) := by
        intro a h
        obtain ⟨frameAccess, script⟩ := access a h
        rw [ReadResult, Scan.read, parsed] at result
        rw [result.2.2]
        obtain ⟨_, _, _, size⟩ := Token.read_consumes parsed
        exact ⟨frameAccess, script.field token.byteSize rest.length (by omega)⟩
      apply GetOp.continueWithAccess (update ex (fun a h => (access a h).1)
        (.logic false 1) again held before total code)
      intro tested ready
      apply (loopWithAccess rest tested remaining again input away rfl ready).mono
      rintro done ⟨pcDone, saved, writes, same, answer⟩
      exact ⟨pcDone, saved, Count.join frame writes, same, answer⟩
termination_by bytes.length
decreasing_by
  subst_vars
  exact Token.read_progress parsed

/-- The counter stops at exhaustion or the first failed read. From every
tested cursor, it accumulates the Lean count for the remaining bytes. -/
theorem loop {m : Memory} {p : Word} {prev : UInt8} {acc : Nat}
    (bytes : List UInt8) (s : State) (live : Live base sp fs initial m stop)
    (view : ScriptRange m p stop bytes) (data : Outside sp 96 p bytes.length)
    (pos : readLE m (sp + 16) 8 = p)
    (test : Tested base sp fs initial accurate m p stop prev acc s) :
    Arrives s (Complete base sp fs initial accurate m
      (acc + sigOpCountFrom accurate prev bytes)) :=
  loopWithAccess (mode := none) bytes s (by simp [Need]) live view data pos test

end BtcLean.Impl.ISA.X86.SigOps
