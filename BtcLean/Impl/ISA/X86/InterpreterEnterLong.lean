import BtcLean.Impl.ISA.X86.InterpreterEnterScript

/-!
  # EvalScript refuses a script that is too long on x86-64

  Before tapscript a script may have at most 10000 bytes. The prologue finds
  the length in the script object, stores the status for the script size and
  goes to the common exit.

  Checked claims:
  * The return value is false, and the status is the one for the script size.
  * Only the frame and the status word change.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {fs sp err v script data : Word} {r : Nat → Word}
  {f : Flags} {n : Nat}

/-- Before tapscript both parts of the test clear the low byte. -/
private theorem denied (x y : Word) : (BitVec.zeroExtend 64 (BitVec.truncate 32
    (BitVec.signExtend 64 (BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32
      (x &&& ~~~255#64 ||| 0#64 ||| (y &&& ~~~255#64 ||| 0#64))))))) == 0#64) = true := by
  bv_decide

/-- The slots that the exit reads after the size check fails. -/
def refusedCells : List (Word × Nat × Word) := [(288#64, 8, 0), (304#64, 8, 0)]

/-- Before tapscript a script of more than 10000 bytes leads to the exit with
the status for the script size. -/
theorem enterTooLong (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp)
    (frame : r 5 = sp + 1840#64) (obj : r 12 = script) (read : UserSpan p.readable script 32)
    (object : Core.Storage m script data n) (small : n + 29 < 2 ^ 31) (long : 10000 < n)
    (version : readLE m (sp + 168#64) 4 = v) (known : v = 0 ∨ v = 1)
    (errAt : readLE m (sp + 152#64) 8 = err) (some : err ≠ 0)
    (errWrite : UserSpan p.writable err 4)
    (errAway : DisjointRead err 4 (sp - BitVec.ofNat 64 65760) (65760 + 1856)) :
    CheckedArrives p ⟨evalEntry + 204, r, f, m, fs⟩ (fun t =>
      t.pc = evalEntry + 1411 ∧ t.fsBase = fs ∧ t.regs 4 = r 4 ∧ t.regs 5 = sp + 1840#64 ∧
      t.regs 12 = r 12 ∧ t.regs 14 = 0 ∧ Changes ((err, 4) :: spots sp scriptSlots) m t.mem ∧
      Cells t.mem sp refusedCells ∧ readLE t.mem err 4 = 4) := by
  have whole := linked
  have ex := (linked.piece .start).2
  replace linked := (linked.piece .start).1
  simp only [Piece.image] at linked ex
  have null : (err == 0#64) = false := by simpa using some
  have r28 := read.field 28 4 (by decide)
  have r0 : UserSpan p.readable script 8 := by simpa using read.field 0 8 (by decide)
  rw [show evalEntry + 204 = Piece.start.base + 204 by decide]
  have low28 : BitVec.zeroExtend 64 (BitVec.truncate 32 28#64) = 28#64 := by decide
  rcases object with ⟨-, inline, -⟩ | ⟨size, ptr⟩
  · omega
  replace size : readLE m (script + 28#64) 4 = word (n + 29) := size
  have low := Counts.low (n := n + 29) (by omega)
  have value : (word (n + 29)).toNat = n + 29 := Counts.value (by omega)
  have over (c : Word) (lt : c.toNat < n + 29) :
      (decide ((word (n + 29)).toNat < c.toNat) || word (n + 29) == c) = false := by
    have other : word (n + 29) ≠ c := fun eq => by
      have := congrArg BitVec.toNat eq
      omega
    rw [value, decide_eq_false (by omega), Bool.false_or]
    simpa using other
  have test := over 28#64 (by change 28 < n + 29; omega)
  have limit := over (BitVec.zeroExtend 64 (BitVec.truncate 32 10029#64))
    (by change 10029 < n + 29; omega)
  have old : (decide ((BitVec.zeroExtend 64 (BitVec.truncate 32 v)).toNat <
      (BitVec.zeroExtend 64 (BitVec.truncate 32 (1#64 : Word))).toNat) ||
      BitVec.zeroExtend 64 (BitVec.truncate 32 v) ==
        BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)) = true := by
    rcases known with rfl | rfl <;> decide
  x86_steps 10 linked ex room [frame, obj, size, ptr, errAt, null, low, low28, test, version, old,
    limit, Bool.not_true, denied, Bool.false_eq_true, ↓reduceIte] 329
  x86_steps 1 linked ex room [denied, ↓reduceIte]
  generalize next : storeLE 8 _ _ _ = heap
  have keep : Changes (spots sp scriptSlots) m heap := by
    rw [← next]
    spot_changes
  have now := whole.changes keep fun q mem => by
    obtain ⟨o, own, rfl⟩ := List.mem_map.mp mem
    exact room.store o.1 o.2 ((show ∀ o ∈ scriptSlots, (o.1 + 65760#64).toNat + o.2 ≤ 65760 + 1856
      by decide) o own)
  have errNow : readLE heap (sp + 152#64) 8 = err :=
    Cells.changes (vals := [(152#64, 8, err)]) (List.forall_mem_singleton.mpr errAt) keep
      (spots_apart (show ∀ o ∈ scriptSlots, ∀ z ∈ [((152#64 : Word), 8)], SlotsApart o z by
        decide)) _ (.head _)
  have first : readLE heap (sp + 288#64) 8 = 0 := by
    rw [← next]
    stack_reads
    rfl
  have last : readLE heap (sp + 304#64) 8 = 0 := by
    rw [← next]
    stack_reads
    rfl
  clear next
  refine enterPiece .loop 1574 now (by decide) fun code exT => ?_
  simp only [Piece.image] at code exT
  x86_steps 3 code exT room [frame, errNow] 921
  have far (o : Word) (i : Nat) (fit : (o + 65760#64).toNat + i ≤ 67616) :
      readLE (storeLE 4 heap err 4#64) (sp + o) i = readLE heap (sp + o) i :=
    (Changes.store List.mem_cons_self (off := 0) (by decide) (by simp) _ _ :
      Changes [(err, 4)] heap _).read (List.forall_mem_singleton.mpr (slotAway errAway o fit))
  refine ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, rfl, frame, obj, rfl,
    (keep.mono fun _ => List.mem_cons_of_mem _).trans
      (.store List.mem_cons_self (off := 0) (by decide) (by simp) _ _), ?_, StackReads.four ..⟩
  exact List.forall_mem_cons.mpr ⟨(far _ _ (by decide)).trans first,
    List.forall_mem_singleton.mpr ((far _ _ (by decide)).trans last)⟩

end BtcLean.Impl.ISA.X86.Interpreter
