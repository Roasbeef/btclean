import BtcLean.Impl.ISA.RV64.CoreEvalCheckCall
import BtcLean.Impl.ISA.RV64.CoreEvalHelperNumber

/-!
  # Calls that read a stack element as a number on RV64

  A handler passes an element of the stack and a slot of its frame to the
  constructor of `CScriptNum`.

  Checked claims:
  * After the call the slot holds the number of the reference, and the stack
    of the interpreter is the same.
  * The other slots of the frame above the stack pointer keep their values.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSha (saved)
open CoreSpend
open BtcLean.Script.ScriptNum (decode)
open StackBlock (spots)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m : Memory} {back cell o old out : Word} {bytes last : List UInt8}
  {i n k room cap limit : Nat} {E : EvalCall} {mine temp : List (Word × Nat)}
  {rows : List StackRow} {vals : List (Nat × Word)} {u : State} {post : State → Prop} {v : Int}

/-- A good number has at most `limit` bytes. -/
private theorem read_some (h : Script.ScriptNum.read false limit bytes = some v) :
    bytes.length ≤ limit ∧ decode bytes = v := by
  unfold Script.ScriptNum.read at h
  split at h
  · contradiction
  · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
    exact ⟨by omega, h⟩

/-- An element is read as a number by a call. -/
theorem Stage.numberCall (helpers : StackHelpers p base)
    (fixed : EvalFixed p H lib S base start cell E)
    (h : Stage H S base start E mine k u.mem n old room last out cap rows temp)
    (pc : u.pc = coreRV64ReadNumberBase) (link : u.regs 1 = back) (even : back.toNat % 2 = 0)
    (place : Above o 8) (levelPlace : o.toNat % 8 = 0)
    (free : ∀ z ∈ stageSlots, SlotsApart (o, 8) z)
    (result : u.regs 10 = E.sp + o) (lt : i < rows.length)
    (from_ : u.regs 11 = out + word (24 * i)) (minimal : u.regs 12 = 0)
    (largest : u.regs 13 = word limit) (wide : limit ≤ 5) (hold : EvalHold E u.regs)
    (regs : Regs vals u.regs) (held : ∀ v ∈ vals, v.1 ∈ saved)
    (number : Script.ScriptNum.read false limit rows[i].bytes = some v)
    (next : ∀ w, w.pc = back → EvalHold E w.regs → Regs vals w.regs →
      readLE w.mem (E.sp + o) 8 = BitVec.ofInt 64 v →
      (∀ o' i, Above o' i → SlotsApart (o, 8) (o', i) →
        readLE w.mem (E.sp + o') i = readLE u.mem (E.sp + o') i) →
      Stage H S base start E mine k w.mem n old room last out cap rows temp → Served p lib post w) :
    Served p lib post u := by
  obtain ⟨few, rfl⟩ := read_some number
  obtain ⟨pcU, r, m0⟩ := u
  dsimp only at *
  subst pc
  obtain ⟨t, path, pc, kept, heap, keep, stored⟩ := numberBody (H := H)
    (helpers.work fixed.ses h.work) (fixed.frame.room fixed.ses) (fixed.frame.seen fixed.ses h.work)
    place levelPlace hold.all.1 link even result from_ minimal largest few wide
    (h.operand fixed lt fixed.frame.inside)
  have all : Changes (spots E.sp ((o, 8) :: numberSlots)) m0 t.mem := by
    rw [stored]
    exact keep.behind.trans storeLE_changes.wider
  refine .code path (next t pc
    (hold.keep fun j mem => kept j ((by decide : ∀ j ∈ evalKept, j ∈ 2 :: saved) j mem))
    (fun w mem => (kept w.1 (List.mem_cons_of_mem _ (held w mem))).trans (regs w mem)) ?_
    (fun o' i above other => ?_) (h.changes fixed all ?_ ?_))
  · rw [stored]
    exact X86.StackReads.eight _ _ _
  · rw [stored]
    refine (storeLE_changes.read (Clear.apart (r := (E.sp + o', i)) (List.forall_mem_singleton.mpr
      other.spots))).trans (keep.read (above.clear (by decide)))
  · exact List.forall_mem_cons.mpr ⟨free, by decide⟩
  · exact List.forall_mem_cons.mpr ⟨place.1, by decide⟩

end BtcLean.Impl.ISA.RV64.CoreEval
