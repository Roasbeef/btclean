import BtcLean.Impl.ISA.X86.InterpreterCheckCall
import BtcLean.Impl.ISA.X86.InterpreterHelperNumber

/-!
  # Calls that read a stack element as a number on x86-64

  A handler passes an element of the stack and a slot of its frame to the
  constructor of `CScriptNum`.

  Checked claims:
  * After the call the slot holds the number of the reference, and the stack
    of the interpreter is the same.
  * The other slots of the frame above the stack pointer keep their values.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig
open BtcLean.Script (ScriptNum.read ScriptNum.decode)
open StackBlock (spots)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m : Memory} {fs old out back o : Word} {E : EvalCall}
  {mine temp : List (Word × Nat)} {k n i room cap limit : Nat} {last : List UInt8}
  {rows : List StackRow} {g : Nat → Word} {u : State} {post : State → Prop} {v : Int}

/-- A good number has at most `limit` bytes. -/
theorem read_some {bytes : List UInt8} (h : ScriptNum.read false limit bytes = some v) :
    bytes.length ≤ limit ∧ ScriptNum.decode bytes = v := by
  unfold ScriptNum.read at h
  split at h
  · contradiction
  · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
    exact ⟨by omega, h⟩

/-- An element is read as a number by a call. -/
theorem Stage.numberCall (helpers : StackHelpers p base)
    (fixed : EvalFixed p H lib S base start fs E)
    (h : Stage H S base start E mine k u.mem n old room last out cap rows temp)
    (call : Calling E.sp fs g m coreAMD64ReadNumberBase back u) (df : u.directionFlag = false)
    (user : back.toNat < 2 ^ 47) (place : Above o 8) (free : ∀ z ∈ stageSlots, SlotsApart (o, 8) z)
    (result : u.regs 7 = E.sp + o) (lt : i < rows.length) (from_ : u.regs 6 = out + word (24 * i))
    (minimal : u.regs 2 = 0) (largest : u.regs 1 = word limit) (wide : limit ≤ 5)
    (number : ScriptNum.read false limit rows[i].bytes = some v)
    (next : ∀ w, CallSite E.sp fs g back w → readLE w.mem (E.sp + o) 8 = BitVec.ofInt 64 v →
      (∀ o' i, Above o' i → SlotsApart (o, 8) (o', i) →
        readLE w.mem (E.sp + o') i = readLE u.mem (E.sp + o') i) →
      Stage H S base start E mine k w.mem n old room last out cap rows temp → Served p lib post w) :
    Served p lib post u := by
  have room' := fixed.frame.room fixed.ses (by decide)
  have linkAt := call.link
  obtain ⟨few, rfl⟩ := read_some number
  rw [call.top, linkSlot_eq] at linkAt
  obtain ⟨pc, r, f, m0, fs0⟩ := u
  obtain ⟨rfl, rfl, mem, top, kept⟩ := call
  dsimp only at *
  rw [linkSlot_eq] at top
  obtain ⟨-, t, path, pc, top', kept', tls, heap, keep, stored⟩ := numberBody (H := H) (f := f)
    (guard := E.guard) (helpers.work fixed.ses h.work) room' place top user linkAt
    ((fixed.ses.canary h.work).trans fixed.guard) fixed.ses.tls (fixed.frame.guard fixed.ses) result
    from_ minimal largest few wide (h.operand fixed lt fixed.frame.inside)
  have all : Changes (spots E.sp ((o, 8) :: numberSlots)) m0 t.mem := by
    rw [stored]
    exact keep.behind.trans storeLE_changes.wider
  refine .code path (next t ⟨pc, top', fun j mem => (kept' j mem).trans (kept j mem), tls,
    path.direction.trans df⟩ ?_ (fun o' i above other => ?_) (h.changes fixed all ?_ ?_))
  · rw [stored]
    exact StackReads.eight _ _ _
  · rw [stored]
    refine (storeLE_changes.read (Clear.apart (r := (E.sp + o', i)) (List.forall_mem_singleton.mpr
      other.spots))).trans (keep.read (above.clear (by decide)))
  · exact List.forall_mem_cons.mpr ⟨free, by decide⟩
  · exact List.forall_mem_cons.mpr ⟨place.1, by decide⟩

end BtcLean.Impl.ISA.X86.Interpreter
