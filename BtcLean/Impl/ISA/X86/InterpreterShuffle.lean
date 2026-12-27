import BtcLean.Impl.ISA.X86.InterpreterExits
import BtcLean.Impl.ISA.X86.InterpreterRestacked
import BtcLean.Impl.ISA.X86.InterpreterRetop
import BtcLean.Impl.ISA.X86.InterpreterStackOpcode

/-!
  # Opcodes that only rearrange the stack on x86-64

  The reference has one definition for all opcodes that rearrange the
  stack. Each needs a fixed number of elements and fails if there are
  fewer. This module proves that part once for all of them.

  Checked claims:
  * `StackGrows.shuffle`: a handler agrees with the reference if its code
    leaves for the error exit on a short stack, and if it makes the right
    stack when there are enough elements.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig
open BtcLean.Script (Opcode)
open StackBlock (spots)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m : Memory} {fs old out : Word} {E : EvalCall} {mine temp : List (Word × Nat)}
  {i j k n room cap count cost pc exit need : Nat} {last : List UInt8}
  {rows front mid : List StackRow} {op : UInt8} {o : Opcode} {u : State} {post : State → Prop}

/-- The code at `pc` leaves for `exit` if the stack has at most `few`
elements. -/
def FewCode (pc exit few : Nat) : Prop :=
  ∀ {p : Permissions} {m : Memory} {fs sp vec out : Word} {r : Nat → Word} {f : Flags}
    {count cap : Nat}, Body p m sp vec out count cap → r 5 = sp + 1840#64 → count ≤ few →
    CheckedArrives p ⟨evalEntry + BitVec.ofNat 64 pc, r, f, m, fs⟩ (fun t =>
      t.pc = evalEntry + BitVec.ofNat 64 exit ∧ t.regs 4 = r 4 ∧ t.regs 5 = r 5 ∧
      t.regs 12 = r 12 ∧ t.fsBase = fs ∧ Changes (spots sp [(56#64, 8)]) m t.mem)

/-- A handler fails with status 17 if an operand is missing. -/
theorem FewCode.fails (enter : FewCode pc exit count) (leave : ShortExit exit)
    (fixed : EvalFixed p H lib S base start fs E)
    (h : Stage H S base start E mine (k + j) u.mem n old room last out cap rows [])
    (site : EvalSite fs E (evalEntry + BitVec.ofNat 64 pc) u) (few : rows.length ≤ count)
    (done : Failing p H lib post S base start fs E mine k 17) : Served p lib post u := by
  have body := h.body fixed
  obtain ⟨pcU, r, f, m, fsU⟩ := u
  obtain ⟨pcE, top, frame, script, tls, df⟩ := site
  dsimp only at *
  subst pcE tls
  obtain ⟨-, v, path, pcV, topV, frameV, scriptV, tlsV, keep⟩ := enter (f := f) (fs := fsU) body
    frame few
  refine .code path ?_
  have dfV := path.direction.trans df
  have h1 := h.changes fixed keep (by decide) (by decide)
  have body1 := h1.body fixed
  have ends := h1.exits fixed
  obtain ⟨pc', r', f', m', fs'⟩ := v
  dsimp only at *
  subst pcV tlsV
  obtain ⟨-, t, path', failed⟩ := leave (f := f') (fs := fs') body1.linked body1.room
    (topV.trans top) (frameV.trans frame) ends
  exact .code path' (Failing.next done fixed h1 (scriptV.trans script ▸ failed)
    (path'.direction.trans dfV) (by decide))

/-- The last elements of a stack that has enough of them. -/
theorem top_rows (le : need ≤ rows.length) : ∃ front mid, rows = front ++ mid ∧ mid.length = need :=
  ⟨rows.take (rows.length - need), rows.drop (rows.length - need),
    (List.take_append_drop _ _).symm, by rw [List.length_drop]; omega⟩

/-- The headers of the last elements, and what the code can use. The first of
them is at `head`. -/
theorem Stage.tops (fixed : EvalFixed p H lib S base start fs E)
    (h : Stage H S base start E mine k m n old room last out cap (front ++ mid) temp) :
    ∃ head, head = out + word (24 * front.length) ∧
      (∀ i (lt : i < mid.length), HeaderOf m (head + word (24 * i)) mid[i]) ∧
      Body p m E.sp E.vec out (front.length + mid.length) cap := by
  refine ⟨_, rfl, fun i lt => ?_, by simpa only [List.length_append] using h.body fixed⟩
  have header := h.headers (i := front.length + i) (by rw [List.length_append]; omega)
  rw [List.getElem_append_right (by omega)] at header
  simp only [Nat.add_sub_cancel_left] at header
  rwa [BitVec.add_assoc, Counts.add, ← Nat.mul_add]

/-- A handler that rearranges the stack agrees with the reference if it
does so with enough elements. It may call the helpers of the interpreter. -/
theorem StackGrows.shuffleWith (o : Opcode) (need : Nat) (enter : FewCode pc exit (need - 1))
    (leave : ShortExit exit) (pos : 0 < need) (place : target op = evalEntry + BitVec.ofNat 64 pc)
    (same : ∀ c data next s, Script.Interpreter.execute c data next (Opcode.ofByte op) s =
      Script.Interpreter.applyShuffle o s)
    (short : ∀ stack : List (List UInt8), stack.length < need →
      Script.Interpreter.shuffle o stack = none)
    (main : ∀ {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
      {base start : Memory} {fs : Word} {E : EvalCall} {mine : List (Word × Nat)} {k n : Nat}
      {old : Word} {room : Nat} {last : List UInt8} {out : Word} {cap : Nat}
      {front mid : List StackRow} {u : State} {post : State → Prop},
      StackHelpers p base → EvalFixed p H lib S base start fs E →
      Stage H S base start E mine (k + (cost + wide (front ++ mid).length)) u.mem n old room last
        out cap (front ++ mid) [] →
      EvalSite fs E (evalEntry + BitVec.ofNat 64 pc) u → mid.length = need →
      front.length + need ≤ 4000000 →
      (∀ result, Script.Interpreter.shuffle o (stackItems (front ++ mid)) = some result →
        Checking p H lib post S base start fs E mine k n result) → Served p lib post u) :
    StackGrows cost op := by
  intro p H lib S base start fs E table tx cache ctx c encode pair mine k old room data out cap
    rows next s u post around at_ _ done
  have fixed := around.fixed
  have h := at_.stage
  have few := at_.few
  have site := at_.site
  rw [place] at site
  rw [same] at done
  unfold Script.Interpreter.applyShuffle at done
  rw [← at_.items] at done
  by_cases enough : need ≤ rows.length
  · obtain ⟨front, mid, rfl, size⟩ := top_rows enough
    rw [List.length_append, size] at few
    refine main around.services.helpers fixed h site size few fun result is => ?_
    rw [is] at done
    exact done
  · rw [short _ (by rw [stackItems_length]; omega)] at done
    exact enter.fails leave fixed h site (by omega) done

/-- The same for a handler that does not call them. -/
theorem StackGrows.shuffle (o : Opcode) (need : Nat) (enter : FewCode pc exit (need - 1))
    (leave : ShortExit exit) (pos : 0 < need) (place : target op = evalEntry + BitVec.ofNat 64 pc)
    (same : ∀ c data next s, Script.Interpreter.execute c data next (Opcode.ofByte op) s =
      Script.Interpreter.applyShuffle o s)
    (short : ∀ stack : List (List UInt8), stack.length < need →
      Script.Interpreter.shuffle o stack = none)
    (main : ∀ {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
      {base start : Memory} {fs : Word} {E : EvalCall} {mine : List (Word × Nat)} {k n : Nat}
      {old : Word} {room : Nat} {last : List UInt8} {out : Word} {cap : Nat}
      {front mid : List StackRow} {u : State} {post : State → Prop},
      EvalFixed p H lib S base start fs E →
      Stage H S base start E mine (k + (cost + wide (front ++ mid).length)) u.mem n old room last
        out cap (front ++ mid) [] →
      EvalSite fs E (evalEntry + BitVec.ofNat 64 pc) u → mid.length = need →
      front.length + need ≤ 4000000 →
      (∀ result, Script.Interpreter.shuffle o (stackItems (front ++ mid)) = some result →
        Checking p H lib post S base start fs E mine k n result) → Served p lib post u) :
    StackGrows cost op :=
  StackGrows.shuffleWith o need enter leave pos place same short fun _ => main

end BtcLean.Impl.ISA.X86.Interpreter
