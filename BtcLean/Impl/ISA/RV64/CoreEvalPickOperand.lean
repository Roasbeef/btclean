import BtcLean.Impl.ISA.RV64.CoreEvalCount
import BtcLean.Impl.ISA.RV64.CoreEvalPickFindCode
import BtcLean.Impl.ISA.RV64.CoreEvalPickPushCode
import BtcLean.Impl.ISA.RV64.CoreEvalPickSaveCode
import BtcLean.Impl.ISA.RV64.CoreEvalSave
import BtcLean.Impl.ISA.RV64.CoreEvalStackOpcode

/-!
  # The common part of OP_PICK and OP_ROLL on RV64

  Both opcodes read and check the number in the same way. At the end both
  push the copy in the frame and release it.

  Checked claims:
  * `StackGrows.pickOrRoll`: the handler fails like the reference. Otherwise
    the code of the copy starts with the header of the right element.
  * `pickPushed`: the end of the handler pushes the copy.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (Opcode)
open BtcLean.Script.Interpreter (readNumber)
open CoreSha (saved)
open CoreSpend

set_option maxRecDepth 65536

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start : Memory} {cell old out t : Word} {E : EvalCall} {mine : List (Word × Nat)}
  {i k n room cap : Nat} {last bytes : List UInt8} {rows front tail : List StackRow}
  {row : StackRow} {u : State} {post : State → Prop} {op : UInt8} {roll : Bool}

/-- A number that the reference accepts. -/
private theorem read_ok (ok : readNumber bytes ≠ .error .invalidNumber) :
    ∃ v : Int, Script.ScriptNum.read false 4 bytes = some v ∧ readNumber bytes = .ok v ∧
      v.natAbs < 2 ^ 31 := by
  unfold readNumber at ok ⊢
  cases read : Script.ScriptNum.read false 4 bytes with
  | none => rw [read] at ok; exact absurd rfl ok
  | some v =>
    have small := Script.ScriptNum.abs_lt_of_read_eq_some read
    refine ⟨v, rfl, rfl, ?_⟩
    rw [Int.abs_eq_natAbs] at small
    exact_mod_cast small

/-- One element in the middle of the stack. -/
private theorem split_rows (lt : i < rows.length) : ∃ front row tail,
    rows = front ++ row :: tail ∧ tail.length = i := by
  refine ⟨rows.take (rows.length - (i + 1)), rows[rows.length - (i + 1)],
    rows.drop (rows.length - (i + 1) + 1), by simp, ?_⟩
  rw [List.length_drop]
  omega

/-- The element below `tail` in the reference, and the stack without it. -/
private theorem items_pick :
    (stackItems (front ++ row :: tail))[tail.length]? = some row.bytes ∧
      (stackItems (front ++ row :: tail)).eraseIdx tail.length = stackItems (front ++ tail) := by
  have size : (stackItems tail).length = tail.length := stackItems_length
  have split : stackItems (front ++ row :: tail) =
      stackItems tail ++ row.bytes :: stackItems front := by simp [stackItems]
  rw [split]
  refine ⟨?_, ?_⟩
  · rw [List.getElem?_append_right (by omega), size, Nat.sub_self, List.getElem?_cons_zero]
  · rw [List.eraseIdx_append_of_length_le (by omega), size, Nat.sub_self, List.eraseIdx_cons_zero]
    simp [stackItems]

/-- The common part of both opcodes. -/
theorem StackGrows.pickOrRoll (place : target op = evalEntry + BitVec.ofNat 64 2350)
    (same : ∀ c data next s, Script.Interpreter.execute c data next (Opcode.ofByte op) s =
      Script.Interpreter.pickOrRoll roll s)
    (main : ∀ {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
      {base start : Memory} {cell : Word} {E : EvalCall} {mine : List (Word × Nat)} {k n : Nat}
      {old : Word} {room : Nat} {last : List UInt8} {out : Word} {cap : Nat}
      {front tail : List StackRow} {row : StackRow} {u : State} {post : State → Prop},
      EvalFixed p H lib S base start cell E →
      Loaded H S base start E mine (k + (2 + share (front ++ row :: tail).length) + 1) u.mem n old
        room last out cap (front ++ row :: tail) [] [] →
      Reach E 8638 ((8, out + word (24 * front.length)) :: pickKeep tail.length) u →
      readLE u.mem (E.sp + 204#64) 4 = word op.toNat → front.length + (tail.length + 1) ≤ 4000000 →
      Checking p H lib post S base start E mine k n
        (row.bytes :: stackItems (front ++ if roll then tail else row :: tail)) →
      Served p lib post u) :
    StackGrows 3 op := by
  intro p H lib S base start cell E table tx cache ctx c encode pair mine k old room data out cap
    rows next s u post around at_ numbers done
  have fixed := around.fixed
  have h := at_.stage
  have few := at_.few
  have site := at_.site
  have opcode := at_.opcode
  rw [place] at site
  rw [same] at done numbers
  unfold Script.Interpreter.pickOrRoll at done numbers
  rw [← at_.items] at done numbers
  obtain ⟨pc, r, m⟩ := u
  obtain ⟨pcE, hold⟩ := site
  dsimp only at *
  subst pcE
  have body := h.body fixed
  rcases List.eq_nil_or_concat' rows with rfl | ⟨rest, operand, rfl⟩
  · obtain ⟨t, path, failed⟩ := pickFew body hold (by simp)
    exact .code path (Failing.next done fixed h hold failed (by decide))
  rcases List.eq_nil_or_concat' rest with rfl | ⟨rest', under, rfl⟩
  · obtain ⟨t, path, failed⟩ := pickFew body hold (by simp)
    exact .code path (Failing.next done fixed h hold failed (by decide))
  have size : (rest' ++ [under] ++ [operand]).length = rest'.length + 2 := by simp
  have items : stackItems (rest' ++ [under] ++ [operand]) =
      operand.bytes :: under.bytes :: stackItems rest' := by simp [stackItems]
  have items' : under.bytes :: stackItems rest' = stackItems (rest' ++ [under]) := by
    simp [stackItems]
  rw [size] at few body
  rw [items] at done numbers
  obtain ⟨v, read, ok, small⟩ := read_ok (bytes := operand.bytes)
    (fun bad => numbers (by simp only [bad]; rfl))
  simp only [ok, bind, Except.bind] at done
  rw [items'] at done
  -- the call that reads the number
  obtain ⟨t, path, memT, holdT, pcT, link, a0, a1, a2, a3⟩ := pickEnter body hold
    (h.cells (104#64, 8, 0) (by simp [EvalCall.cells]))
  rw [← memT] at h opcode
  refine .code path (h.numberCall (vals := []) around.services.helpers fixed pcT link (by decide)
    (by decide) (by decide) (by decide) a0 (i := rest'.length + 1) (by simp) a1 a2 a3 (by decide)
    holdT (by simp [Regs]) (by simp) (by simpa using read)
    fun w pcW holdW _ slot quiet h2 => ?_)
  have op2 := (quiet 204#64 4 (by decide) (by decide)).trans opcode
  -- the operand leaves the stack
  have body2 := h2.body fixed
  obtain ⟨header, end_, fewer, source, -, -⟩ := h2.top fixed
  obtain ⟨pc, q, m2⟩ := w
  dsimp only at *
  subst pcW
  have after (x : State) (pcX : x.pc = evalEntry + 2444#64) (holdX : EvalHold E x.regs)
      (regsX : Regs [(26, BitVec.ofInt 64 v)] x.regs) (clean : Untouched E [] [] m2 x.mem)
      (h3 : Stage H S base start E mine
        (k + (3 + wide (rest' ++ [under] ++ [operand]).length)) x.mem s.opCount old room data out
        cap (rest' ++ [under]) []) : Served p lib post x := by
    have op3 := (clean.1 204#64 4 (by decide)).trans op2
    have body := h3.body fixed
    have count : (rest' ++ [under]).length = rest'.length + 1 := by simp
    have index := regsX _ (List.mem_singleton_self _)
    obtain ⟨pc, q', m3⟩ := x
    dsimp only at *
    subst pcX
    rw [count] at body
    by_cases bad : v < 0 ∨ (rest'.length : Int) < v
    · obtain ⟨y, path, failed⟩ := pickBad body holdX index small bad
      refine .code path (Failing.next (j := _) ?_ fixed h3 holdX failed (by decide))
      rcases bad with neg | big
      · simp only [neg, ↓reduceIte] at done
        exact done
      · have none : (stackItems (rest' ++ [under]))[v.toNat]? = none := by
          rw [List.getElem?_eq_none_iff, stackItems_length, count]
          omega
        simp only [show ¬v < 0 by omega, ↓reduceIte, none] at done
        exact done
    · obtain ⟨pos, le⟩ := not_or.mp bad
      obtain ⟨i, rfl⟩ := Int.eq_ofNat_of_zero_le (Int.not_lt.mp pos)
      obtain ⟨front, row, tail, split, len⟩ := split_rows (i := i) (rows := rest' ++ [under])
        (by omega)
      have total : front.length + (tail.length + 1) = rest'.length + 1 := by
        rw [← count, split]
        simp
      obtain ⟨y, path, memY, siteY⟩ := pickFind (i := i) body holdX
        (index.trans (BitVec.ofInt_natCast ..)) (by omega)
      rw [← memY] at h3 op3
      rw [split] at h3 done
      refine .code path (main (k := k) fixed (h3.loaded.less ?_) ?_ op3 (by omega) ?_)
      · have := share_mono (show (front ++ row :: tail).length ≤ (front ++ row :: tail ++
          [operand]).length by simp)
        unfold wide
        omega
      · rw [show rest'.length - i = front.length by omega] at siteY
        rw [len]
        exact siteY
      · obtain ⟨item, rest⟩ := items_pick (front := front) (row := row) (tail := tail)
        rw [len] at item rest
        simp only [show ¬(i : Int) < 0 by omega, ↓reduceIte, Int.toNat_natCast,
          item, rest] at done
        cases roll <;> exact done
  refine h2.popped (os := []) (temp := []) (vals := [(26, BitVec.ofInt 64 v)])
    (back := evalEntry + 2444#64) (Q := fun x => x.pc = evalEntry + 2444#64) fixed (by decide)
    (by simp [saved]) (by simp) (by simp) (by simp) ?_ after after
  obtain ⟨x, path, memX, rest⟩ := pickPop body2.linked body2.room holdW body2.readVec
    body2.writeVec body2.evenVec body2.first end_ rfl fewer source (place_even h2.even _)
    (h2.topVec fixed) header.first header.stop slot small
  refine ⟨x, path, ?_, ?_, rest⟩
  · rw [memX]
    exact storeLE_changes
  · rw [memX, X86.StackReads.eight]

/-- The end of both opcodes. -/
theorem pickPushed (fixed : EvalFixed p H lib S base start cell E)
    (h : Loaded H S base start E mine (k + 1 + growth rows.length cap) u.mem n old room last out cap
      rows [⟨696#64, t, bytes⟩] []) (short : bytes.length ≤ 520) (few : rows.length ≤ 4000256)
    (site : Reach E 8742 [(25, readLE u.mem (E.vec + 8#64) 8), (20, third)] u)
    (done : Checking p H lib post S base start E mine k n (bytes :: stackItems rows)) :
    Served p lib post u := by
  have body := h.stage.body fixed
  have null := (h.vecs ⟨696#64, t, bytes⟩ (by simp)).null
  refine h.push (slot := 696#64) fixed (by simp) short few ⟨by simp, by simp⟩
    (pickPush short null body.room body.readVec body.evenVec site) fun v out cap x site h => ?_
  refine pickFree.free pickFreed (by decide) (by simp [saved]) fixed h short site
    fun v site h => ?_
  exact Checking.counted fixed h.stage site.1 (site.2 (20, third) (by simp))
    (by simpa [stackItems] using done)

end BtcLean.Impl.ISA.RV64.CoreEval
