import BtcLean.Impl.ISA.RV64.CoreEvalNipCode
import BtcLean.Impl.ISA.RV64.CoreEvalShuffle

/-!
  # OP_NIP on RV64

  Checked claims:
  * `nipRuns`: OP_NIP has the result of the reference and makes no request
    for storage. The block of the removed element is released. If an element
    is missing it fails with the status 17.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend

set_option maxRecDepth 65536

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m heap : Memory} {cell old out head : Word} {E : EvalCall} {mine : List (Word × Nat)}
  {k n room cap : Nat} {last : List UInt8} {front : List StackRow} {a b : StackRow}

/-- After the first moves the stack has the top element below an empty one,
and the block of the removed element is temporary. -/
private theorem Stage.nipped (fixed : EvalFixed p H lib S base start cell E)
    (h : Stage H S base start E mine k m n old room last out cap (front ++ [a, b]) [])
    (at_ : head = out + word (24 * front.length))
    (keep : Changes [(head, 48)] m heap)
    (fields : HeaderOf heap head b ∧ HeaderOf heap (head + 24#64) noRow) :
    Stage H S base start E mine k heap n old room last out cap (front ++ [b, noRow]) a.blocks := by
  have fits := h.stack.fits
  rw [List.length_append, show [a, b].length = 2 from rfl] at fits
  have small := h.stack.small
  have away : Clear [(head, 48)] (E.vec + 8#64) 8 :=
    .apart (r := (E.vec + 8#64, 8)) (List.forall_mem_singleton.mpr
      (at_ ▸ (h.headerAway fixed (j := 2) (by decide) fits).1.mono (vecEnd E)).symm)
  refine h.retop (os := []) fixed (j := 2) (by omega) fits at_ (keep.mono ?_) (by simp) (by simp)
    (fun i lt => ?_) ?_ ?_ (by simp) ?_ ?_
  · simp
  · match i, lt with
    | 0, _ => simpa [word] using fields.1
    | 1, _ => simpa [word] using fields.2
  · exact List.forall_mem_cons.mpr ⟨h.holds b (by simp), by simp [holds_none]⟩
  · rw [keep.read away, h.stack.last, List.length_append]
    rfl
  · exact List.forall_mem_cons.mpr ⟨h.short b (by simp), by simp⟩
  · simpa [rowBlocks, StackRow.blocks, scriptBlocks_none] using List.perm_append_comm

/-- OP_NIP. -/
theorem nipRuns : StackGrows 0 0x77 := by
  refine StackGrows.shuffle .nip 2 (pc := 4464) nipFew (by decide) rfl (fun _ _ _ _ => rfl)
    (fun stack few => ?_) ?_
  · match stack, few with
    | [], _ => rfl
    | [_], _ => rfl
  intro p H lib S base start cell E mine k n old room last out cap front mid u post _ _ fixed h site
    size few done
  replace h := h.fewer
  match mid, size with
  | [a, b], _ => ?_
  obtain ⟨head, at_, heads, body⟩ := h.tops fixed
  have ha := heads 0 (by simp)
  have hb := heads 1 (by simp)
  have result := done (stackItems (front ++ [b]))
    (by simp [stackItems, Script.Interpreter.shuffle])
  simp only [HeaderOf, List.getElem_cons_zero, List.getElem_cons_succ, word, Nat.mul_zero,
    Nat.mul_one, BitVec.add_assoc, BitVec.reduceAdd, BitVec.add_zero] at ha hb
  have holdA := h.holds a (by simp)
  -- the end of the stack moves, and the loop goes on
  have finish (v : State) (stage : Stage H S base start E mine k v.mem n old room last out cap
      (front ++ [b, noRow]) []) (pcV : v.pc = evalEntry + 4544) (hold : EvalHold E v.regs)
      (r15 : v.regs 15 = head + 48#64) : Served p lib post v := by
    have body' := stage.body fixed
    obtain ⟨_, rfl, headsV, -⟩ := stage.tops fixed
    have h3 : readLE v.mem (head + 24#64) 8 = 0#64 := at_ ▸ (headsV 1 (by simp)).1
    rw [List.length_append] at body'
    obtain ⟨pc, r, m⟩ := v
    dsimp only at *
    subst pcV
    obtain ⟨t, path, moved, keep, end_⟩ := nipEnd body' hold at_ r15 h3
    have cut := Stage.cut (front := front ++ [b]) (j := 1) (os := []) fixed (by simpa using stage)
      one_ne_zero keep (by simp) (by simp) (by
        rw [end_, at_, BitVec.add_assoc, List.length_append, List.length_singleton]
        exact congrArg (out + ·) (X86.Counts.add (24 * front.length) 24))
    exact .code path (moved.checking (by simp) cut result)
  obtain ⟨pc, r, m⟩ := u
  obtain ⟨pcE, hold⟩ := site
  dsimp only at *
  subst pcE
  obtain ⟨t, path, keep, ⟨h0, h1, h2, h3, h4, h5⟩, holdT, rest⟩ :=
    nipMove body hold at_ ha.1 ha.2.2 hb.1 hb.2.1 hb.2.2
  have stage := h.nipped fixed at_ keep ⟨⟨h0, h1, h2⟩, by simpa [HeaderOf, word, BitVec.add_assoc]
    using ⟨h3, h4, h5⟩⟩
  refine .code path ?_
  by_cases none : a.ptr = 0
  · rw [ite_eq_left none] at rest
    have free : a.blocks = [] := by simp [StackRow.blocks, scriptBlocks, holdA.null.mpr none]
    rw [free] at stage
    exact finish t stage rest.1 holdT rest.2
  · rw [ite_eq_right none] at rest
    obtain ⟨pcT, link, dst, count⟩ := rest
    have some : a.cap ≠ 0 := fun eq => none (holdA.null.mp eq)
    rw [StackRow.blocks, blocks_some some] at stage
    refine stage.destroy fixed ⟨pcT, rfl, link, holdT.all.1, fun _ _ => rfl⟩ (by decide) dst count
      (by have := holdA.small; omega) fun v siteV _ stageV => ?_
    have body' := stageV.body fixed
    rw [List.length_append] at body'
    obtain ⟨pc', r', m'⟩ := v
    have pcV := siteV.pc
    have holdV := holdT.back siteV
    dsimp only at *
    subst pcV
    obtain ⟨z, path', pcZ, holdZ, r15, same⟩ := nipBack body' holdV at_
    exact .code path' (finish z (same ▸ stageV) pcZ holdZ r15)

end BtcLean.Impl.ISA.RV64.CoreEval
