import BtcLean.Impl.ISA.X86.ScriptHashBlock
import BtcLean.Impl.ISA.X86.ScriptHashElement
import BtcLean.Impl.ISA.X86.ScriptHashFill
import BtcLean.Impl.ISA.X86.ScriptHashPush

/-!
  # The place of the redeem script on x86-64

  Checked claims:
  * A script of up to 28 bytes stays in the object on the stack, and a
    longer one gets a block from malloc.
-/

namespace BtcLean.Impl.ISA.X86.ScriptHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig hiding Linked
open BtcLean.Impl.ISA.X86.Interpreter (Linked)
open StackBlock (spots)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m heap : Memory} {fs out out' dst a : Word} {R : VerifyCall}
  {mine : List (Word × Nat)} {j k l n cap cap' : Nat} {rows init : List StackRow}
  {row : StackRow} {u : State} {post : State → Prop}

/-- The block of a script with `l` bytes at `dst`. -/
def heldBlocks (dst : Word) (l : Nat) : List (Word × Nat) := if l ≤ 28 then [] else [(dst, l)]

/-- The size word of the script object. -/
def heldSize (l : Nat) : Word := if l ≤ 28 then word l else word (l + 29)

/-- The variables once the place of the script is known. -/
def placeCells (R : VerifyCall) (dst : Word) (l : Nat) (out : Word) (n cap : Nat) :
    List (Word × Nat × Word) :=
  (24#64, 8, R.sp + 240#64) :: ((if l ≤ 28 then [] else [(240#64, 8, dst)]) ++
    swapCells R out n cap)

/-- The slots of these variables avoid the slots `os`. -/
private theorem swapGap {o : Word × Nat}
    (mem : o ∈ [((16#64 : Word), 16), (240#64, 32), (24#64, 8), (240#64, 16)]) :
    ∀ z ∈ cellSlots (swapCells R out n cap), SlotsApart o z := by
  rw [swap_slots]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl <;> decide

/-- The variables during the request. -/
private abbrev askCells (R : VerifyCall) (top : Word) (l : Nat) (out : Word) (n cap : Nat) :
    List (Word × Nat × Word) :=
  (16#64, 8, top) :: (24#64, 8, word l) :: swapCells R out n cap

/-- They lie above the scratch space. -/
private theorem askAbove {top : Word} : Above (askCells R top l out n cap) := by
  have slots : cellSlots (askCells R top l out n cap) = (16#64, 8) :: (24#64, 8) ::
    cellSlots (swapCells R out n cap) := rfl
  unfold Above
  rw [slots, swap_slots]
  decide

/-- The registers at the start of the byte loop. -/
structure FillStart (fs : Word) (R : VerifyCall) (out top a dst : Word) (l : Nat) (v : State) :
    Prop where
  /-- The registers that never change. -/
  site : RunSite fs R (verifyEntry + 2443) v
  /-- The start of the copy. -/
  copy : v.regs 14 = out
  /-- The end of the stack. -/
  top : v.regs 6 = top
  /-- The start of the script. -/
  first : v.regs 3 = a
  /-- The end of the script. -/
  last : v.regs 13 = a + word l
  /-- The place for the bytes. -/
  target : v.regs 2 = dst
  /-- The size word. -/
  size : v.regs 0 = heldSize l
  /-- A short script stays in the object. -/
  short : l ≤ 28 → dst = R.sp + 240#64

/-- The place for the top element is chosen. -/
theorem placeScript (fixed : VerifyFixed p H lib S base start fs R)
    (h : VerifyStage H S base start R mine (k + 1) u.mem (swapCells R out n cap) out' cap'
      (init ++ [row]) out cap rows [])
    (site : RunSite fs R (verifyEntry + 2304) u) (r14 : u.regs 14 = out)
    (r6 : u.regs 6 = out' + word (24 * init.length) + 24#64)
    (next : ∀ v dst, FillStart fs R out (out' + word (24 * init.length) + 24#64) row.ptr dst
        row.bytes.length v →
      VerifyStage H S base start R mine k v.mem (placeCells R dst row.bytes.length out n cap)
        out' cap' (init ++ [row]) out cap rows (heldBlocks dst row.bytes.length) →
      Served p lib post v) : Served p lib post u := by
  have room := fixed.frame.room fixed.ses (by decide)
  obtain ⟨read, first, last, small, -, -⟩ := h.element fixed (i := init.length) (by simp)
  simp only [List.getElem_concat_length] at first last small
  generalize top_eq : out' + word (24 * init.length) + 24#64 = top at *
  have below : out' + word (24 * init.length) = top + 18446744073709551592#64 := by
    rw [← top_eq, BitVec.add_assoc]
    exact (BitVec.add_zero _).symm
  rw [below] at read first last
  rw [BitVec.add_assoc, show (18446744073709551592#64 : Word) + 8#64 = 18446744073709551600#64
    by decide] at last
  obtain ⟨pc, r, f, m, fsU⟩ := u
  obtain ⟨⟨pcE, tls, df, r4, r5, r15⟩, r12⟩ := site
  dsimp only at *
  subst pcE tls
  obtain ⟨-, t, path, heap, keep, rest⟩ := redeemLoad (f := f) (fs := fsU)
    (fixed.linked.work fixed.ses h.work) room r4 r5 r6 small read first last
  refine .code path ?_
  have dfT := path.direction.trans df
  have base_ := h.cells.changes keep (spots_apart (List.forall_mem_cons.mpr
    ⟨swapGap (by decide), List.forall_mem_singleton.mpr (swapGap (by decide))⟩))
  by_cases short : row.bytes.length ≤ 28
  · rw [ite_eq_left short] at rest
    obtain ⟨pcT, tlsT, ⟨⟨t4, t5, t15⟩, t12, t14, t6, t3, t13⟩, t0, same⟩ := rest
    subst same
    have h1 := h.changes fixed keep (by decide) (by decide) base_
    obtain ⟨pcU, g, f', m', fs'⟩ := t
    dsimp only at *
    subst pcT tlsT
    obtain ⟨-, w, path2, pcW, tlsW, w2, regs, same⟩ := redeemInline (f := f') (fs := fs')
      (fixed.linked.work fixed.ses h1.work) room (t5.trans r5)
    have h2 := h1.put fixed 24#64 8 (fun m a => StackReads.eight ..) (w := R.sp + 240#64)
      (by decide) (by decide) (swapGap (by decide))
    rw [← same] at h2
    refine .code path2 (next w (R.sp + 240#64) ?_ ?_)
    · have all (j : Nat) (one : j ≠ 1) (two : j ≠ 2) := regs j one two
      exact ⟨⟨⟨pcW, tlsW, path2.direction.trans dfT, (all 4 (by decide) (by decide)).trans
        (t4.trans r4), (all 5 (by decide) (by decide)).trans (t5.trans r5),
        (all 15 (by decide) (by decide)).trans (t15.trans r15)⟩,
        lowByte_eq ((all 12 (by decide) (by decide)).trans t12) r12⟩,
        (all 14 (by decide) (by decide)).trans (t14.trans r14),
        (all 6 (by decide) (by decide)).trans t6, (all 3 (by decide) (by decide)).trans t3,
        (all 13 (by decide) (by decide)).trans t13, w2,
        ((all 0 (by decide) (by decide)).trans t0).trans (ite_eq_left short).symm,
        fun _ => rfl⟩
    · rw [placeCells, heldBlocks, ite_eq_left short, ite_eq_left short]
      exact h2.fewer
  · rw [ite_eq_right short] at rest
    obtain ⟨call, t7, c16, c24⟩ := rest
    have h1 := h.changes (news := askCells R top row.bytes.length out n cap) fixed keep (by decide)
      (by decide) (List.forall_mem_cons.mpr ⟨c16, List.forall_mem_cons.mpr ⟨c24, base_⟩⟩)
    have h2 := h1.link fixed askAbove call
    refine h2.request fixed askAbove call dfT (by decide) t7 (by omega)
      (le_trans small (by decide)) fun v back some h3 => ?_
    obtain ⟨pcV, r4V, keptV, tlsV, dfV⟩ := back
    rw [calleeSaved_all] at keptV
    obtain ⟨v3, v5, v12, v13, v14, v15⟩ := keptV
    obtain ⟨pcU, g, f', m', fs'⟩ := v
    dsimp only at *
    subst pcV tlsV
    obtain ⟨-, w, path2, pcW, tlsW, ⟨w4, w5, w15⟩, w12, w14, w6, w3, w13, w2, w0, keep2, cells⟩ :=
      redeemGranted (f := f') (fs := fs') (fixed.linked.work fixed.ses h3.work) room
        (v5.trans r5) some (h3.cells _ List.mem_cons_self)
        (h3.cells _ (List.mem_cons_of_mem _ List.mem_cons_self)) small
    have rest := (show Cells m' R.sp (swapCells R out n cap) from fun z mem =>
      h3.cells z (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ mem))).changes keep2
        (spots_apart (List.forall_mem_cons.mpr
          ⟨swapGap (by decide), List.forall_mem_singleton.mpr (swapGap (by decide))⟩))
    refine .code path2 (next w (g 0) ?_ ?_)
    · exact ⟨⟨⟨pcW, tlsW, path2.direction.trans dfV, w4.trans r4V, w5.trans (v5.trans r5),
        w15.trans (v15.trans r15)⟩, lowByte_eq (w12.trans v12) r12⟩, w14.trans (v14.trans r14), w6,
        w3.trans v3, w13.trans v13, w2, w0.trans (ite_eq_right short).symm,
        fun le => absurd le short⟩
    · rw [placeCells, heldBlocks, ite_eq_right short, ite_eq_right short]
      exact h3.changes fixed keep2 (by decide) (by decide)
        (List.forall_mem_cons.mpr ⟨cells _ List.mem_cons_self, List.forall_mem_cons.mpr
          ⟨cells _ (List.mem_cons_of_mem _ List.mem_cons_self), rest⟩⟩)

end BtcLean.Impl.ISA.X86.ScriptHash
