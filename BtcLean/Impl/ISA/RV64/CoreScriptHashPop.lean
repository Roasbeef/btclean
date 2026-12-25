import BtcLean.Impl.ISA.RV64.CoreScriptHashHeld
import BtcLean.Impl.ISA.RV64.CoreScriptHashThirdCode

/-!
  # The stack without the redeem script on RV64

  Checked claims:
  * The top element leaves the stack and its block is released.
  * The script object still holds the redeem script.
-/

namespace BtcLean.Impl.ISA.RV64.CoreScriptHash

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend hiding Linked
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m : Memory} {out out' dst x y z : Word} {R : VerifyCall}
  {mine temp : List (Word × Nat)} {k cap cap' : Nat} {rows init : List StackRow}
  {row : StackRow} {code : List UInt8} {vals : List (Word × Nat × Word)} {u : State}
  {post : State → Prop}

/-- With a new end the last element is no longer on the stack. Its block
becomes a temporary one. -/
theorem VerifyStage.drop
    (h : VerifyStage H S base start R mine k m vals out cap (init ++ [row]) out' cap' rows temp)
    (fixed : VerifyFixed p H lib S base start R)
    (away : ∀ z ∈ cellSlots vals, SlotsApart (64#64, 8) z) :
    VerifyStage H S base start R mine k
      (storeLE 8 m (R.sp + 64#64) (out + word (24 * init.length))) vals out cap init out' cap'
      rows (row.blocks ++ temp) := by
  generalize heap_eq : storeLE 8 m (R.sp + 64#64) (out + word (24 * init.length)) = heap
  have keep : Changes (spots R.sp [(64#64, 8)]) m heap := heap_eq ▸ storeLE_changes
  have inside : ∀ r ∈ spots R.sp [((64#64 : Word), 8)], Part r S := fun r mem =>
    (R.slots (by decide) r mem).trans fixed.frame.inside
  have keeps : H.Keeps (spots R.sp [(64#64, 8)]) m heap :=
    .changes keep fun r mem => h.work.owned ⟨S, List.mem_cons_self, inside r mem⟩
  have order : (verifyBlocks out cap (init ++ [row]) out' cap' rows temp).Perm
      (verifyBlocks out cap init out' cap' rows (row.blocks ++ temp)) := by
    simp only [verifyBlocks, stackBlocks, rowBlocks_snoc, List.append_assoc]
    refine List.Perm.append_left _ (List.Perm.append_left _ ?_)
    refine (List.perm_append_comm_assoc ..).trans (List.Perm.append_left _ ?_)
    exact List.perm_append_comm_assoc ..
  have state := (h.state.changes (rs := []) (os := [(64#64, 8)]) fixed keep (by simp)
    (by decide) (h.cells.changes keep (spots_apart (List.forall_mem_singleton.mpr away)))).perm
      order
  have slot (o : Word) (fit : (o + 68496#64).toNat + 24 ≤ 69216) : H.Owned m (R.sp + o) 24 :=
    h.work.owned (r := (R.sp + o, 24)) ⟨S, List.mem_cons_self, fixed.slot o 24 fit⟩
  have first (b : Word × Nat) (mem : b ∈ stackBlocks out cap (init ++ [row])) :
      b ∈ verifyBlocks out cap (init ++ [row]) out' cap' rows temp := List.mem_append_left _ mem
  have second (b : Word × Nat) (mem : b ∈ stackBlocks out' cap' rows) :
      b ∈ verifyBlocks out cap (init ++ [row]) out' cap' rows temp :=
    List.mem_append_right _ (List.mem_append_left _ mem)
  obtain ⟨b0, b1, b2⟩ := h.stackBounds
  have kept := h.stack.kept keeps (fun b mem => h.state.owned (first b mem))
    (fun r mem => h.stack.apartFront fun b mem' => h.away (inside r mem) b (first b mem'))
    fun r mem b mem' => h.away (inside r mem) b (first b (List.mem_append_right _ mem'))
  refine ⟨state.cells, h.stack.drop ?_ ?_ ?_ fun i lt => ?_,
    h.copy.keeps keeps (slot 80#64 (by decide)) (fun b mem => h.state.owned (second b mem))
      (List.forall_mem_singleton.mpr (show SlotsApart (64#64, 8) (80#64, 24) by decide).spots)
      fun r mem b mem' => h.away (inside r mem) b (second b mem'), h.even, h.copyEven,
    fun r mem => h.short r (List.mem_append_left _ mem), h.copyShort, state.work, state.trail⟩
  · rw [← heap_eq]
    stack_reads
    exact b0
  · rw [← heap_eq]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    exact X86.StackReads.eight ..
  · rw [← heap_eq]
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at b2 ⊢
    stack_reads
    exact b2
  · have := kept i (by rw [List.length_append]; omega)
    rwa [List.getElem_append_left lt] at this

/-- The slots that the removal changes. -/
private abbrev popSlots : List (Word × Nat) := [(64#64, 8), (18446744073709547520#64, 4096)]

/-- The top element is removed. -/
theorem popElement (fixed : VerifyFixed p H lib S base start R)
    (h : VerifyStage H S base start R mine k u.mem (heldCells R dst code.length) out' cap'
      (init ++ [row]) out cap rows (heldBlocks dst code.length))
    (held : HeldScript u.mem R dst code) (site : VerifySite (R.tried x y z) (verifyEntry + 1366) u)
    (r13 : u.regs 13 = out' + word (24 * (init ++ [row]).length))
    (next : ∀ v, VerifySite (R.tried x y z) (verifyEntry + 1392) v →
      VerifyStage H S base start R mine k v.mem (heldCells R dst code.length) out' cap' init
        out cap rows (heldBlocks dst code.length) →
      HeldScript v.mem R dst code → Served p lib post v) : Served p lib post u := by
  have room := fixed.frame.room fixed.ses
  have at_ : init.length < (init ++ [row]).length := by simp
  obtain ⟨read, first, -⟩ := h.element fixed at_
  have elem := h.stack.rows init.length at_
  simp only [List.getElem_concat_length] at first elem
  have stop := elem.stop
  have below := lastHeader out' init row
  have even : (out' + word (24 * init.length)).toNat % 8 = 0 := by
    have := h.even
    have := h.stack.fits
    have := h.stack.small
    rw [List.length_append, List.length_singleton] at *
    rw [BitVec.toNat_add, X86.Counts.value (by omega)]
    omega
  have header : Apart (R.sp + 64#64, 8) (out' + word (24 * init.length), 24) := by
    obtain ⟨b, mem, part⟩ := h.stack.header (lt_of_lt_of_le at_ h.stack.fits)
    exact (h.away (fixed.slot 64#64 8 (by decide)) b
      (List.mem_append_left _ (List.mem_append_left _ mem))).mono_right part
  have h1 := h.drop fixed fun z mem =>
    (show ∀ z ∈ heldSlots, SlotsApart (64#64, 8) z by decide) z (heldSlots_all z mem)
  have slotsAway : ∀ r ∈ spots R.sp popSlots, Apart r (dst, code.length) := fun r mem => by
    refine h.heldAway held.short ((R.slots (by decide) r mem).trans fixed.frame.inside) ?_
    exact spots_apart (zs := [(152#64, 28)]) (by decide) r mem _ (List.mem_singleton_self _)
  have keep1 : H.Keeps (row.blocks ++ spots R.sp popSlots) u.mem
      (storeLE 8 u.mem (R.sp + 64#64) (out' + word (24 * init.length))) := by
    refine .parts (rs := [(R.sp + 64#64, 8)]) (.changes storeLE_changes
      (List.forall_mem_singleton.mpr (h.work.owned (r := (R.sp + 64#64, 8))
        ⟨S, List.mem_cons_self, fixed.slot 64#64 8 (by decide)⟩)))
      (List.forall_mem_singleton.mpr ⟨_, List.mem_append_right _ List.mem_cons_self, .refl⟩)
  have gap : ∀ r ∈ row.blocks ++ spots R.sp popSlots, Apart r (dst, code.length) := by
    intro r mem
    rcases List.mem_append.mp mem with mem | mem
    · exact h.heldApart fixed held.short (List.mem_append_left _ (row_block (by simp) mem))
    · exact slotsAway r mem
  have last : Part (out' + word (24 * init.length) + 16#64, 8)
      (out' + word (24 * init.length), 24) := 
    Part.at_ (s := (out' + word (24 * init.length), 24)) 16#64 8 (by change 16 + 8 ≤ 24; decide)
  have away := (header.mono_right last).reads
  rw [← below] at read first even stop h1 keep1 away
  rw [BitVec.add_assoc, show (18446744073709551592#64 : Word) + 16#64 = 18446744073709551608#64
    by decide] at stop away
  generalize top_eq : out' + word (24 * (init ++ [row]).length) = top at *
  obtain ⟨pcU, r, m⟩ := u
  obtain rfl : pcU = verifyEntry + 1366 := site.pc
  have hold := site.regs
  dsimp only at *
  obtain ⟨t, path, regs, same, rest⟩ := popTop (fixed.linked.work fixed.ses h.work) room hold r13
    read even first stop away
  refine .code path ?_
  rw [← same] at h1 keep1
  have null := elem.null
  have size := elem.small
  by_cases none : row.ptr = 0
  · rw [ite_eq_left none] at rest
    have empty : row.blocks = [] := by simp [StackRow.blocks, scriptBlocks, null.mpr none]
    rw [empty] at h1
    exact next t ⟨rest, regs⟩ h1 (held.after h fixed keep1 gap)
  · rw [ite_eq_right none] at rest
    obtain ⟨pc, link, r10, r11⟩ := rest
    have one : row.blocks = [(row.ptr, row.cap)] := blocks_some (mt null.mp none)
    rw [one] at h1
    refine h1.destroy fixed heldAbove ⟨pc, rfl, link, (triedRegs regs).1, fun _ _ => rfl⟩
      (by decide) r10 (r11.trans (X86.Counts.span ..)) (by omega) fun v back keep h3 => ?_
    have keep3 : H.Keeps (row.blocks ++ spots R.sp popSlots) t.mem v.mem := by
      rw [one]
      refine keep.mono (List.forall_mem_append.mpr ⟨fun r mem => List.mem_append_left _ mem,
        List.forall_mem_singleton.mpr (List.mem_append_right _ ?_)⟩)
      exact List.mem_cons_of_mem _ List.mem_cons_self
    exact next v ⟨back.pc, backRegs regs back (by
      simp [VerifyCall.tried, VerifyCall.held, VerifyCall.live, CoreSha.saved])⟩ h3
      (held.after h fixed (keep1.trans keep3) gap)

end BtcLean.Impl.ISA.RV64.CoreScriptHash
