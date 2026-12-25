import BtcLean.Impl.ISA.X86.ScriptHashHeld
import BtcLean.Impl.ISA.X86.ScriptHashPopCode

/-!
  # The stack without the redeem script on x86-64

  Checked claims:
  * The top element leaves the stack and its block is released.
  * The script object still holds the redeem script.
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
  {base start m heap : Memory} {fs a out out' dst : Word} {R : VerifyCall}
  {mine temp : List (Word × Nat)} {k n c cap cap' : Nat} {rows init : List StackRow}
  {row : StackRow} {code : List UInt8} {vals : List (Word × Nat × Word)} {u : State}
  {post : State → Prop}

/-- With a new end the last element is no longer on the stack. Its block
becomes a temporary one. -/
theorem VerifyStage.drop
    (h : VerifyStage H S base start R mine k m vals out cap (init ++ [row]) out' cap' rows temp)
    (fixed : VerifyFixed p H lib S base start fs R)
    (away : ∀ z ∈ cellSlots vals, SlotsApart (120#64, 8) z) :
    VerifyStage H S base start R mine k
      (storeLE 8 m (R.sp + 120#64) (out + word (24 * init.length))) vals out cap init out' cap'
      rows (row.blocks ++ temp) := by
  generalize heap_eq : storeLE 8 m (R.sp + 120#64) (out + word (24 * init.length)) = heap
  have keep : Changes (spots R.sp [(120#64, 8)]) m heap := heap_eq ▸ storeLE_changes
  have inside : ∀ r ∈ spots R.sp [((120#64 : Word), 8)], Part r S := fun r mem =>
    (R.slots (by decide) r mem).trans fixed.frame.inside
  have keeps : H.Keeps (spots R.sp [(120#64, 8)]) m heap :=
    .changes keep fun r mem => h.work.owned ⟨S, List.mem_cons_self, inside r mem⟩
  have order : (verifyBlocks out cap (init ++ [row]) out' cap' rows temp).Perm
      (verifyBlocks out cap init out' cap' rows (row.blocks ++ temp)) := by
    simp only [verifyBlocks, stackBlocks, rowBlocks_snoc, List.append_assoc]
    refine List.Perm.append_left _ (List.Perm.append_left _ ?_)
    refine (List.perm_append_comm_assoc ..).trans (List.Perm.append_left _ ?_)
    exact List.perm_append_comm_assoc ..
  have state := (h.state.changes (rs := []) (os := [(120#64, 8)]) fixed keep (by simp)
    (by decide) (h.cells.changes keep (spots_apart (List.forall_mem_singleton.mpr away)))).perm
      order
  have slot (o : Word) (fit : (o + 68560#64).toNat + 24 ≤ 69328) : H.Owned m (R.sp + o) 24 :=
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
    h.copy.keeps keeps (slot 144#64 (by decide)) (fun b mem => h.state.owned (second b mem))
      (List.forall_mem_singleton.mpr (show SlotsApart (120#64, 8) (144#64, 24) by decide).spots)
      fun r mem b mem' => h.away (inside r mem) b (second b mem'),
    fun r mem => h.short r (List.mem_append_left _ mem), h.copyShort, state.work, state.trail⟩
  · rw [← heap_eq]
    stack_reads
    exact b0
  · rw [← heap_eq]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    exact StackReads.eight ..
  · rw [← heap_eq]
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at b2 ⊢
    stack_reads
    exact b2
  · have := kept i (by rw [List.length_append]; omega)
    rwa [List.getElem_append_left lt] at this

/-- The slots that the removal changes. -/
private abbrev popSlots : List (Word × Nat) :=
  [(120#64, 8), (18446744073709551608#64, 8), (18446744073709547512#64, 4096)]

/-- The top element is removed. -/
theorem popElement (fixed : VerifyFixed p H lib S base start fs R)
    (h : VerifyStage H S base start R mine k u.mem (heldCells R dst code.length a n c) out' cap'
      (init ++ [row]) out cap rows (heldBlocks dst code.length))
    (held : HeldScript u.mem R dst code) (site : RunSite fs R (verifyEntry + 2492) u)
    (r6 : u.regs 6 = out' + word (24 * init.length) + 24#64)
    (next : ∀ v, RunSite fs R (verifyEntry + 2524) v → v.regs 14 = u.regs 14 →
      VerifyStage H S base start R mine k v.mem (heldCells R dst code.length a n c) out' cap' init
        out cap rows (heldBlocks dst code.length) →
      HeldScript v.mem R dst code → Served p lib post v) : Served p lib post u := by
  have room := fixed.frame.room fixed.ses (by decide)
  have at_ : init.length < (init ++ [row]).length := by simp
  obtain ⟨read, first, -⟩ := h.element fixed at_
  have elem := h.stack.rows init.length at_
  simp only [List.getElem_concat_length] at first elem
  have size := elem.small
  have header : Apart (R.sp + 120#64, 8) (out' + word (24 * init.length), 24) := by
    obtain ⟨b, mem, part⟩ := h.stack.header (lt_of_lt_of_le at_ h.stack.fits)
    exact (h.away (fixed.slot 120#64 8 (by decide)) b
      (List.mem_append_left _ (List.mem_append_left _ mem))).mono_right part
  have slotsAway : ∀ r ∈ spots R.sp popSlots, Apart r (dst, code.length) := fun r mem => by
    refine h.heldAway held.short ((R.slots (by decide) r mem).trans fixed.frame.inside) ?_
    exact spots_apart (zs := [(240#64, 28)]) (by decide) r mem _ (List.mem_singleton_self _)
  have h1 := h.drop fixed fun z mem =>
    (show ∀ z ∈ heldSlots, SlotsApart (120#64, 8) z by decide) z (heldSlots_all z mem)
  have keep1 : H.Keeps (row.blocks ++ spots R.sp popSlots) u.mem
      (storeLE 8 u.mem (R.sp + 120#64) (out' + word (24 * init.length))) := by
    refine .parts (rs := [(R.sp + 120#64, 8)]) (.changes storeLE_changes
      (List.forall_mem_singleton.mpr (h.work.owned (r := (R.sp + 120#64, 8))
        ⟨S, List.mem_cons_self, fixed.slot 120#64 8 (by decide)⟩)))
      (List.forall_mem_singleton.mpr ⟨_, List.mem_append_right _ List.mem_cons_self, .refl⟩)
  have gap : ∀ r ∈ row.blocks ++ spots R.sp popSlots, Apart r (dst, code.length) := by
    intro r mem
    rcases List.mem_append.mp mem with mem | mem
    · exact h.heldApart fixed held.short (List.mem_append_left _ (row_block (by simp) mem))
    · exact slotsAway r mem
  obtain ⟨pc, r, f, m, fsU⟩ := u
  obtain ⟨⟨pcE, tls, df, r4, r5, r15⟩, r12⟩ := site
  dsimp only at *
  subst pcE tls
  obtain ⟨-, t, path, rest⟩ := popTop (f := f) (fs := fsU)
    (fixed.linked.work fixed.ses h.work) room r4 r5 r6 read first elem.stop header.reads elem.null
  refine .code path ?_
  have dfT := path.direction.trans df
  by_cases none : row.cap = 0
  · rw [ite_eq_left none] at rest
    obtain ⟨pcT, tlsT, ⟨t4, t5, t15⟩, t12, t14, same⟩ := rest
    have empty : row.blocks = [] := by simp [StackRow.blocks, scriptBlocks, none]
    rw [empty, ← same] at h1
    exact next t ⟨⟨pcT, tlsT, dfT, t4.trans r4, t5.trans r5, t15.trans r15⟩, lowByte_eq t12 r12⟩
      t14 h1
      (held.after h fixed (same ▸ keep1) gap)
  · rw [ite_eq_right none] at rest
    obtain ⟨call, t7, t6⟩ := rest
    have one : row.blocks = [(row.ptr, row.cap)] := blocks_some none
    rw [one] at h1
    have h2 := h1.link fixed heldAbove call
    refine h2.destroy fixed heldAbove call dfT (by decide) t7 t6 (by omega) fun v back keep h3 => ?_
    obtain ⟨pcV, r4V, keptV, tlsV, dfV⟩ := back
    rw [calleeSaved_all] at keptV
    obtain ⟨v3, v5, v12, v13, v14, v15⟩ := keptV
    have keep2 : H.Keeps (row.blocks ++ spots R.sp popSlots) _ t.mem :=
      .parts (.changes (linkChanges call) (List.forall_mem_singleton.mpr (h1.work.owned
        (r := (R.sp + 18446744073709551608#64, 8)) ⟨S, List.mem_cons_self,
          fixed.slot 18446744073709551608#64 8 (by decide)⟩)))
        (List.forall_mem_singleton.mpr ⟨_, List.mem_append_right _ (List.mem_cons_of_mem _
          List.mem_cons_self), .refl⟩)
    have keep3 : H.Keeps (row.blocks ++ spots R.sp popSlots) t.mem v.mem := by
      rw [one]
      refine keep.mono (List.forall_mem_append.mpr ⟨fun r mem => List.mem_append_left _ mem,
        List.forall_mem_singleton.mpr (List.mem_append_right _ ?_)⟩)
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
    exact next v ⟨⟨pcV, tlsV, dfV, r4V, v5.trans r5, v15.trans r15⟩, lowByte_eq v12 r12⟩ v14 h3
      (held.after h fixed ((keep1.trans keep2).trans keep3) gap)

end BtcLean.Impl.ISA.X86.ScriptHash
