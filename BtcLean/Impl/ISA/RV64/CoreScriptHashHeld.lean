import BtcLean.Impl.ISA.RV64.CoreScriptHashFillCode
import BtcLean.Impl.ISA.RV64.CoreScriptHashPlace

/-!
  # The redeem script in its place on RV64

  Checked claims:
  * The object holds the bytes of the top element.
  * Steps that miss the object and its block keep the script.
-/

namespace BtcLean.Impl.ISA.RV64.CoreScriptHash

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend hiding Linked
open CoreEval (Regs)
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m heap : Memory} {out out' dst a x y z : Word} {R : VerifyCall}
  {mine rs : List (Word × Nat)} {k l cap cap' : Nat} {rows rows' init : List StackRow}
  {row : StackRow} {code : List UInt8} {vals : List (Word × Nat × Word)} {u : State}
  {post : State → Prop}

/-- The variables once the script is in its place. -/
def heldCells (R : VerifyCall) (dst : Word) (l : Nat) : List (Word × Nat × Word) :=
  (180#64, 4, heldSize l) :: placeCells R dst l

/-- The redeem script at `dst`. -/
structure HeldScript (m : Memory) (R : VerifyCall) (dst : Word) (code : List UInt8) : Prop where
  /-- The bytes. -/
  bytes : ShaReply.argument m dst (word code.length) = code
  /-- It was an element of the stack. -/
  small : code.length ≤ 520
  /-- A short script is in the object itself. -/
  short : code.length ≤ 28 → dst = R.sp + 152#64

/-- The script lies in the frame or is a block. -/
theorem heldPlace (short : l ≤ 28 → dst = R.sp + 152#64) :
    Part (dst, l) (R.sp + 152#64, 28) ∨ (dst, l) ∈ heldBlocks dst l := by
  by_cases le : l ≤ 28
  · rw [short le]
    exact .inl (.head le)
  · exact .inr (by simp [heldBlocks, le])

/-- The place of the script belongs to the function. -/
theorem heldInside
    (fixed : VerifyFixed p H lib S base start R) (short : l ≤ 28 → dst = R.sp + 152#64) :
    ∃ q ∈ S :: (verifyBlocks out cap rows out' cap' rows' (heldBlocks dst l) ++ mine),
      Part (dst, l) q := by
  rcases heldPlace short with part | mem
  · exact ⟨S, List.mem_cons_self, part.trans (fixed.slot 152#64 28 (by decide))⟩
  · exact ⟨_, List.mem_cons_of_mem _ (by simp [verifyBlocks, mem]), .refl⟩

/-- A range on the stack that misses the object misses the script. -/
theorem VerifyStage.heldAway
    (h : VerifyStage H S base start R mine k m vals out cap rows out' cap' rows'
      (heldBlocks dst l)) (short : l ≤ 28 → dst = R.sp + 152#64) {r : Word × Nat}
    (part : Part r S) (gap : Apart r (R.sp + 152#64, 28)) : Apart r (dst, l) := by
  rcases heldPlace short with inner | mem
  · exact gap.mono_right inner
  · exact h.away part _ (by simp [verifyBlocks, mem])

/-- The two stacks miss the script. -/
theorem VerifyStage.heldApart
    (h : VerifyStage H S base start R mine k m vals out cap rows out' cap' rows'
      (heldBlocks dst l))
    (fixed : VerifyFixed p H lib S base start R) (short : l ≤ 28 → dst = R.sp + 152#64)
    {b : Word × Nat} (mem : b ∈ stackBlocks out cap rows ++ stackBlocks out' cap' rows') :
    Apart b (dst, l) := by
  rcases heldPlace short with inner | own
  · have := h.away (fixed.slot 152#64 28 (by decide)) b (by
      simp only [verifyBlocks, List.mem_append] at mem ⊢
      tauto)
    exact (this.mono inner).symm
  · have pairs := (List.pairwise_append.mp h.work.apart).1
    rw [verifyBlocks, ← List.append_assoc] at pairs
    exact (List.pairwise_append.mp pairs).2.2 b mem _ own

/-- The script survives steps that miss it. -/
theorem HeldScript.after (held : HeldScript m R dst code)
    (h : VerifyStage H S base start R mine k m vals out cap rows out' cap' rows'
      (heldBlocks dst code.length))
    (fixed : VerifyFixed p H lib S base start R) (keep : H.Keeps rs m heap)
    (gap : ∀ r ∈ rs, Apart r (dst, code.length)) : HeldScript heap R dst code := by
  have value : (word code.length).toNat = code.length :=
    X86.Counts.value (by have := held.small; omega)
  refine ⟨(keep.argument ?_ ?_).trans held.bytes, held.small, held.short⟩
  · rw [value]
    exact h.work.owned (r := (dst, code.length)) (heldInside fixed held.short)
  · rw [value]
    exact Clear.apart (r := (dst, code.length)) gap

/-- Stores to other slots keep the script. -/
theorem HeldScript.slots (held : HeldScript m R dst code)
    (h : VerifyStage H S base start R mine k m vals out cap rows out' cap' rows'
      (heldBlocks dst code.length))
    (fixed : VerifyFixed p H lib S base start R) {os : List (Word × Nat)}
    (keep : Changes (spots R.sp os) m heap)
    (fit : ∀ o ∈ os, (o.1 + 68496#64).toNat + o.2 ≤ 69216)
    (gap : ∀ o ∈ os, ∀ z ∈ [((152#64 : Word), 28)], SlotsApart o z) :
    HeldScript heap R dst code := by
  have inside (r : Word × Nat) (mem : r ∈ spots R.sp os) : Part r S :=
    (R.slots fit r mem).trans fixed.frame.inside
  exact held.after h fixed (.changes keep fun r mem => h.work.owned ⟨S, List.mem_cons_self,
    inside r mem⟩) fun r mem => h.heldAway held.short (inside r mem)
      (spots_apart gap r mem _ (List.mem_singleton_self _))

/-- The size word is a 32-bit number. -/
theorem heldSize_low (small : l ≤ 520) :
    ((heldSize l).truncate 32).zeroExtend 64 = heldSize l := by
  unfold heldSize
  split <;> exact X86.Counts.low (by omega)

/-- The slots of these variables. -/
theorem held_slots : cellSlots (heldCells R dst l) = (180#64, 4) ::
    ((if l ≤ 28 then [] else [(152#64, 8)]) ++ cellSlots (testCells R)) := by
  unfold heldCells placeCells
  split <;> rfl

/-- The variables miss the bytes in the object. -/
private theorem heldGap : ∀ z ∈ cellSlots (heldCells R dst l),
    SlotsApart (152#64, 28) z ∨ z = (152#64, 8) ∧ ¬l ≤ 28 := by
  have base_ : ∀ z ∈ cellSlots (testCells R), SlotsApart (152#64, 28) z := by
    rw [test_slots]
    decide
  rw [held_slots]
  refine List.forall_mem_cons.mpr ⟨.inl (by decide), fun z mem => ?_⟩
  rcases List.mem_append.mp mem with mem | mem
  · split at mem
    · exact absurd mem (List.not_mem_nil)
    · next long => exact .inr ⟨List.mem_singleton.mp mem, long⟩
  · exact .inl (base_ z mem)

/-- The object is a script object with the bytes of the redeem script. -/
theorem VerifyStage.heldAt
    (h : VerifyStage H S base start R mine k m vals out cap
      rows out' cap' rows' (heldBlocks dst code.length))
    (cells : ∀ v ∈ heldCells R dst code.length, v ∈ vals)
    (fixed : VerifyFixed p H lib S base start R) (held : HeldScript m R dst code) :
    ScriptAt p m (R.sp + 152#64) dst code := by
  have at28 : R.sp + 152#64 + 28 = R.sp + 180#64 := by
    rw [BitVec.add_assoc]
    rfl
  have size := h.cells _ (cells _ List.mem_cons_self)
  have small := held.small
  refine ⟨?_, (fixed.frame.room fixed.ses).even 152#64 8 (by decide),
    fixed.ses.readable h.work (r := (R.sp + 152#64, 32)) ⟨S, List.mem_cons_self,
    fixed.slot 152#64 32 (by decide)⟩, fixed.ses.readable h.work
    (r := (dst, code.length)) (heldInside fixed held.short), held.bytes, by omega⟩
  unfold Core.Storage
  rw [at28]
  by_cases le : code.length ≤ 28
  · exact .inl ⟨size.trans (ite_eq_left le), le, (held.short le).symm⟩
  · exact .inr ⟨size.trans (ite_eq_right le), h.cells (152#64, 8, dst) (cells _ (by
      simp [heldCells, placeCells, le]))⟩

/-- All slots that these variables can have. -/
def heldSlots : List (Word × Nat) :=
  [(180#64, 4), (152#64, 8), (16#64, 8), (104#64, 8), (600#64, 8),
    (616#64, 8), (624#64, 8), (632#64, 8), (640#64, 8), (648#64, 8), (656#64, 8), (664#64, 8),
    (672#64, 8), (680#64, 8), (688#64, 8), (696#64, 8), (704#64, 8), (712#64, 8)]

/-- The variables have no others. -/
theorem heldSlots_all : ∀ z ∈ cellSlots (heldCells R dst l), z ∈ heldSlots := by
  rw [held_slots, test_slots]
  split
  · rw [List.nil_append]
    decide
  · decide

/-- The variables lie above the scratch space. -/
theorem heldAbove : Above (heldCells R dst l) := by
  have all : ∀ z ∈ heldSlots, SlotsApart (18446744073709547520#64, 4096) z ∧
      (z.1 + 68496#64).toNat + z.2 ≤ 69216 := by decide
  exact fun z mem => all z (heldSlots_all z mem)

/-- Changes to the bytes of the script keep the two stacks and the variables. -/
theorem VerifyStage.fill
    (h : VerifyStage H S base start R mine k m (heldCells R dst l) out cap rows out'
      cap' rows' (heldBlocks dst l))
    (fixed : VerifyFixed p H lib S base start R) (short : l ≤ 28 → dst = R.sp + 152#64)
    (keep : Changes [(dst, l)] m heap) :
    VerifyStage H S base start R mine k heap (heldCells R dst l) out cap rows out'
      cap' rows' (heldBlocks dst l) := by
  by_cases le : l ≤ 28
  · obtain rfl := short le
    have wide : Changes (spots R.sp [(152#64, 28)]) m heap := keep.parts
      (List.forall_mem_singleton.mpr ⟨_, List.mem_singleton_self _, .head le⟩)
    exact h.changes fixed wide (by decide) (by decide) (h.cells.changes wide (spots_apart
      (List.forall_mem_singleton.mpr fun z mem =>
        (heldGap z mem).resolve_right fun bad => bad.2 le)))
  · have own : ∀ r ∈ [(dst, l)], ∃ b ∈ heldBlocks dst l, Part r b :=
      List.forall_mem_singleton.mpr ⟨_, by simp [heldBlocks, le], .refl⟩
    have own' : ∀ r ∈ [(dst, l)], ∃ b ∈ verifyBlocks out cap rows out' cap' rows'
        (heldBlocks dst l), Part r b :=
      List.forall_mem_singleton.mpr ⟨_, by simp [verifyBlocks, heldBlocks, le], .refl⟩
    have keep' : Changes ([(dst, l)] ++ spots R.sp []) m heap := by simpa [spots] using keep
    have keeps : H.Keeps ([(dst, l)] ++ spots R.sp []) m heap :=
      .changes keep' (by
        simpa [spots] using h.work.owned (r := (dst, l)) (heldInside fixed short))
    have cells := h.state.kept fixed keeps own' (by simp) fun o mem => (heldAbove o mem).2
    exact h.resume fixed keeps own (by simp) (by simp) (h.state.changes fixed keep' own' (by simp)
      cells)

/-- The size word has a slot of its own. -/
private theorem sizeFree : ∀ z ∈ cellSlots (placeCells R dst l), SlotsApart (180#64, 4) z := by
  have slots : cellSlots (placeCells R dst l) =
      (if l ≤ 28 then [] else [(152#64, 8)]) ++ cellSlots (testCells R) := by
    unfold placeCells
    split <;> rfl
  rw [slots, test_slots]
  split
  · rw [List.nil_append]
    decide
  · decide

/-- The size word and the bytes are stored. -/
theorem holdScript (fixed : VerifyFixed p H lib S base start R)
    (h : VerifyStage H S base start R mine k u.mem (placeCells R dst row.bytes.length) out'
      cap' (init ++ [row]) out cap rows (heldBlocks dst row.bytes.length))
    (site : VerifySite (R.filling x y z (out' + word (24 * (init ++ [row]).length))
        row.ptr dst row.bytes.length) (verifyEntry + 1334) u)
    (short : row.bytes.length ≤ 28 → dst = R.sp + 152#64)
    (next : ∀ v, VerifySite (R.tried x y z) (verifyEntry + 1366) v →
      v.regs 13 = out' + word (24 * (init ++ [row]).length) →
      VerifyStage H S base start R mine k v.mem (heldCells R dst row.bytes.length) out'
        cap' (init ++ [row]) out cap rows (heldBlocks dst row.bytes.length) →
      HeldScript v.mem R dst row.bytes → Served p lib post v) : Served p lib post u := by
  have room := fixed.frame.room fixed.ses
  obtain ⟨-, -, -, small, read, bytes⟩ := h.element fixed (i := init.length) (by simp)
  have elem := h.stack.rows init.length (by simp)
  simp only [List.getElem_concat_length] at small read bytes elem
  have from_ (some : row.bytes ≠ []) : ∃ b ∈ stackBlocks out' cap' (init ++ [row]),
      Part (row.ptr, row.bytes.length) b := by
    obtain ⟨b, mem, part⟩ := elem.inside some
    exact ⟨b, row_block (by simp) mem, part⟩
  have bounds := h.stackBounds
  have fits := h.stack.fits
  have few := h.stack.small
  have positive : 0 < (init ++ [row]).length := by simp
  obtain ⟨pcU, r, m⟩ := u
  obtain rfl : pcU = verifyEntry + 1334 := site.pc
  have hold := site.regs
  dsimp only at *
  have apart : Apart (dst, row.bytes.length) (row.ptr, row.bytes.length) := by
    by_cases none : row.bytes = []
    · rw [none]
      exact fun x hit => absurd hit (Nat.not_lt_zero _)
    · obtain ⟨b, mem, part⟩ := from_ none
      exact ((h.heldApart fixed short (List.mem_append_left _ mem)).mono part).symm
  have write : Span p.writable dst row.bytes.length :=
    fixed.ses.writable h.work (r := (dst, row.bytes.length)) (heldInside fixed short)
  have away : Apart (dst, row.bytes.length) (R.sp + 56#64, 16) :=
    (h.heldAway short (fixed.slot 56#64 16 (by decide)) (show SlotsApart (56#64, 16) (152#64, 28)
      by decide).spots).symm
  obtain ⟨t, path, pc, regs, end_, copied⟩ := fillScript (fixed.linked.work fixed.ses h.work) room
    hold small bounds.1 bounds.2.1 (beq_eq_false_iff_ne.mp (X86.Counts.differ out'
      (n := 24 * (init ++ [row]).length) (by omega) (by omega))) read write apart.reads away
  have h1 := h.put fixed 180#64 4 (w' := heldSize row.bytes.length)
    (fun m a => (X86.StackReads.four ..).trans (heldSize_low small)) (by decide) (by decide)
    sizeFree
  have h2 := VerifyStage.fill h1 fixed short copied.changes
  refine .code path (next t ⟨pc, regs⟩ end_ h2 ⟨(copied.argument (by omega)).trans ?_, small,
    short⟩)
  refine Eq.trans (slice_congr (by omega) fun i lt => ?_) bytes
  have gap : Apart (R.sp + 180#64, 4) (row.ptr, row.bytes.length) := by
    obtain ⟨b, mem, part⟩ := from_ (List.ne_nil_of_length_pos (by omega))
    exact (h.away (fixed.slot 180#64 4 (by decide)) b (List.mem_append_left _ mem)).mono_right part
  exact storeLE_changes _ (outside_iff.mpr (List.forall_mem_singleton.mpr fun hit =>
    gap _ hit (hits_offset lt)))

end BtcLean.Impl.ISA.RV64.CoreScriptHash
