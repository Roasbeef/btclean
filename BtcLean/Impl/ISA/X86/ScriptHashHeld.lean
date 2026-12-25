import BtcLean.Impl.ISA.X86.ScriptHashPlace

/-!
  # The redeem script in its place on x86-64

  Checked claims:
  * The object holds the bytes of the top element.
  * Steps that miss the object and its block keep the script.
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
  {base start m heap : Memory} {fs out out' out'' top dst a : Word} {R : VerifyCall}
  {mine rs : List (Word × Nat)} {k l n cap cap' cap'' : Nat} {rows rows' : List StackRow}
  {code : List UInt8} {vals : List (Word × Nat × Word)} {u : State} {post : State → Prop}

/-- The variables once the script is in its place. -/
def heldCells (R : VerifyCall) (dst : Word) (l : Nat) (out : Word) (n cap : Nat) :
    List (Word × Nat × Word) :=
  (268#64, 4, heldSize l) :: placeCells R dst l out n cap

/-- The redeem script at `dst`. -/
structure HeldScript (m : Memory) (R : VerifyCall) (dst : Word) (code : List UInt8) : Prop where
  /-- The bytes. -/
  bytes : ShaReply.argument m dst (word code.length) = code
  /-- It was an element of the stack. -/
  small : code.length ≤ 520
  /-- A short script is in the object itself. -/
  short : code.length ≤ 28 → dst = R.sp + 240#64

/-- The script lies in the frame or is a block. -/
theorem heldPlace (short : l ≤ 28 → dst = R.sp + 240#64) :
    Part (dst, l) (R.sp + 240#64, 28) ∨ (dst, l) ∈ heldBlocks dst l := by
  by_cases le : l ≤ 28
  · rw [short le]
    exact .inl (.head le)
  · exact .inr (by simp [heldBlocks, le])

/-- The place of the script belongs to the function. -/
theorem heldInside
    (fixed : VerifyFixed p H lib S base start fs R) (short : l ≤ 28 → dst = R.sp + 240#64) :
    ∃ q ∈ S :: (verifyBlocks out cap rows out' cap' rows' (heldBlocks dst l) ++ mine),
      Part (dst, l) q := by
  rcases heldPlace short with part | mem
  · exact ⟨S, List.mem_cons_self, part.trans (fixed.slot 240#64 28 (by decide))⟩
  · exact ⟨_, List.mem_cons_of_mem _ (by simp [verifyBlocks, mem]), .refl⟩

/-- A range on the stack that misses the object misses the script. -/
theorem VerifyStage.heldAway
    (h : VerifyStage H S base start R mine k m vals out cap rows out' cap' rows'
      (heldBlocks dst l)) (short : l ≤ 28 → dst = R.sp + 240#64) {r : Word × Nat}
    (part : Part r S) (gap : Apart r (R.sp + 240#64, 28)) : Apart r (dst, l) := by
  rcases heldPlace short with inner | mem
  · exact gap.mono_right inner
  · exact h.away part _ (by simp [verifyBlocks, mem])

/-- The two stacks miss the script. -/
theorem VerifyStage.heldApart
    (h : VerifyStage H S base start R mine k m vals out cap rows out' cap' rows'
      (heldBlocks dst l))
    (fixed : VerifyFixed p H lib S base start fs R) (short : l ≤ 28 → dst = R.sp + 240#64)
    {b : Word × Nat} (mem : b ∈ stackBlocks out cap rows ++ stackBlocks out' cap' rows') :
    Apart b (dst, l) := by
  rcases heldPlace short with inner | own
  · have := h.away (fixed.slot 240#64 28 (by decide)) b (by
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
    (fixed : VerifyFixed p H lib S base start fs R) (keep : H.Keeps rs m heap)
    (gap : ∀ r ∈ rs, Apart r (dst, code.length)) : HeldScript heap R dst code := by
  have value : (word code.length).toNat = code.length :=
    Counts.value (by have := held.small; omega)
  refine ⟨(keep.argument ?_ ?_).trans held.bytes, held.small, held.short⟩
  · rw [value]
    exact h.work.owned (r := (dst, code.length)) (heldInside fixed held.short)
  · rw [value]
    exact Clear.apart (r := (dst, code.length)) gap

/-- The size word is a 32-bit number. -/
theorem heldSize_low (small : l ≤ 520) :
    ((heldSize l).truncate 32).zeroExtend 64 = heldSize l := by
  unfold heldSize
  split <;> exact Counts.low (by omega)

/-- The variables miss the bytes in the object. -/
private theorem heldGap : ∀ z ∈ cellSlots (heldCells R dst l out n cap),
    SlotsApart (240#64, 28) z ∨ z = (240#64, 8) ∧ ¬l ≤ 28 := by
  have slots : cellSlots (heldCells R dst l out n cap) = (268#64, 4) :: (24#64, 8) ::
      (cellSlots (if l ≤ 28 then [] else [(240#64, 8, dst)]) ++
        cellSlots (swapCells R out n cap)) := by
    simp [heldCells, placeCells, cellSlots]
  have base_ : ∀ z ∈ cellSlots (swapCells R out n cap), SlotsApart (240#64, 28) z := by
    rw [swap_slots]
    decide
  rw [slots]
  refine List.forall_mem_cons.mpr ⟨.inl (by decide), List.forall_mem_cons.mpr
    ⟨.inl (by decide), fun z mem => ?_⟩⟩
  rcases List.mem_append.mp mem with mem | mem
  · split at mem
    · exact absurd mem (List.not_mem_nil)
    · next long => exact .inr ⟨List.mem_singleton.mp mem, long⟩
  · exact .inl (base_ z mem)

/-- The object is a script object with the bytes of the redeem script. -/
theorem VerifyStage.heldAt
    (h : VerifyStage H S base start R mine k m (heldCells R dst code.length a n cap'') out cap
      rows out' cap' rows' (heldBlocks dst code.length))
    (fixed : VerifyFixed p H lib S base start fs R) (held : HeldScript m R dst code) :
    ScriptAt p m (R.sp + 240#64) dst code := by
  have at28 : R.sp + 240#64 + 28 = R.sp + 268#64 := by
    rw [BitVec.add_assoc]
    rfl
  have size := h.cells _ List.mem_cons_self
  have small := held.small
  refine ⟨?_, fixed.ses.readable h.work (r := (R.sp + 240#64, 32)) ⟨S, List.mem_cons_self,
    fixed.slot 240#64 32 (by decide)⟩ (by simp), fixed.ses.readable h.work
    (r := (dst, code.length)) (heldInside fixed held.short) (by dsimp only; omega), held.bytes,
    by omega⟩
  unfold Core.Storage
  rw [at28]
  by_cases le : code.length ≤ 28
  · exact .inl ⟨size.trans (ite_eq_left le), le, (held.short le).symm⟩
  · exact .inr ⟨size.trans (ite_eq_right le), h.cells (240#64, 8, dst) (by
      simp [heldCells, placeCells, le])⟩

/-- All slots that these variables can have. -/
def heldSlots : List (Word × Nat) :=
  [(268#64, 4), (24#64, 8), (240#64, 8), (56#64, 8), (40#64, 8), (8#64, 1), (32#64, 4),
    (176#64, 8), (696#64, 8), (712#64, 8), (720#64, 8), (728#64, 8), (736#64, 8), (744#64, 8),
    (752#64, 8), (760#64, 8), (48#64, 8), (64#64, 8), (72#64, 8), (80#64, 8), (88#64, 4)]

/-- The variables have no others. -/
theorem heldSlots_all : ∀ z ∈ cellSlots (heldCells R dst l out n cap), z ∈ heldSlots := by
  have slots : cellSlots (heldCells R dst l out n cap) = (268#64, 4) :: (24#64, 8) ::
      (cellSlots (if l ≤ 28 then [] else [(240#64, 8, dst)]) ++
        cellSlots (swapCells R out n cap)) := by
    simp [heldCells, placeCells, cellSlots]
  rw [slots, swap_slots]
  split
  · dsimp only [cellSlots, List.map_nil, List.nil_append]
    decide
  · rw [show cellSlots [((240#64 : Word), 8, dst)] = [(240#64, 8)] from rfl]
    decide

/-- The variables lie above the scratch space. -/
theorem heldAbove : Above (heldCells R dst l out n cap) := by
  have all : ∀ z ∈ heldSlots, SlotsApart (18446744073709547512#64, 4096) z ∧
      SlotsApart (18446744073709551608#64, 8) z ∧ (z.1 + 68560#64).toNat + z.2 ≤ 69328 := by
    decide
  exact fun z mem => all z (heldSlots_all z mem)

/-- Changes to the bytes of the script keep the two stacks and the variables. -/
theorem VerifyStage.fill
    (h : VerifyStage H S base start R mine k m (heldCells R dst l a n cap'') out cap rows out'
      cap' rows' (heldBlocks dst l))
    (fixed : VerifyFixed p H lib S base start fs R) (short : l ≤ 28 → dst = R.sp + 240#64)
    (keep : Changes [(dst, l)] m heap) :
    VerifyStage H S base start R mine k heap (heldCells R dst l a n cap'') out cap rows out'
      cap' rows' (heldBlocks dst l) := by
  by_cases le : l ≤ 28
  · obtain rfl := short le
    have wide : Changes (spots R.sp [(240#64, 28)]) m heap := keep.parts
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
    have cells := h.state.kept fixed keeps own' (by simp) fun o mem => (heldAbove o mem).2.2
    exact h.resume fixed keeps own (by simp) (by simp) (h.state.changes fixed keep' own' (by simp)
      cells)

/-- The size word has a slot of its own. -/
private theorem sizeFree : ∀ z ∈ cellSlots (placeCells R dst l out n cap),
    SlotsApart (268#64, 4) z := by
  have slots : cellSlots (placeCells R dst l out n cap) = (24#64, 8) ::
      (cellSlots (if l ≤ 28 then [] else [(240#64, 8, dst)]) ++
        cellSlots (swapCells R out n cap)) := by
    simp [placeCells, cellSlots]
  rw [slots, swap_slots]
  split
  · dsimp only [cellSlots, List.map_nil, List.nil_append]
    decide
  · rw [show cellSlots [((240#64 : Word), 8, dst)] = [(240#64, 8)] from rfl]
    decide

/-- The size word and the bytes are stored. -/
theorem holdScript (fixed : VerifyFixed p H lib S base start fs R)
    (h : VerifyStage H S base start R mine k u.mem (placeCells R dst code.length out n cap) out'
      cap' rows' out'' cap'' rows (heldBlocks dst code.length))
    (site : FillStart fs R out top a dst code.length u) (small : code.length ≤ 520)
    (read : UserSpan p.readable a code.length)
    (bytes : ShaReply.argument u.mem a (word code.length) = code)
    (from_ : code ≠ [] → ∃ b ∈ stackBlocks out' cap' rows', Part (a, code.length) b)
    (next : ∀ v, RunSite fs R (verifyEntry + 2492) v → v.regs 14 = out → v.regs 6 = top →
      VerifyStage H S base start R mine k v.mem (heldCells R dst code.length out n cap) out'
        cap' rows' out'' cap'' rows (heldBlocks dst code.length) →
      HeldScript v.mem R dst code → Served p lib post v) : Served p lib post u := by
  have room := fixed.frame.room fixed.ses (by decide)
  obtain ⟨pc, r, f, m, fsU⟩ := u
  obtain ⟨⟨⟨pcE, tls, df, r4, r5, r15⟩, r12⟩, r14, r6, r3, r13, r2, r0, short⟩ := site
  dsimp only at *
  subst pcE tls
  have apart : Apart (dst, code.length) (a, code.length) := by
    by_cases none : code = []
    · subst none
      exact fun x hit => absurd hit (Nat.not_lt_zero _)
    · obtain ⟨b, mem, part⟩ := from_ none
      exact ((h.heldApart fixed short (List.mem_append_left _ mem)).mono part).symm
  have write : UserSpan p.writable dst code.length :=
    fixed.ses.writable h.work (r := (dst, code.length)) (heldInside fixed short)
      (lt_of_le_of_lt small (by decide))
  have away : Apart (dst, code.length) (R.sp + 56#64, 8) :=
    (h.heldAway short (fixed.slot 56#64 8 (by decide)) (show SlotsApart (56#64, 8) (240#64, 28)
      by decide).spots).symm
  obtain ⟨-, t, path, pcT, tlsT, ⟨t4, t5, t15⟩, t12, t14, t6, copied⟩ := fillScript (f := f)
    (fs := fsU) (fixed.linked.work fixed.ses h.work) room r5 r3 r13 small r2 r0
    (h.cells (56#64, 8, out + word (24 * n)) (by simp [placeCells, swapCells])) read write
    apart.reads away
  have h1 := h.put fixed 268#64 4 (w' := heldSize code.length)
    (fun m a => (StackReads.four ..).trans (heldSize_low small)) (by decide) (by decide) sizeFree
  have h2 := VerifyStage.fill h1 fixed short copied.changes
  refine .code path (next t ⟨⟨pcT, tlsT, path.direction.trans df, t4.trans r4, t5.trans r5,
    t15.trans r15⟩, lowByte_eq t12 r12⟩ (t14.trans r14) (t6.trans r6) h2
    ⟨(copied.argument (by omega)).trans ?_, small, short⟩)
  refine Eq.trans (slice_congr (by omega) fun i lt => ?_) bytes
  have gap : Apart (R.sp + 268#64, 4) (a, code.length) := by
    obtain ⟨b, mem, part⟩ := from_ (List.ne_nil_of_length_pos (by omega))
    exact (h.away (fixed.slot 268#64 4 (by decide)) b (List.mem_append_left _ mem)).mono_right part
  exact storeLE_changes _ (outside_iff.mpr (List.forall_mem_singleton.mpr fun hit =>
    gap _ hit (hits_offset lt)))

end BtcLean.Impl.ISA.X86.ScriptHash
