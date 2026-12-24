import BtcLean.Impl.ISA.RV64.ExecuteSigningAnyone
import BtcLean.Impl.ISA.RV64.ExecuteSigningAnyoneStore
import BtcLean.Impl.ISA.RV64.ExecuteSigningEdit
import BtcLean.Impl.ISA.RV64.ExecuteSigningMode
import BtcLean.Impl.ISA.RV64.ExecuteSigningSelect
import BtcLean.Impl.ISA.RV64.LegacyRows

/-!
  # All edits of the transaction copy in RV64 calcSignatureHash

  After the script loop the hash type selects the edits of the outputs and
  the sequences, and whether only the signed input stays in the copy.

  Checked claims:
  * For every one-byte hash type the run reaches the allocation of the
    result with the records and header words of that hash type.
  * Outside the records it changes only the slice headers of the copy.
-/

namespace BtcLean.Impl.ISA.RV64.Legacy

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend (rowAt pass)
open BtcLean.Script.Sighash

variable {p : Permissions} {c : Copy} {m heap : Memory} {i : Nat} {ptr len cap g : Word}
  {method : UInt8} {s t : State}

/-- The frame words that select and feed the edits. -/
structure Header (c : Copy) (method : UInt8) (m : Memory) : Prop where
  /-- The input table. -/
  ins : readLE m (c.sp + 80) 8 = c.ins
  /-- The number of inputs. -/
  numIn : readLE m (c.sp + 88) 8 = word c.numIn
  /-- The capacity of the input table. -/
  capIn : readLE m (c.sp + 96) 8 = word c.numIn
  /-- The output table. -/
  outs : readLE m (c.sp + 104) 8 = c.outs
  /-- The number of outputs. -/
  numOut : readLE m (c.sp + 112) 8 = word c.numOut
  /-- The capacity of the output table. -/
  capOut : readLE m (c.sp + 120) 8 = word c.numOut
  /-- The base type of the hash type. -/
  mode : readLE m (c.sp + 52) 4 = method.toBitVec.zeroExtend 64 &&& 31
  /-- The hash type. -/
  kind : readLE m (c.sp + 272) 4 = method.toBitVec.zeroExtend 64

/-- The ranges that the edits write: the two slice headers of the copy and the
records. -/
def Copy.edits (c : Copy) : List (Word × Nat) := (c.sp + 80, 24) :: (c.sp + 112, 8) :: c.rows

/-- The number of outputs that the hash type keeps. -/
def keptOutputs (c : Copy) (i : Nat) (method : UInt8) : Nat :=
  if isNone method.toUInt32 then 0 else if isSingle method.toUInt32 then i + 1 else c.numOut

/-- The copy after all edits, at the allocation of the result. -/
structure Signed (c : Copy) (m : Memory) (i : Nat) (ptr len g : Word) (method : UInt8)
    (t : State) : Prop where
  /-- Execution is at the allocation. -/
  pc : t.pc = btcdRV64CalcSignatureHashBase + 460
  /-- The stack pointer. -/
  stack : t.regs 2 = c.sp
  /-- The goroutine. -/
  thread : t.regs 27 = g
  /-- Only the headers and the records changed. -/
  writes : Changes c.edits m t.mem
  /-- The records of this hash type. -/
  rows : Rows c m i ptr len (isSingle method.toUInt32 && !isNone method.toUInt32)
    (isNone method.toUInt32 || isSingle method.toUInt32) t.mem
  /-- The first input pointer that the copy keeps. -/
  ins : readLE t.mem (c.sp + 80) 8 =
    if anyoneCanPay method.toUInt32 then c.ins + word (8 * i) else c.ins
  /-- The number of inputs that the copy keeps. -/
  numIn : readLE t.mem (c.sp + 88) 8 =
    if anyoneCanPay method.toUInt32 then 1 else word c.numIn
  /-- The number of outputs that the copy keeps. -/
  numOut : readLE t.mem (c.sp + 112) 8 = word (keptOutputs c i method)

/-- The mode word is two exactly for SIGHASH_NONE. -/
theorem mode_none (method : UInt8) :
    method.toBitVec.zeroExtend 64 &&& 31 = (2 : Word) ↔ isNone method.toUInt32 = true := by
  simp only [isNone, baseType, beq_iff_eq, ← UInt32.toBitVec_inj, UInt32.toBitVec_and,
    UInt8.toBitVec_toUInt32]
  bv_decide

/-- The mode word is three exactly for SIGHASH_SINGLE. -/
theorem mode_single (method : UInt8) :
    method.toBitVec.zeroExtend 64 &&& 31 = (3 : Word) ↔ isSingle method.toUInt32 = true :=
  eq_comm.trans (signingSingle method)

/-- The two base types exclude each other. -/
theorem none_single (method : UInt8) (none : isNone method.toUInt32 = true) :
    isSingle method.toUInt32 = false := by
  simp only [isNone, isSingle, beq_iff_eq, beq_eq_false_iff_ne] at none ⊢
  rw [none]
  decide

/-- The records after the outputs and sequences are edited, at the test of
ANYONECANPAY. -/
private structure Staged (c : Copy) (m : Memory) (i : Nat) (ptr len g : Word) (method : UInt8)
    (t : State) : Prop where
  pc : t.pc = btcdRV64CalcSignatureHashBase + 414
  stack : t.regs 2 = c.sp
  thread : t.regs 27 = g
  index : t.regs 9 = word i
  writes : Changes ((c.sp + 112, 8) :: c.rows) m t.mem
  rows : Rows c m i ptr len (isSingle method.toUInt32 && !isNone method.toUInt32)
    (isNone method.toUInt32 || isSingle method.toUInt32) t.mem
  numOut : readLE t.mem (c.sp + 112) 8 = word (keptOutputs c i method)

private theorem count_frame (v : Word) : Scan.Framed heap (storeLE 8 heap (c.sp + 112) v)
    c.sp 296 := Scan.Framed.write (by decide) fun _ _ _ => rfl

private theorem count_write (v : Word) :
    Changes ((c.sp + 112, 8) :: c.rows) heap (storeLE 8 heap (c.sp + 112) v) :=
  .store (off := 0) (List.mem_cons_self) (by decide) (BitVec.add_zero _).symm _ _

private theorem from_rows (h : Changes c.rows m heap) :
    Changes ((c.sp + 112, 8) :: c.rows) m heap := h.mono fun _ => List.mem_cons_of_mem _

/-- The mode test and the edits of the outputs and sequences. -/
private theorem staged (at_ : Place p c) (fixed : Fixed c m) (head : Header c method m)
    (inside : i < c.numIn) (regular : ¬(isSingle method.toUInt32 ∧ c.numOut ≤ i))
    (pc : s.pc = btcdRV64CalcSignatureHashBase + 360) (stack : s.regs 2 = c.sp)
    (thread : s.regs 27 = g) (index : s.regs 9 = word i) (writes : Changes c.rows m s.mem)
    (rows : Rows c m i ptr len false false s.mem) :
    CheckedArrives p s (Staged c m i ptr len g method) := by
  have few := at_.inputs
  have some := at_.outputs
  have live := fixed.after at_ (Copy.writes_rows writes)
  have slot (off n : Nat) (fits : off + n ≤ 296) := at_.word writes off n fits
  obtain ⟨a, choose, apc, asp, _, a9, a27, amem⟩ := signingMode (r := s.regs) live.code at_.text
    at_.read at_.aligned stack ((slot 52 4 (by decide)).trans head.mode)
  rw [← pc] at choose
  by_cases none : isNone method.toUInt32 = true
  · have other := none_single method none
    rw [ite_eq_left ((mode_none method).mpr none)] at apc
    obtain ⟨b, cut, bpc, bsp, b5, b6, b9, b27, bmem⟩ := signingNoOutputs (r := a.regs)
      (m := a.mem) (by rw [amem]; exact live.code) at_.text (at_.codeAway _ List.mem_cons_self)
      at_.write at_.read at_.aligned asp
    rw [← apc] at cut
    rw [amem] at b5 bmem
    have quiet : Changes ((c.sp + 112, 8) :: c.rows) m b.mem := by
      rw [bmem]
      exact (from_rows writes).trans (count_write _)
    have again : Fixed c b.mem := live.after at_ (by
      rw [bmem]; exact Copy.writes_frame (count_frame _))
    have staged_rows : Rows c m i ptr len false false b.mem := rows.frame at_ (by
      rw [bmem]; exact Changes.framed (count_frame _) (List.mem_singleton_self _))
    have ins : readLE b.mem (c.sp + 80) 8 = c.ins := by
      rw [bmem, DisjointRead.read_field _ _ _ _ _ _ _ (by decide)]
      exact (slot 80 8 (by decide)).trans head.ins
    have numIn : readLE b.mem (c.sp + 88) 8 = word c.numIn := by
      rw [bmem, DisjointRead.read_field _ _ _ _ _ _ _ (by decide)]
      exact (slot 88 8 (by decide)).trans head.numIn
    obtain ⟨t, clear, tpc, tsp, t27, t9, tmem⟩ := SequencesAt.run (s := b) (m := b.mem)
      (none := true) (i := i) (g := g) ⟨bpc, bsp, b27.trans (a27.trans thread),
        b5.trans ((slot 88 8 (by decide)).trans head.numIn), b6, b9.trans (a9.trans index), rfl⟩
      at_ again (by omega) ins numIn
    have last : Changes c.rows b.mem t.mem := by
      rw [tmem]
      exact Copy.writes_in (sequenceEdit_local.array at_.fitsIn le_rfl)
    refine ⟨t, (choose.trans cut).trans clear, tpc, tsp, t27, t9,
      quiet.trans (from_rows last), ?_, ?_⟩
    · rw [none, other, tmem]
      exact staged_rows.sequences at_
    rw [show readLE t.mem (c.sp + 112) 8 = readLE b.mem (c.sp + 112) 8 from
      at_.word last 112 8 (by decide), bmem, Scan.read_eight, keptOutputs, ite_eq_left none]
    rfl
  rw [ite_eq_right (mt (mode_none method).mp none)] at apc
  have none' : isNone method.toUInt32 = false := by simpa using none
  by_cases single : isSingle method.toUInt32 = true
  · have below : i < c.numOut := Nat.lt_of_not_ge fun h => regular ⟨single, h⟩
    rw [ite_eq_left ((mode_single method).mpr single)] at apc
    have capOut := (slot 120 8 (by decide)).trans head.capOut
    obtain ⟨b, cut, bpc, bsp, b5, _, b9, b27, bmem⟩ := signingOneOutput (r := a.regs)
      (m := a.mem) (by rw [amem]; exact live.code) at_.text (at_.codeAway _ List.mem_cons_self)
      at_.write at_.read at_.aligned asp (by
        rw [a9, index, word_next, amem, show readLE s.mem (c.sp + 120) 8 = _ from capOut,
          word_small (by omega), word_small (by omega)]
        exact below)
    rw [← apc] at cut
    rw [a9, index, word_next, amem] at bmem
    have again : Fixed c b.mem := live.after at_ (by
      rw [bmem]; exact Copy.writes_frame (count_frame _))
    have staged_rows : Rows c m i ptr len false false b.mem := rows.frame at_ (by
      rw [bmem]; exact Changes.framed (count_frame _) (List.mem_singleton_self _))
    have ins : readLE b.mem (c.sp + 80) 8 = c.ins := by
      rw [bmem, DisjointRead.read_field _ _ _ _ _ _ _ (by decide)]
      exact (slot 80 8 (by decide)).trans head.ins
    have numIn : readLE b.mem (c.sp + 88) 8 = word c.numIn := by
      rw [bmem, DisjointRead.read_field _ _ _ _ _ _ _ (by decide)]
      exact (slot 88 8 (by decide)).trans head.numIn
    have outs : readLE b.mem (c.sp + 104) 8 = c.outs := by
      rw [bmem, DisjointRead.read_field _ _ _ _ _ _ _ (by decide)]
      exact (slot 104 8 (by decide)).trans head.outs
    have count : readLE b.mem (c.sp + 112) 8 = word (i + 1) := by
      rw [bmem]; exact Scan.read_eight _ _ _
    obtain ⟨d, blank, dpc, dsp, d27, d9, d5, d6, dmem⟩ := BlanksAt.run (s := b) (m := b.mem)
      (i := i) (g := g) ⟨bpc, bsp, b27.trans (a27.trans thread), b5, b9.trans (a9.trans index),
        rfl⟩ at_ again below outs count
    have blanked : Changes c.rows b.mem d.mem := by
      rw [dmem]
      exact Copy.writes_out (blankEdit_local.array at_.fitsOut below.le)
    have blank_rows : Rows c m i ptr len true false d.mem := by
      rw [dmem]
      exact staged_rows.blanks at_ below.le
    have ready := again.after at_ (Copy.writes_rows blanked)
    obtain ⟨t, clear, tpc, tsp, t27, t9, tmem⟩ := SequencesAt.run (s := d) (m := d.mem)
      (none := false) (i := i) (g := g) ⟨dpc, dsp, d27, d5.trans numIn, d6, d9, rfl⟩
      at_ ready (by omega) ((at_.word blanked 80 8 (by decide)).trans ins)
      ((at_.word blanked 88 8 (by decide)).trans numIn)
    have last : Changes c.rows d.mem t.mem := by
      rw [tmem]
      exact Copy.writes_in (sequenceEdit_local.array at_.fitsIn le_rfl)
    have quiet : Changes ((c.sp + 112, 8) :: c.rows) m b.mem := by
      rw [bmem]
      exact (from_rows writes).trans (count_write _)
    refine ⟨t, ((choose.trans cut).trans blank).trans clear, tpc, tsp, t27, t9,
      quiet.trans (from_rows (blanked.trans last)), ?_, ?_⟩
    · rw [none', single, tmem]
      exact blank_rows.sequences at_
    rw [show readLE t.mem (c.sp + 112) 8 = readLE b.mem (c.sp + 112) 8 from
      at_.word (blanked.trans last) 112 8 (by decide), count, keptOutputs, ite_eq_right none,
      ite_eq_left single]
  rw [ite_eq_right (mt (mode_single method).mp single)] at apc
  have single' : isSingle method.toUInt32 = false := by simpa using single
  refine ⟨a, choose, apc, asp, a27.trans thread, a9.trans index,
    by rw [amem]; exact from_rows writes,
    by rw [none', single', amem]; exact rows, ?_⟩
  rw [amem, show readLE s.mem (c.sp + 112) 8 = readLE m (c.sp + 112) 8 from slot 112 8 (by decide),
    head.numOut, keptOutputs, ite_eq_right none, ite_eq_right single]

private theorem edits_of (h : Changes ((c.sp + 112, 8) :: c.rows) m heap) :
    Changes c.edits m heap := h.mono fun _ => List.mem_cons_of_mem _

/-- The edits stay in the frame and the records. -/
theorem edits_writes (h : Changes c.edits m heap) : Changes c.writes m heap := by
  intro x off
  refine h x fun r mem => ?_
  have stack := off (c.sp, 296) List.mem_cons_self
  have bound := c.sp.isLt
  have place := x.isLt
  simp only [Copy.edits, List.mem_cons] at mem
  rcases mem with rfl | rfl | mem
  · simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.reduceToNat] at stack ⊢
    omega
  · simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.reduceToNat] at stack ⊢
    omega
  exact off r (List.mem_cons_of_mem _ mem)

/-- Each table word outside the output count survives the first two edits. -/
private theorem Staged.word (at_ : Place p c) (h : Staged c m i ptr len g method t) (off n : Nat)
    (fits : off + n ≤ 112 ∨ 120 ≤ off ∧ off + n ≤ 296) :
    readLE t.mem (c.sp + BitVec.ofNat 64 off) n = readLE m (c.sp + BitVec.ofNat 64 off) n := by
  refine h.writes.read fun r mem => ?_
  rcases List.mem_cons.mp mem with rfl | mem
  · refine DisjointRead.atOffsets _ fun k => ?_
    have := k.isLt
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.reduceToNat]
    omega
  exact at_.frame.field off n (by omega) r mem

/-- After the script loop the routine reaches the allocation of the result
with the copy that the hash type signs. -/
theorem edits_run (at_ : Place p c) (fixed : Fixed c m) (head : Header c method m)
    (inside : i < c.numIn) (regular : ¬(isSingle method.toUInt32 ∧ c.numOut ≤ i))
    (start : ScriptsAt c m i ptr len cap g 0 s) :
    CheckedArrives p s (Signed c m i ptr len g method) := by
  have few := at_.inputs
  have edits := scriptEdit_local (c := c) (i := i) (ptr := ptr) (len := len) (cap := cap)
  obtain ⟨a, scripts, apc, asp, a27, a9, amem⟩ :=
    start.run at_ fixed (by omega) head.ins head.numIn
  obtain ⟨b, stage, h⟩ := staged at_ fixed head inside regular apc asp a27 a9
    (by rw [amem]; exact Copy.writes_in (edits.array at_.fitsIn le_rfl))
    (by rw [amem]; exact Rows.scripts at_)
  have live := fixed.after at_ (edits_writes (edits_of h.writes))
  obtain ⟨d, test, dpc, dsp, _, d9, d27, dmem⟩ := signingAnyone (r := b.regs) live.code at_.text
    h.stack at_.read at_.aligned ((h.word at_ 272 4 (by decide)).trans head.kind)
  rw [← h.pc] at test
  have ins := (h.word at_ 80 8 (by decide)).trans head.ins
  have numIn := (h.word at_ 88 8 (by decide)).trans head.numIn
  have capIn := (h.word at_ 96 8 (by decide)).trans head.capIn
  by_cases one : anyoneCanPay method.toUInt32 = true
  · rw [ite_eq_left one] at dpc
    have next : (word i + 1).toNat = i + 1 := by rw [word_next, word_small (by omega)]
    obtain ⟨e, bounds, epc, esp, e6, e9, e27, emem⟩ := signingAnyoneBounds (r := d.regs)
      (m := d.mem) (by rw [dmem]; exact live.code) at_.text dsp at_.read at_.aligned
      (by rw [d9, h.index, dmem, show readLE b.mem (c.sp + 96) 8 = _ from capIn, next,
            word_small (by omega)]
          exact inside)
      (by rw [d9, h.index, next, word_small (by omega)]; exact Nat.lt_succ_self i)
    rw [← dpc] at bounds
    obtain ⟨t, cut, tpc, tsp, t9, t27, tmem⟩ := signingAnyoneStore (r := e.regs)
      (m := e.mem) (by rw [emem, dmem]; exact live.code) at_.text esp at_.read at_.aligned
      at_.write (at_.codeAway _ List.mem_cons_self)
    rw [← epc] at cut
    rw [emem, dmem, e9, d9, h.index, word_slot,
      show readLE b.mem (c.sp + 80) 8 = _ from ins] at tmem
    have frame : Scan.Framed b.mem t.mem (c.sp + 80) 24 := by rw [tmem]; exact signingOne_frame
    refine ⟨t, (((scripts.trans stage).trans test).trans bounds).trans cut, tpc, tsp, ?_, ?_, ?_,
      ?_, ?_, ?_⟩
    · exact t27.trans (e27.trans (d27.trans h.thread))
    · exact (edits_of h.writes).trans (Changes.framed frame List.mem_cons_self)
    · refine h.rows.frame at_ fun x off => Changes.framed frame (List.mem_singleton_self _) x ?_
      intro r mem
      obtain rfl := List.mem_singleton.mp mem
      have stack := off _ (List.mem_singleton_self _)
      have bound := c.sp.isLt
      have place := x.isLt
      simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.reduceToNat] at stack ⊢
      omega
    · rw [ite_eq_left one, tmem, signingOne, DisjointRead.read_field _ _ _ _ _ _ _ (by decide),
        DisjointRead.read_field _ _ _ _ _ _ _ (by decide)]
      exact Scan.read_eight _ _ _
    · rw [ite_eq_left one, tmem, signingOne, DisjointRead.read_field _ _ _ _ _ _ _ (by decide)]
      exact Scan.read_eight _ _ _
    rw [tmem, signingOne, DisjointRead.read_field _ _ _ _ _ _ _ (by decide),
      DisjointRead.read_field _ _ _ _ _ _ _ (by decide),
      DisjointRead.read_field _ _ _ _ _ _ _ (by decide)]
    exact h.numOut
  rw [ite_eq_right one] at dpc
  exact ⟨d, (scripts.trans stage).trans test, dpc, dsp, d27.trans h.thread,
    by rw [dmem]; exact edits_of h.writes, by rw [dmem]; exact h.rows,
    by rw [dmem, ite_eq_right one]; exact ins, by rw [dmem, ite_eq_right one]; exact numIn,
    by rw [dmem]; exact h.numOut⟩

end BtcLean.Impl.ISA.RV64.Legacy
