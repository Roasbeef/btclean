import BtcLean.Impl.ISA.RV64.CoreEvalNumberLoop

/-!
  # The sign and the header of a script number on RV64

  The last byte of the magnitude decides where the sign goes. Then
  CScriptNum::serialize writes the header of the result.

  Checked claims:
  * The block holds the minimal encoding of the number.
  * Only the header and the storage change.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend
open BtcLean.Script.ScriptNum (magnitudeBytes encode)
open StackBlock (spots)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m m0 heap : Memory} {cell old out d back guard o x : Word} {E : EvalCall}
  {mine temp : List (Word × Nat)} {k n room cap cap' : Nat} {last digits low : List UInt8}
  {rows : List StackRow} {g : Nat → Word} {u : State} {post : State → Prop} {v : Int}
  {top : UInt8}

/-- The encoding from the bytes of the magnitude. -/
theorem encode_bytes (split : magnitudeBytes v.natAbs = low ++ [top]) :
    encode v = if top.toNat < 128 then low ++ [if v < 0 then top + 0x80 else top]
      else low ++ [top] ++ [signByte v] := by
  simp [encode, split, signByte]

/-- What the rest of the function and its caller need. -/
def NumberDone (p : Permissions) (H : Heap (Data p)) (lib : Library) (post : State → Prop)
    (S : Word × Nat) (base start : Memory) (cell : Word) (E : EvalCall) (mine : List (Word × Nat))
    (k n : Nat) (old : Word) (room : Nat) (last : List UInt8) (out : Word) (cap' : Nat)
    (rows : List StackRow) (temp : List (Word × Nat)) (g : Nat → Word) (guard back o : Word)
    (m0 : Memory) (bytes : List UInt8) : Prop :=
  ∀ (t : State) (d : Word) (cap : Nat),
    WriterHeader g E.sp (E.sp + o) cell d bytes.length cap t →
    CallKept E (o, 24) (writerSaved g guard back) m0 t.mem → DigitsAt t.mem d cap bytes →
    Stage H S base start E mine k t.mem n old room last out cap' rows
      (scriptBlocks d cap ++ temp) → Served p lib post t

/-- A step that writes the header of the result. -/
theorem Stage.headerKept {rs : List (Word × Nat)} (fixed : EvalFixed p H lib S base start cell E)
    (h : Stage H S base start E mine k m n old room last out cap' rows temp) (up : InBody (o, 24))
    (b : CallKept E (o, 24) (writerSaved g guard back) m0 m) (keep : H.Keeps rs m heap)
    (each : ∀ r ∈ rs, Apart r S ∨ r = (E.sp + o, 24)) :
    CallKept E (o, 24) (writerSaved g guard back) m0 heap :=
  ⟨h.savedKept fixed b.words keep up (fun v mem => (writerSaved_low _ _ _ v mem).1) fun r mem =>
      (each r mem).imp_right fun eq => .inr ⟨_, eq, .inl rfl⟩,
    b.frame.trans (h.bodyKept fixed keep fun r mem =>
      (each r mem).imp_right fun eq => .inr ⟨_, eq, .inl rfl⟩)⟩

/-- The slot of the result is aligned. -/
theorem result_even (fixed : EvalFixed p H lib S base start cell E) (level : o.toNat % 8 = 0) :
    (E.sp + o).toNat % 8 = 0 :=
  (fixed.frame.room fixed.ses).even o 8 ⟨by decide, level⟩

/-- The header is written when the contents are complete. -/
theorem Stage.numberHeader (numeric : Numeric p H S base)
    (fixed : EvalFixed p H lib S base start cell E) (place : InBody (o, 24))
    (level : o.toNat % 8 = 0) (free : ∀ z ∈ stageSlots, SlotsApart (o, 24) z)
    (h : Stage H S base start E mine k u.mem n old room last out cap' rows
      (scriptBlocks d cap ++ temp))
    (b : CallKept E (o, 24) (writerSaved g guard back) m0 u.mem)
    (written : DigitsAt u.mem d cap digits) (pc : u.pc = coreRV64ScriptNumBase + 252)
    (held : Regs (digitsLive g E.sp (E.sp + o) cell x d digits.length cap) u.regs)
    (done : NumberDone p H lib post S base start cell E mine k n old room last out cap' rows temp g
      guard back o m0 digits) : Served p lib post u := by
  obtain ⟨pcU, r, m⟩ := u
  dsimp only at *
  subst pc
  have fit : ∀ q ∈ [(o, 24)], (q.1 + 65776#64).toNat + q.2 ≤ 67520 :=
    List.forall_mem_singleton.mpr place.fit
  obtain ⟨t, path, header, keep⟩ := numberInstallLast (numeric.writer fixed.ses h.work) held
    (span_part fixed.ses.write (fixed.frame.slot o 24 place.fit) fixed.ses.gap)
    (result_even fixed level)
  have keep' : H.Keeps (spots E.sp [(o, 24)]) m t.mem :=
    .changes keep (fixed.frame.owned h.work fit)
  refine .code path (done t d cap header
    (h.headerKept fixed place b keep' fun r mem => .inr (List.mem_singleton.mp mem))
    ⟨?_, written.fits, written.small, written.null⟩
    (h.changes (os := [(o, 24)]) fixed keep (List.forall_mem_singleton.mpr free) fit))
  exact h.tempData (a := d) (c := cap) (fun b mem => List.mem_append_left _ mem) written.fits
    (by have := written.small; omega) keep' (fun r mem b mem' =>
      ((h.tempAway (List.mem_append_left _ mem')).mono_right
        ((E.slots fit r mem).trans fixed.frame.inside)).symm) written.data

/-- From the last byte of the magnitude to the header. -/
theorem Stage.numberEnd (numeric : Numeric p H S base)
    (fixed : EvalFixed p H lib S base start cell E) (place : InBody (o, 24))
    (level : o.toNat % 8 = 0) (free : ∀ z ∈ stageSlots, SlotsApart (o, 24) z)
    (h : Stage H S base start E mine (k + growths cap) u.mem n old room last out cap' rows
      (scriptBlocks d cap ++ temp))
    (b : CallKept E (o, 24) (writerSaved g guard back) m0 u.mem) (some : v ≠ 0)
    (small : v.natAbs < 2 ^ 32) (written : DigitsAt u.mem d cap (magnitudeBytes v.natAbs))
    (pc : u.pc = coreRV64ScriptNumBase + 232)
    (held : Regs (digitsLive g E.sp (E.sp + o) cell (BitVec.ofInt 64 v) d
      (magnitudeBytes v.natAbs).length cap) u.regs)
    (done : NumberDone p H lib post S base start cell E mine k n old room last out cap' rows temp g
      guard back o m0 (encode v)) : Served p lib post u := by
  have few : (magnitudeBytes v.natAbs).length ≤ 4 :=
    BtcLean.Script.ScriptNum.magnitudeBytes_length_le (by omega)
  obtain ⟨low, top, split, -⟩ :=
    BtcLean.Script.ScriptNum.magnitudeBytes_eq_append (Int.natAbs_ne_zero.mpr some)
  have code := encode_bytes split
  have size : (magnitudeBytes v.natAbs).length = low.length + 1 := by simp [split]
  have writeDst : Span p.writable (E.sp + o) 24 :=
    span_part fixed.ses.write (fixed.frame.slot o 24 place.fit) fixed.ses.gap
  have levelDst := result_even fixed level
  obtain ⟨pcU, r, m⟩ := u
  dsimp only at *
  subst pc
  have fits := written.fits
  rw [size] at held fits
  obtain ⟨space, readable, away⟩ := h.byteSpace fixed (i := low.length) (by omega) written.small
  have final : m (d + word low.length) = top.toBitVec := by
    have := slice_byte (i := low.length) written.data (by omega)
    rw [this]
    simp [split]
  have fit : ∀ q ∈ [(o, 24)], (q.1 + 65776#64).toNat + q.2 ≤ 67520 :=
    List.forall_mem_singleton.mpr place.fit
  have headerAway := (away.mono_right (fixed.frame.slot o 24 place.fit)).symm
  have each : ∀ r ∈ (d + word low.length, 1) :: spots E.sp [(o, 24)], Apart r S ∨
      r = (E.sp + o, 24) :=
    List.forall_mem_cons.mpr ⟨.inl away, fun r mem => .inr (List.mem_singleton.mp mem)⟩
  have prior : ShaReply.argument m d (word low.length) = low := by
    have := written.data
    rw [size, split, slice_append _ _ (by omega)] at this
    exact (List.append_inj this (slice_length _ _ (by omega))).1
  obtain ⟨t, path, pc, held, last', same⟩ := numberLast (numeric.writer fixed.ses h.work) held
    (by omega) small final readable
  obtain ⟨pcT, r, m1⟩ := t
  dsimp only at *
  subst same
  refine .code path ?_
  have linked := numeric.writer fixed.ses h.work
  by_cases high : top.toNat < 128
  · rw [ite_eq_left high] at code pc
    by_cases neg : v < 0
    · rw [ite_eq_left neg] at code pc
      subst pc
      obtain ⟨w, path, header, keep, byte⟩ := numberNegate linked held (by omega) last' high
        writeDst levelDst space headerAway
      rw [Nat.add_sub_cancel] at keep byte
      obtain ⟨stage, keep', same⟩ := h.putByte (os := [(o, 24)]) fixed (by omega) written.small
        keep (List.forall_mem_singleton.mpr free) fit
      refine .code path (done w d cap ?_ (h.headerKept fixed place b keep' each) ?_ stage.fewer)
      · rw [code]
        simpa using header
      · rw [code]
        refine ⟨?_, by simpa using fits, written.small, written.null⟩
        rw [List.length_append, List.length_singleton]
        exact slice_snoc (by omega) prior (fun i lt => same i (by omega) (by omega)) byte
    · rw [ite_eq_right neg] at code pc
      rw [← split] at code
      rw [code] at done
      exact h.fewer.numberHeader numeric fixed place level free b written pc (size ▸ held) done
  · rw [ite_eq_right high] at code pc
    rw [← split] at code
    subst pc
    rw [← size] at held fits
    have longer : (magnitudeBytes v.natAbs ++ [signByte v]).length =
        (magnitudeBytes v.natAbs).length + 1 := by simp
    by_cases more : (magnitudeBytes v.natAbs).length < cap
    · -- the sign byte has room
      obtain ⟨space, -, away⟩ := h.byteSpace fixed more written.small
      obtain ⟨w, path, header, keep, byte⟩ := numberSign linked held more written.small small
        writeDst levelDst space (away.mono_right (fixed.frame.slot o 24 place.fit)).symm
      obtain ⟨stage, keep', same⟩ := h.putByte (os := [(o, 24)]) fixed more written.small
        keep (List.forall_mem_singleton.mpr free) fit
      refine .code path (done w d cap ?_ (h.headerKept fixed place b keep'
        (List.forall_mem_cons.mpr ⟨.inl away, fun r mem => .inr (List.mem_singleton.mp mem)⟩)) ?_
        stage.fewer)
      · rw [code, longer]
        exact header
      · rw [code]
        refine ⟨?_, by rw [longer]; exact more, written.small, written.null⟩
        rw [longer]
        exact slice_snoc (by omega) written.data (fun i lt => same i (by omega) (by omega)) byte
    -- the block is full
    obtain rfl : cap = (magnitudeBytes v.natAbs).length := by omega
    obtain ⟨w, path, q, call, count, same, after⟩ := numberSignGrow linked held (by omega) few small
    have grownSmall : grown (magnitudeBytes v.natAbs).length ≤ 8 ∧
        (magnitudeBytes v.natAbs).length < grown (magnitudeBytes v.natAbs).length := by
      unfold grown
      omega
    obtain ⟨j, needs⟩ := growths_grown few
    rw [needs, show k + (growths (grown (magnitudeBytes v.natAbs).length) + 1 + j) =
      k + 1 + (growths (grown (magnitudeBytes v.natAbs).length) + j) by omega, ← same] at h
    refine .code path (h.fewer.growByte numeric fixed place (same ▸ b) (same ▸ written.data) rfl
      few call (by decide) count after fun new t ready nonnull b data stage => ?_)
    obtain ⟨pc, x, held⟩ := ready
    refine stage.numberHeader (digits := encode v) (x := x) numeric fixed place level free b
      ⟨?_, ?_, grownSmall.1, ?_⟩ pc ?_ done
    · rw [code, longer]
      exact data
    · rw [code, longer]
      exact grownSmall.2
    · exact ⟨fun none => by omega, fun none => absurd none nonnull⟩
    · rw [code, longer]
      exact held

end BtcLean.Impl.ISA.RV64.CoreEval
