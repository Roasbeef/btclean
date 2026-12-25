import BtcLean.Impl.ISA.X86.InterpreterNumberLoop

/-!
  # The end of a script number on x86-64

  The sign goes into the last byte of the magnitude or into a byte of its
  own. Then the function writes the header of the result.

  Checked claims:
  * The result is the minimal encoding of the number.
  * The header describes its block, and the state of EvalScript is kept.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig
open BtcLean.Script.ScriptNum (magnitudeBytes encode)
open StackBlock (spots)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m m0 heap : Memory} {fs old out d back o : Word} {E : EvalCall}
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
    (S : Word × Nat) (base start : Memory) (fs : Word) (E : EvalCall) (mine : List (Word × Nat))
    (k n : Nat) (old : Word) (room : Nat) (last : List UInt8) (out : Word) (cap' : Nat)
    (rows : List StackRow) (temp : List (Word × Nat)) (g : Nat → Word) (back o : Word)
    (m0 : Memory) (bytes : List UInt8) : Prop :=
  ∀ (t : State) (d : Word) (cap : Nat), NumberHeader fs E.sp (E.sp + o) d bytes.length cap t →
    t.directionFlag = false → CallKept E (o, 24) (moveSaved g E.guard back) m0 t.mem →
    Written t.mem d cap bytes →
    Stage H S base start E mine k t.mem n old room last out cap' rows
      (scriptBlocks d cap ++ temp) → Served p lib post t

/-- A step that writes the header of the result. -/
private theorem Stage.headerKept {rs : List (Word × Nat)} {vals : List (Word × Word)}
    (fixed : EvalFixed p H lib S base start fs E)
    (h : Stage H S base start E mine k m n old room last out cap' rows temp) (up : Upper (o, 24))
    (b : CallKept E (o, 24) vals m0 m) (keep : H.Keeps rs m heap)
    (words : ∀ v ∈ vals, Lower (v.1, 8) ∧ (v.1 + 65760#64).toNat + 8 ≤ 67616)
    (each : ∀ r ∈ rs, Apart r S ∨ r = (E.sp + o, 24)) : CallKept E (o, 24) vals m0 heap :=
  ⟨h.savedKept fixed b.words keep up words fun r mem =>
      (each r mem).imp_right fun eq => .inr ⟨_, eq, .inl rfl⟩,
    b.frame.trans (h.upperKept fixed keep fun r mem =>
      (each r mem).imp_right fun eq => .inr ⟨_, eq, .inl rfl⟩)⟩

/-- The slots of the sign byte. -/
theorem sign_scratch (g : Nat → Word) (guard : Word) :
    Scratch signSlots (moveSaved g guard back) := by
  refine ⟨by decide, by decide, by decide, ?_, ?_⟩ <;>
    simp only [moveSaved, List.forall_mem_cons]
  · refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      List.forall_mem_nil _⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, List.forall_mem_nil _⟩ <;> decide

/-- The header is written when the contents are complete. -/
theorem Stage.numberHeader (numeric : Numeric p H S base)
    (fixed : EvalFixed p H lib S base start fs E) (place : Upper (o, 24))
    (free : ∀ z ∈ stageSlots, SlotsApart (o, 24) z)
    (h : Stage H S base start E mine k u.mem n old room last out cap' rows
      (scriptBlocks d cap ++ temp))
    (b : CallKept E (o, 24) (moveSaved g E.guard back) m0 u.mem)
    (written : Written u.mem d cap digits) (pc : u.pc = coreAMD64ScriptNumBase + 340)
    (tls : u.fsBase = fs) (held : Digits E.sp (E.sp + o) d digits.length cap u.regs)
    (df : u.directionFlag = false)
    (done : NumberDone p H lib post S base start fs E mine k n old room last out cap' rows temp g
      back o m0 digits) : Served p lib post u := by
  obtain ⟨pcU, r, f, m, fsU⟩ := u
  dsimp only at *
  subst pc tls
  have fit : ∀ q ∈ [(o, 24)], (q.1 + 65760#64).toNat + q.2 ≤ 67616 :=
    List.forall_mem_singleton.mpr place.fit
  obtain ⟨-, t, path, header, keep⟩ := numberInstallLast (f := f) (fs := fsU)
    (numeric.writer fixed h) held
    (span_part fixed.ses.write (fixed.frame.slot o 24 place.fit) (by decide : 24 < 2 ^ 47))
  have keep' : H.Keeps (spots E.sp [(o, 24)]) m t.mem :=
    .changes keep (fixed.frame.owned h.work fit)
  exact .code path (done t d cap header (path.direction.trans df)
    (h.headerKept fixed place b keep' (sign_scratch g E.guard).words fun r mem =>
      .inr (List.mem_singleton.mp mem)) (written.slots fixed h keep' fit)
    (h.changes (os := [(o, 24)]) fixed keep (List.forall_mem_singleton.mpr free) fit))

/-- From the last byte of the magnitude to the header. -/
theorem Stage.numberEnd (numeric : Numeric p H S base)
    (fixed : EvalFixed p H lib S base start fs E) (place : Upper (o, 24))
    (free : ∀ z ∈ stageSlots, SlotsApart (o, 24) z)
    (h : Stage H S base start E mine (k + growths cap) u.mem n old room last out cap' rows
      (scriptBlocks d cap ++ temp))
    (b : CallKept E (o, 24) (loopWords g E.guard back v) m0 u.mem) (some : v ≠ 0)
    (small : v.natAbs < 2 ^ 32) (written : Written u.mem d cap (magnitudeBytes v.natAbs))
    (pc : u.pc = coreAMD64ScriptNumBase + 320) (tls : u.fsBase = fs)
    (held : Digits E.sp (E.sp + o) d (magnitudeBytes v.natAbs).length cap u.regs)
    (df : u.directionFlag = false)
    (done : NumberDone p H lib post S base start fs E mine k n old room last out cap' rows temp g
      back o m0 (encode v)) : Served p lib post u := by
  have room' := fixed.frame.room fixed.ses (by decide)
  have few : (magnitudeBytes v.natAbs).length ≤ 4 :=
    BtcLean.Script.ScriptNum.magnitudeBytes_length_le (by omega)
  obtain ⟨low, top, split, -⟩ :=
    BtcLean.Script.ScriptNum.magnitudeBytes_eq_append (Int.natAbs_ne_zero.mpr some)
  have code := encode_bytes split
  have size : (magnitudeBytes v.natAbs).length = low.length + 1 := by simp [split]
  have value := b.words _ (List.mem_cons_self)
  have saved : CallKept E (o, 24) (moveSaved g E.guard back) m0 u.mem :=
    ⟨fun v mem => b.words v (List.mem_cons_of_mem _ mem), b.frame⟩
  have writeDst : UserSpan p.writable (E.sp + o) 24 :=
    span_part fixed.ses.write (fixed.frame.slot o 24 place.fit) (by decide : 24 < 2 ^ 47)
  obtain ⟨pcU, r, f, m, fsU⟩ := u
  dsimp only at *
  subst pc tls
  have fits := written.fits
  rw [size] at held fits
  obtain ⟨space, readable, away⟩ := h.byteSpace fixed (i := low.length) (by omega) written.small
  have final : m (d + word low.length) = top.toBitVec := by
    have := slice_byte (i := low.length) written.data (by omega)
    rw [this]
    simp [split]
  have fit : ∀ q ∈ [(o, 24)], (q.1 + 65760#64).toNat + q.2 ≤ 67616 :=
    List.forall_mem_singleton.mpr place.fit
  have headerAway := (away.mono_right (fixed.frame.slot o 24 place.fit)).symm
  have swap : ∀ r ∈ [(E.sp + o, 24), (d + word low.length, 1)],
      r ∈ (d + word low.length, 1) :: spots E.sp [(o, 24)] := by simp [spots]
  have each : ∀ r ∈ (d + word low.length, 1) :: spots E.sp [(o, 24)], Apart r S ∨
      r = (E.sp + o, 24) :=
    List.forall_mem_cons.mpr ⟨.inl away, fun r mem => .inr (List.mem_singleton.mp mem)⟩
  have prior : ShaReply.argument m d (word low.length) = low := by
    have := written.data
    rw [size, split, slice_append _ _ (by omega)] at this
    exact (List.append_inj this (slice_length _ _ (by omega))).1
  obtain ⟨-, t, path, pc, tls, held, zero, same⟩ := numberLast (f := f) (fs := fsU)
    (numeric.writer fixed h) room' held (by omega) small value final readable
  obtain ⟨pcT, r, f, m1, fsT⟩ := t
  dsimp only at *
  subst tls same
  refine .code path ?_
  have df1 := path.direction.trans df
  by_cases high : top.toNat < 128
  · rw [ite_eq_left high] at code pc
    by_cases neg : v < 0
    · rw [ite_eq_left neg] at code pc
      subst pc
      obtain ⟨-, w, path, header, keep, byte⟩ := numberNegate (f := f) (fs := fsT)
        (numeric.writer fixed h) held (by omega) zero high writeDst space headerAway
      rw [Nat.add_sub_cancel] at keep byte
      obtain ⟨stage, keep', same⟩ := h.putByte (os := [(o, 24)]) fixed (by omega) written.small
        (keep.mono swap) (List.forall_mem_singleton.mpr free) fit
      refine .code path (done w d cap ?_ (path.direction.trans df1) (h.headerKept fixed place
        saved keep' (sign_scratch g E.guard).words each) ?_ stage.fewer)
      · rw [code]
        simpa using header
      · rw [code]
        refine ⟨?_, by simpa using fits, written.small, written.null⟩
        rw [List.length_append, List.length_singleton]
        exact slice_snoc (by omega) prior (fun i lt => same i (by omega) (by omega)) byte
    · rw [ite_eq_right neg] at code pc
      rw [← split] at code
      rw [code] at done
      exact h.fewer.numberHeader numeric fixed place free saved written pc rfl (size ▸ held)
        df1 done
  · rw [ite_eq_right high] at code pc
    rw [← split] at code
    subst pc
    rw [← size] at held fits
    have longer : (magnitudeBytes v.natAbs ++ [signByte v]).length =
        (magnitudeBytes v.natAbs).length + 1 := by simp
    by_cases more : (magnitudeBytes v.natAbs).length < cap
    · -- the sign byte has room
      obtain ⟨space, -, away⟩ := h.byteSpace fixed more written.small
      obtain ⟨-, w, path, header, keep, byte⟩ := numberSign (f := f) (fs := fsT)
        (numeric.writer fixed h) room' held more written.small small value writeDst space
        (away.mono_right (fixed.frame.slot o 24 place.fit)).symm
      obtain ⟨stage, keep', same⟩ := h.putByte (os := [(o, 24)]) fixed more written.small
        (keep.mono (by simp [spots])) (List.forall_mem_singleton.mpr free) fit
      refine .code path (done w d cap ?_ (path.direction.trans df1) (h.headerKept fixed place
        saved keep' (sign_scratch g E.guard).words (List.forall_mem_cons.mpr ⟨.inl away,
          fun r mem => .inr (List.mem_singleton.mp mem)⟩)) ?_ stage.fewer)
      · rw [code, longer]
        exact header
      · rw [code]
        refine ⟨?_, by rw [longer]; exact more, written.small, written.null⟩
        rw [longer]
        exact slice_snoc (by omega) written.data (fun i lt => same i (by omega) (by omega)) byte
    -- the block is full
    obtain rfl : cap = (magnitudeBytes v.natAbs).length := by omega
    have scratch := sign_scratch (back := back) g E.guard
    have fitS := fun o mem => (scratch.low o mem).2
    obtain ⟨-, w, path, heap, q, call, count, keep, after⟩ := numberSignGrow (f := f) (fs := fsT)
      (numeric.writer fixed h) room' held (by omega) few small value
    have keep' : H.Keeps (spots E.sp signSlots) m1 w.mem :=
      .changes keep (fixed.frame.owned h.work fitS)
    have grownSmall : grown (magnitudeBytes v.natAbs).length ≤ 8 ∧
        (magnitudeBytes v.natAbs).length < grown (magnitudeBytes v.natAbs).length := by
      unfold grown
      omega
    obtain ⟨j, needs⟩ := growths_grown few
    have stage1 := h.changes fixed keep scratch.gap fitS
    rw [needs, show k + (growths (grown (magnitudeBytes v.natAbs).length) + 1 + j) =
      k + 1 + (growths (grown (magnitudeBytes v.natAbs).length) + j) by omega] at stage1
    refine .code path (stage1.fewer.growByte scratch numeric fixed place
      (h.callKept scratch fixed place saved keep' fun r mem => ?_)
      (written.slots fixed h keep' fitS).data rfl few call (path.direction.trans df1)
      (by decide) count after fun new t ready df nonnull b data stage =>
        stage.numberHeader (digits := encode v) numeric fixed place free b
          ⟨?_, ?_, grownSmall.1, ?_⟩ ready.1 ready.2.1 ?_ df done)
    · obtain ⟨o, own, rfl⟩ := List.mem_map.mp mem
      exact .inr ⟨o, List.mem_cons_of_mem _ own, rfl⟩
    · rw [code, longer]
      exact data
    · rw [code, longer]
      exact grownSmall.2
    · exact ⟨fun none => by omega, fun none => absurd none nonnull⟩
    · rw [code, longer]
      exact ready.2.2

end BtcLean.Impl.ISA.X86.Interpreter
