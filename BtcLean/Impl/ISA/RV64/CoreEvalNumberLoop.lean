import BtcLean.Impl.ISA.RV64.CoreEvalNumberGrow

/-!
  # The bytes of the magnitude on RV64

  The loop of CScriptNum::serialize appends one byte in every round, with
  or without a larger block.

  Checked claims:
  * One byte stored in a temporary block keeps the state and the other
    bytes.
  * After the loop the block holds the shortest little-endian bytes of the
    magnitude.
  * Four requests are enough for four bytes and a sign byte.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend
open BtcLean.Script.ScriptNum (magnitudeBytes magnitudeBytes_of_ne_zero)
open StackBlock (spots)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m heap : Memory} {cell old out d dst back guard x : Word} {E : EvalCall}
  {mine temp os : List (Word × Nat)} {k n i len room cap cap' rest : Nat} {last digits : List UInt8}
  {rows : List StackRow} {g : Nat → Word} {u : State} {post : State → Prop} {z : Word × Nat}

/-- One byte of a temporary block, given as a range. -/
private theorem byte_part (lt : i < cap) (small : cap ≤ 8) : Part (d + word i, 1) (d, cap) := by
  refine Part.at_ (s := (d, cap)) (word i) 1 ?_
  rw [X86.Counts.value (by omega)]
  dsimp only
  omega

/-- A byte of a temporary block can be written, and it is not in the frame. -/
theorem Stage.byteSpace (fixed : EvalFixed p H lib S base start cell E)
    (h : Stage H S base start E mine k m n old room last out cap' rows (scriptBlocks d cap ++ temp))
    (lt : i < cap) (small : cap ≤ 8) : Span p.writable (d + word i) 1 ∧
      Span p.readable (d + word i) 1 ∧ Apart (d + word i, 1) S := by
  have own : (d, cap) ∈ scriptBlocks d cap ++ temp :=
    List.mem_append_left _ (by simp [blocks_some (show cap ≠ 0 by omega)])
  have listed : ∃ q ∈ S :: (stageBlocks old room out cap' rows (scriptBlocks d cap ++ temp) ++
      mine), Part (d + word i, 1) q :=
    ⟨_, List.mem_cons_of_mem _ (List.mem_append_left _ (by simp [stageBlocks, own])),
      byte_part lt small⟩
  exact ⟨fixed.ses.writable h.work (r := (_, _)) listed,
    fixed.ses.readable h.work (r := (_, _)) listed,
    (h.tempAway own).mono (byte_part lt small)⟩

/-- One byte is stored in a temporary block. -/
theorem Stage.putByte (fixed : EvalFixed p H lib S base start cell E)
    (h : Stage H S base start E mine k m n old room last out cap' rows (scriptBlocks d cap ++ temp))
    (lt : i < cap) (small : cap ≤ 8) (keep : Changes ((d + word i, 1) :: spots E.sp os) m heap)
    (gap : ∀ o ∈ os, ∀ y ∈ stageSlots, SlotsApart o y)
    (fit : ∀ o ∈ os, (o.1 + 65776#64).toNat + o.2 ≤ 67520) :
    Stage H S base start E mine k heap n old room last out cap' rows (scriptBlocks d cap ++ temp) ∧
      H.Keeps ((d + word i, 1) :: spots E.sp os) m heap ∧
      ∀ j < cap, j ≠ i → heap (d + word j) = m (d + word j) := by
  have only : scriptBlocks d cap = [(d, cap)] := blocks_some (by omega)
  have own : (d, cap) ∈ scriptBlocks d cap ++ temp := by simp [only]
  have part := byte_part (d := d) lt small
  have slots : ∀ r ∈ spots E.sp os, Part r S := fun r mem =>
    (E.slots fit r mem).trans fixed.frame.inside
  refine ⟨?_, .changes keep (List.forall_mem_cons.mpr ⟨?_, fun r mem =>
    h.work.owned ⟨S, List.mem_cons_self, slots r mem⟩⟩), fun j less ne => ?_⟩
  · rw [only] at h ⊢
    exact h.fill (os := os) fixed (keep.parts (List.forall_mem_cons.mpr
      ⟨⟨_, List.mem_cons_self, part⟩, fun r mem => ⟨r, List.mem_cons_of_mem _ mem, .refl⟩⟩)) gap fit
  · exact h.work.owned (r := (d + word i, 1)) ⟨(d, cap), List.mem_cons_of_mem _
      (List.mem_append_left _ (by simp [stageBlocks, own])), part⟩
  · have := keep.byte (a := d + word j) (n := 1) (i := 0) (Clear.apart (r := (d + word j, 1))
      (List.forall_mem_cons.mpr ⟨?_, fun r mem => ((h.tempAway own).mono
        (byte_part less small)).mono_right (slots r mem) |>.symm⟩)) (by decide)
    · simpa [word] using this
    · refine Apart.of_reads fun a one => ?_
      dsimp only at *
      obtain rfl : a = 0 := by omega
      have := X86.Counts.value (n := i) (by omega)
      have := X86.Counts.value (n := j) (by omega)
      have ne : word i ≠ word j := fun eq => ne (by rw [← this, ← eq]; omega)
      bv_omega

/-- The requests that a block may still cause. -/
def growths (cap : Nat) : Nat :=
  if cap = 0 then 4 else if cap = 1 then 3 else if cap < 4 then 2 else if cap < 8 then 1 else 0

/-- A larger block needs one request less. -/
theorem growths_grown (limit : len ≤ 4) : ∃ j, growths len = growths (grown len) + 1 + j := by
  refine ⟨growths len - growths (grown len) - 1, ?_⟩
  interval_cases len <;> decide

/-- The block of the magnitude at some point of the function. -/
structure DigitsAt (m : Memory) (d : Word) (cap : Nat) (digits : List UInt8) : Prop where
  /-- The bytes. -/
  data : ShaReply.argument m d (word digits.length) = digits
  /-- They fit in the block. -/
  fits : digits.length ≤ cap
  /-- The block is small. -/
  small : cap ≤ 8
  /-- Only an empty block has a null pointer. -/
  null : cap = 0 ↔ d = 0

/-- The loop appends the bytes of the rest. -/
theorem Stage.numberLoop (numeric : Numeric p H S base)
    (fixed : EvalFixed p H lib S base start cell E) (up : InBody z) {m0 : Memory} {u : State}
    {d : Word} {cap rest : Nat} {digits : List UInt8}
    (h : Stage H S base start E mine (k + growths cap) u.mem n old room last out cap' rows
      (scriptBlocks d cap ++ temp)) (b : CallKept E z (writerSaved g guard back) m0 u.mem)
    (written : DigitsAt u.mem d cap digits) (some : rest ≠ 0)
    (bound : rest < 256 ^ (4 - digits.length)) (few : digits.length ≤ 4)
    (pc : u.pc = coreRV64ScriptNumBase + 150)
    (held : Regs (digitsLive g E.sp dst cell x d digits.length cap) u.regs)
    (nine : u.regs 9 = word rest) (max : u.regs 24 = signedMax)
    (done : ∀ t d cap, t.pc = coreRV64ScriptNumBase + 232 →
      Regs (digitsLive g E.sp dst cell x d (digits ++ magnitudeBytes rest).length cap) t.regs →
      DigitsAt t.mem d cap (digits ++ magnitudeBytes rest) →
      CallKept E z (writerSaved g guard back) m0 t.mem →
      Stage H S base start E mine (k + growths cap) t.mem n old room last out cap' rows
        (scriptBlocks d cap ++ temp) → Served p lib post t) : Served p lib post u := by
  have room' := fixed.frame.room fixed.ses
  have less : digits.length < 4 := by
    by_contra full
    rw [show 4 - digits.length = 0 by omega] at bound
    omega
  have small : rest < 2 ^ 32 := lt_of_lt_of_le bound
    ((Nat.pow_le_pow_right (by decide) (by omega : 4 - digits.length ≤ 4)).trans (by decide))
  have split := magnitudeBytes_of_ne_zero some
  -- what follows a round
  have round (t : State) (d : Word) (cap : Nat)
      (app : ByteAdded g E.sp dst cell x digits.length cap rest d t)
      (b : CallKept E z (writerSaved g guard back) m0 t.mem)
      (written : DigitsAt t.mem d cap (digits ++ [UInt8.ofNat (rest % 256)]))
      (h : Stage H S base start E mine (k + growths cap) t.mem n old room last out cap' rows
        (scriptBlocks d cap ++ temp)) : Served p lib post t := by
    obtain ⟨pc, held, nine, max⟩ := app
    have size : (digits ++ [UInt8.ofNat (rest % 256)]).length = digits.length + 1 := by simp
    rw [← size] at held
    have joined : digits ++ magnitudeBytes rest =
        digits ++ [UInt8.ofNat (rest % 256)] ++ magnitudeBytes (rest / 256) := by
      rw [split, List.append_assoc, List.singleton_append]
    by_cases last : rest / 256 = 0
    · rw [ite_eq_left last] at pc
      rw [last, BtcLean.Script.ScriptNum.magnitudeBytes_zero, List.append_nil] at joined
      exact done t d cap pc (joined ▸ held) (joined ▸ written) b h
    · rw [ite_eq_right last] at pc
      refine Stage.numberLoop numeric fixed up h b written last ?_ (by omega) pc held nine max
        (by rw [← joined]; exact done)
      rw [size, Nat.div_lt_iff_lt_mul (by decide), ← pow_succ]
      rwa [show 4 - (digits.length + 1) + 1 = 4 - digits.length by omega]
  obtain ⟨pcU, r, m⟩ := u
  dsimp only at *
  subst pc
  have linked := numeric.writer fixed.ses h.work
  by_cases fits : digits.length < cap
  · obtain ⟨write, -, away⟩ := h.byteSpace fixed fits written.small
    obtain ⟨t, path, app, keep, byte⟩ := numberRoom linked room' held nine max small fits
      written.small write (away.mono_right fixed.frame.inside).symm
    obtain ⟨stage, keep', same⟩ := h.putByte fixed fits written.small keep pointerSlots_gap
      pointerSlots_fit
    refine .code path (round t d cap app
      (h.callKept fixed up b keep' (List.forall_mem_cons.mpr ⟨.inl away, fun r mem => ?_⟩))
      ⟨?_, by simpa using fits, written.small, written.null⟩ stage)
    · obtain ⟨o, own, rfl⟩ := List.mem_map.mp mem
      exact .inr ⟨o, List.mem_cons_of_mem _ own, rfl⟩
    · rw [List.length_append, List.length_singleton]
      exact slice_snoc (by omega) written.data (fun i lt => same i (by omega) (by omega)) byte
  · obtain rfl : cap = digits.length := by have := written.fits; omega
    obtain ⟨t, path, q, call, count, same, code⟩ := numberGrow linked room' held nine max small few
      written.null
    have grownSmall : grown digits.length ≤ 8 ∧ digits.length < grown digits.length := by
      unfold grown
      omega
    obtain ⟨j, needs⟩ := growths_grown few
    rw [needs, ← Nat.add_assoc, ← Nat.add_assoc, ← same] at h
    refine .code path (h.fewer.growByte numeric fixed up (same ▸ b) (same ▸ written.data) rfl few
      call (by decide) count code fun new t app nonnull b data stage =>
        round t new (grown digits.length) app b ⟨?_, ?_, grownSmall.1, ?_⟩ stage)
    · rw [List.length_append, List.length_singleton]
      exact data
    · rw [List.length_append, List.length_singleton]
      exact grownSmall.2
    · exact ⟨fun none => by omega, fun none => absurd none nonnull⟩
termination_by rest

end BtcLean.Impl.ISA.RV64.CoreEval
