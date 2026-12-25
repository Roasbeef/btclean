import BtcLean.Impl.ISA.X86.InterpreterHashCode

/-!
  # The result vector of the hash opcodes on x86-64

  The handler clears the new block in steps of eight bytes and jumps to the
  code of its opcode.

  Checked claims:
  * The machine steps between the request and the digest.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {fs sp vec stop b : Word} {r : Nat → Word} {f : Flags}
  {w : Nat}

/-- One more store to the block. -/
private theorem blockStore {heap : Memory} {v : Word} {rs : List (Word × Nat)} {j k : Nat}
    (h : Changes ((b, j) :: rs) m heap) (o : Word) (fit : o.toNat + k ≤ j) :
    Changes ((b, j) :: rs) m (storeLE k heap (b + o) v) :=
  h.trans (.store List.mem_cons_self fit (by simp) heap v)

/-- One more store to a slot. -/
private theorem slotStore {heap : Memory} {v : Word} {q : Word × Nat} {os : List (Word × Nat)}
    {k : Nat} (h : Changes (q :: spots sp os) m heap) (o : Word)
    (fit : ∃ r ∈ os, (o - r.1).toNat + k ≤ r.2) :
    Changes (q :: spots sp os) m (storeLE k heap (sp + o) v) :=
  h.trans (StackReads.spot .refl o fit).behind

/-- One step of the loop that clears eight bytes. -/
private theorem fillStep {d e i : Word} (linked : Linked p m) (done : r 0 = i)
    (from_ : r 6 = b + d) (size : r 2 = e) (blank : r 7 = 0#64)
    (write : UserSpan p.writable b w) (wide : w < 2 ^ 32) (fit : d.toNat + e.toNat ≤ w)
    (more : i.toNat + 8 ≤ e.toNat) :
    CheckedArrives p ⟨evalEntry + 2755, r, f, m, fs⟩ (fun t =>
      t.pc = (if i.toNat + 8 < e.toNat then evalEntry + 2755 else evalEntry + 2768) ∧
      t.fsBase = fs ∧ (∀ j, j ≠ 0 → j ≠ 1 → t.regs j = r j) ∧ t.regs 0 = i + 8#64 ∧
      Changes [(b, w)] m t.mem) := by
  refine enterPiece .hash 191 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  have low : BitVec.zeroExtend 64 (BitVec.truncate 32 i) = i := by bv_omega
  have next : BitVec.zeroExtend 64 (BitVec.truncate 32 (i + 8#64)) = i + 8#64 := by bv_omega
  have last : BitVec.zeroExtend 64 (BitVec.truncate 32 e) = e := by bv_omega
  have place : b + d + i = b + BitVec.ofNat 64 (d.toNat + i.toNat) := by bv_omega
  have at_ : UserSpan p.writable (b + (d + i)) 8 := by
    rw [← BitVec.add_assoc, place]
    exact write.field _ 8 (by omega)
  x86_steps 1 code ex linked [done, from_, size, blank, low, next, last] 191
  x86_steps 1 code ex linked [size, next, last] 200
  have test : decide ((i + 8#64).toNat < e.toNat) = decide (i.toNat + 8 < e.toNat) := by
    have := e.isLt
    rw [show (i + 8#64).toNat = i.toNat + 8 by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega]
  refine ⟨by dsimp only; split <;> decide, _, .refl, ?_, rfl,
    fun j n0 n1 => by simp [put_apply, n0, n1], rfl, ?_⟩
  · dsimp only
    simp only [test, decide_eq_true_eq]
    split <;> decide
  · rw [← BitVec.add_assoc, place]
    exact .store (off := d.toNat + i.toNat) (List.mem_singleton_self (b, w)) (by omega) rfl _ _

/-- The rest of the block is cleared from an aligned address. -/
private theorem hashFill {d e : Word} (linked : Linked p m) (zero : r 0 = 0#64)
    (from_ : r 6 = b + d) (size : r 2 = e) (blank : r 7 = 0#64)
    (write : UserSpan p.writable b w) (wide : w < 2 ^ 32)
    (steps : e = 8#64 ∨ e = 16#64 ∨ e = 24#64) (fit : d.toNat + e.toNat ≤ w) :
    CheckedArrives p ⟨evalEntry + 2755, r, f, m, fs⟩ (fun t =>
      t.pc = evalEntry + 2768 ∧ t.fsBase = fs ∧ (∀ j, j ≠ 0 → j ≠ 1 → t.regs j = r j) ∧
      Changes [(b, w)] m t.mem) := by
  have loop : ∀ n (i : Word) (r' : Nat → Word) (f' : Flags) (m' : Memory),
      e.toNat = i.toNat + 8 * (n + 1) → (∀ j, j ≠ 0 → j ≠ 1 → r' j = r j) → r' 0 = i →
      Changes [(b, w)] m m' →
      CheckedArrives p ⟨evalEntry + 2755, r', f', m', fs⟩ (fun t =>
        t.pc = evalEntry + 2768 ∧ t.fsBase = fs ∧ (∀ j, j ≠ 0 → j ≠ 1 → t.regs j = r j) ∧
        Changes [(b, w)] m t.mem) := by
    intro n
    induction n with
    | zero =>
      intro i r' f' m' left same at_ keep
      refine andThen (fillStep (linked.changes keep (List.forall_mem_singleton.mpr write)) at_
        ((same 6 (by decide) (by decide)).trans from_) ((same 2 (by decide) (by decide)).trans size)
        ((same 7 (by decide) (by decide)).trans blank) write wide fit (by omega)) ?_
      rintro t ⟨pc, tls, kept, -, more⟩
      rw [ite_eq_right (by omega)] at pc
      exact ⟨pc ▸ by decide, t, .refl, pc, tls,
        fun j n0 n1 => (kept j n0 n1).trans (same j n0 n1), keep.trans more⟩
    | succ n ih =>
      intro i r' f' m' left same at_ keep
      refine andThen (fillStep (linked.changes keep (List.forall_mem_singleton.mpr write)) at_
        ((same 6 (by decide) (by decide)).trans from_) ((same 2 (by decide) (by decide)).trans size)
        ((same 7 (by decide) (by decide)).trans blank) write wide fit (by omega)) ?_
      rintro ⟨pc, r2, f2, m2, fs2⟩ ⟨pcE, tls, kept, next, more⟩
      rw [ite_eq_left (by omega)] at pcE
      dsimp only at *
      subst pcE tls
      exact ih (i + 8#64) r2 f2 m2 (by have := e.isLt; bv_omega)
        (fun j n0 n1 => (kept j n0 n1).trans (same j n0 n1)) next (keep.trans more)
  rcases steps with rfl | rfl | rfl
  · exact loop 0 0#64 r f m (by decide) (fun _ _ _ => rfl) zero .refl
  · exact loop 1 0#64 r f m (by decide) (fun _ _ _ => rfl) zero .refl
  · exact loop 2 0#64 r f m (by decide) (fun _ _ _ => rfl) zero .refl

/-- The first aligned address after the first byte. -/
private def aligned (b : Word) : Word := b + 9#64 &&& 18446744073709551608#64

/-- The number of bytes from there that the loop clears. The block has
`n + 1` bytes. -/
private def left (b n : Word) : Word :=
  BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32
    (n + (b + (1#64 + -aligned b)))) &&& 18446744073709551608#64))

/-- The loop runs at most three times and stays in the block. -/
private theorem left_bounds (b : Word) {n : Word} (wide : n = 19#64 ∨ n = 31#64) :
    (left b n = 8#64 ∨ left b n = 16#64 ∨ left b n = 24#64) ∧
      (aligned b - b).toNat + (left b n).toNat ≤ n.toNat + 1 := by
  have short : aligned b - b ≤ 9#64 := by
    unfold aligned
    bv_decide
  rcases wide with rfl | rfl
  · have most : left b 19#64 ≤ 16#64 ∧ aligned b - b + left b 19#64 ≤ 20#64 := by
      unfold left aligned
      constructor <;> bv_decide
    refine ⟨by unfold left aligned; bv_decide, ?_⟩
    generalize aligned b - b = x at *
    generalize left b 19#64 = y at *
    bv_omega
  · have most : left b 31#64 ≤ 24#64 ∧ aligned b - b + left b 31#64 ≤ 32#64 := by
      unfold left aligned
      constructor <;> bv_decide
    refine ⟨by unfold left aligned; bv_decide, ?_⟩
    generalize aligned b - b = x at *
    generalize left b 31#64 = y at *
    bv_omega

/-- The start of the block of 20 or 32 bytes is cleared, and so are its last
eight bytes. -/
private theorem hashStart (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp)
    (wide : w = 20 ∨ w = 32) (top : r 4 = sp) (frame : r 5 = sp + 1840#64) (size : r 14 = word w)
    (more : r 3 = word w) (block : r 0 = b) (vecAt : readLE m (sp + 160#64) 8 = vec)
    (write : UserSpan p.writable b w) (away : Apart (b, w) (sp - BitVec.ofNat 64 65760, 67616)) :
    CheckedArrives p ⟨evalEntry + 2675, r, f, m, fs⟩ (fun t => ∃ d e : Word,
      (e = 8#64 ∨ e = 16#64 ∨ e = 24#64) ∧ d.toNat + e.toNat ≤ w ∧
      t.pc = evalEntry + 2755 ∧ t.fsBase = fs ∧ t.regs 0 = 0#64 ∧ t.regs 7 = 0#64 ∧
      t.regs 6 = b + d ∧ t.regs 2 = e ∧ t.regs 10 = vec ∧ t.regs 3 = b + word w ∧
      t.regs 4 = sp ∧ t.regs 5 = r 5 ∧ t.regs 12 = r 12 ∧ t.regs 13 = r 13 ∧
      Changes ((b, w) :: spots sp [(960#64, 24)]) m t.mem ∧
      readLE t.mem (sp + 960#64) 8 = b ∧ readLE t.mem (sp + 976#64) 8 = b + word w) := by
  refine enterPiece .hash 111 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  have w0 : UserSpan p.writable b 1 := by simpa using write.field 0 1 (by omega)
  have w1 : UserSpan p.writable (b + 1#64) 8 := write.field 1 8 (by omega)
  have far : DisjointRead b w (sp - BitVec.ofNat 64 65760) 67616 := away.reads
  rcases wide with rfl | rfl
  · replace size : r 14 = 20#64 := size
    replace more : r 3 = 20#64 := more
    have tail : UserSpan p.writable (b + 12#64) 8 := write.field 12 8 (by decide)
    have most : BitVec.zeroExtend 64 (BitVec.truncate 32 19#64) = 19#64 := by decide
    x86_steps 6 code ex room [top, frame, size, more, block, vecAt, StackReads.beyond far,
      StackReads.beyondTop far, most] 191
    obtain ⟨steps, fit⟩ := left_bounds b (n := 19#64) (.inl rfl)
    refine ⟨by dsimp only; decide, _, .refl, aligned b - b, left b 19#64, steps, fit,
      by dsimp only; decide, rfl, by simp [put_apply], by simp [put_apply],
      by simp [put_apply, aligned], rfl, by simp [put_apply],
      by simp [put_apply, word, BitVec.add_comm], by simp [put_apply, top],
      by simp [put_apply, frame], by simp [put_apply], by simp [put_apply], ?_, ?_, ?_⟩
    · refine blockStore (blockStore (slotStore (slotStore ?_ _ (by decide)) _ (by decide)) _
        (by decide)) _ (by decide)
      simpa using blockStore (b := b) (j := 20) (k := 1) (v := 0#64) .refl 0#64 (by decide)
    · x86_norm [StackReads.beyond far, StackReads.beyondTop far]
    · x86_norm [StackReads.beyond far, StackReads.beyondTop far]
      exact BitVec.add_comm _ _
  · replace size : r 14 = 32#64 := size
    replace more : r 3 = 32#64 := more
    have tail : UserSpan p.writable (b + 24#64) 8 := write.field 24 8 (by decide)
    have most : BitVec.zeroExtend 64 (BitVec.truncate 32 31#64) = 31#64 := by decide
    x86_steps 6 code ex room [top, frame, size, more, block, vecAt, StackReads.beyond far,
      StackReads.beyondTop far, most] 191
    obtain ⟨steps, fit⟩ := left_bounds b (n := 31#64) (.inr rfl)
    refine ⟨by dsimp only; decide, _, .refl, aligned b - b, left b 31#64, steps, fit,
      by dsimp only; decide, rfl, by simp [put_apply], by simp [put_apply],
      by simp [put_apply, aligned], rfl, by simp [put_apply],
      by simp [put_apply, word, BitVec.add_comm], by simp [put_apply, top],
      by simp [put_apply, frame], by simp [put_apply], by simp [put_apply], ?_, ?_, ?_⟩
    · refine blockStore (blockStore (slotStore (slotStore ?_ _ (by decide)) _ (by decide)) _
        (by decide)) _ (by decide)
      simpa using blockStore (b := b) (j := 32) (k := 1) (v := 0#64) .refl 0#64 (by decide)
    · x86_norm [StackReads.beyond far, StackReads.beyondTop far]
    · x86_norm [StackReads.beyond far, StackReads.beyondTop far]
      exact BitVec.add_comm _ _

/-- The vector is finished, and the opcode selects the digest. -/
private theorem hashSelect (k : HashKind) (linked : Linked p m)
    (room : StackRoom p 65760 1856 0 sp) (frame : r 5 = sp + 1840#64) (saved : r 10 = vec)
    (end_ : r 3 = stop) (vecAt : readLE m (sp + 160#64) 8 = vec)
    (opcode : readLE m (sp + 180#64) 4 = word k.byte) :
    CheckedArrives p ⟨evalEntry + 2768, r, f, m, fs⟩ (fun t =>
      t.pc = evalEntry + word k.place ∧ t.fsBase = fs ∧ (∀ j, j ≠ 0 → t.regs j = r j) ∧
      t.mem = storeLE 8 m (sp + 968#64) stop) := by
  refine enterPiece .hash 204 linked (by decide) fun code ex => ?_
  simp only [Piece.image] at code ex
  cases k <;> simp only [HashKind.byte] at opcode
  case ripemd160 =>
    x86_steps 2 code ex room [frame, saved, end_, vecAt, opcode, same_store vecAt]
    x86_steps 1 code ex room []
    exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl,
      fun j n0 => by simp [put_apply, n0], rfl⟩
  case sha1 =>
    x86_steps 3 code ex room [frame, saved, end_, vecAt, opcode, same_store vecAt]
    x86_steps 1 code ex room []
    exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl,
      fun j n0 => by simp [put_apply, n0], rfl⟩
  case sha256 =>
    x86_steps 4 code ex room [frame, saved, end_, vecAt, opcode, same_store vecAt]
    x86_steps 1 code ex room []
    exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl,
      fun j n0 => by simp [put_apply, n0], rfl⟩
  case hash160 =>
    x86_steps 5 code ex room [frame, saved, end_, vecAt, opcode, same_store vecAt]
    x86_steps 1 code ex room []
    exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl,
      fun j n0 => by simp [put_apply, n0], rfl⟩
  case hash256 =>
    x86_steps 6 code ex room [frame, saved, end_, vecAt, opcode, same_store vecAt]
    x86_steps 1 code ex room []
    exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl,
      fun j n0 => by simp [put_apply, n0], rfl⟩

/-- The block of the result is cleared. -/
theorem hashClear (k : HashKind) (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp)
    (top : r 4 = sp) (frame : r 5 = sp + 1840#64) (size : r 14 = word k.width)
    (more : r 3 = word k.width) (block : r 0 = b) (vecAt : readLE m (sp + 160#64) 8 = vec)
    (opcode : readLE m (sp + 180#64) 4 = word k.byte) (write : UserSpan p.writable b k.width)
    (away : Apart (b, k.width) (sp - BitVec.ofNat 64 65760, 67616)) :
    CheckedArrives p ⟨evalEntry + 2675, r, f, m, fs⟩ (fun t =>
      t.pc = evalEntry + word k.place ∧ t.fsBase = fs ∧ t.regs 4 = sp ∧ t.regs 5 = r 5 ∧
      t.regs 12 = r 12 ∧ t.regs 13 = r 13 ∧
      Changes ((b, k.width) :: spots sp [(960#64, 24)]) m t.mem ∧
      readLE t.mem (sp + 960#64) 8 = b ∧ readLE t.mem (sp + 968#64) 8 = b + word k.width ∧
      readLE t.mem (sp + 976#64) 8 = b + word k.width) := by
  have wide := k.width_cases
  have small : k.width < 2 ^ 32 := by omega
  refine andThen (hashStart linked room wide top frame size more block vecAt write away) ?_
  rintro ⟨pc, r', f', heap, fs'⟩ ⟨d, e, steps, fit, pcE, tls, r0, r7, r6, r2, r10, r3, r4, r5, r12,
    r13, keep, first, third⟩
  dsimp only at *
  subst pcE tls
  have clearSlot (o : Word) (n : Nat) (fit : (o + 65760#64).toNat + n ≤ 67616) :
      Apart (b, k.width) (sp + o, n) := by
    refine away.mono_right ?_
    have := Part.at_ (s := (sp - 65760#64, 67616)) (o + 65760#64) n fit
    rwa [show sp - 65760#64 + (o + 65760#64) = sp + o by
      rw [BitVec.add_comm o, ← BitVec.add_assoc, BitVec.sub_add_cancel]] at this
  have outside (o : Word) (n : Nat) (fit : (o + 65760#64).toNat + n ≤ 67616)
      (gap : SlotsApart (960#64, 24) (o, n)) : readLE heap (sp + o) n = readLE m (sp + o) n :=
    keep.read (Clear.apart (r := (sp + o, n)) (List.forall_mem_cons.mpr
      ⟨clearSlot o n fit, List.forall_mem_singleton.mpr gap.spots⟩))
  have now := linked.changes keep (List.forall_mem_cons.mpr
    ⟨write, List.forall_mem_singleton.mpr (room.store 960#64 24 (by decide))⟩)
  refine andThen (hashFill now r0 r6 r2 r7 write small steps fit) ?_
  rintro ⟨pc, r2', f2, m2, fs2⟩ ⟨pcE, tls, kept, more'⟩
  dsimp only at *
  subst pcE tls
  have same (o : Word) (n : Nat) (fit : (o + 65760#64).toNat + n ≤ 67616) :
      readLE m2 (sp + o) n = readLE heap (sp + o) n :=
    more'.read (Clear.apart (r := (sp + o, n)) (List.forall_mem_singleton.mpr (clearSlot o n fit)))
  have reg (j : Nat) (n0 : j ≠ 0) (n1 : j ≠ 1) := kept j n0 n1
  refine andThen (hashSelect k (now.changes more' (List.forall_mem_singleton.mpr write)) room
    ((reg 5 (by decide) (by decide)).trans (r5.trans frame))
    ((reg 10 (by decide) (by decide)).trans r10) ((reg 3 (by decide) (by decide)).trans r3)
    ((same 160#64 8 (by decide)).trans ((outside 160#64 8 (by decide) (by decide)).trans vecAt))
    ((same 180#64 4 (by decide)).trans ((outside 180#64 4 (by decide) (by decide)).trans opcode)))
    ?_
  rintro t ⟨pcT, tlsT, keptT, sameT⟩
  have all (j : Nat) (n0 : j ≠ 0) (n1 : j ≠ 1) := (keptT j n0).trans (reg j n0 n1)
  refine ⟨by rw [pcT]; cases k <;> decide, t, .refl, pcT, tlsT,
    (all 4 (by decide) (by decide)).trans r4, (all 5 (by decide) (by decide)).trans r5,
    (all 12 (by decide) (by decide)).trans r12, (all 13 (by decide) (by decide)).trans r13,
    ?_, ?_, ?_, ?_⟩
  · rw [sameT]
    exact slotStore (keep.trans more'.wider) _ (by decide)
  · rw [sameT]
    x86_norm [same 960#64 8 (by decide), first]
  · rw [sameT]
    exact StackReads.eight _ _ _
  · rw [sameT]
    x86_norm [same 976#64 8 (by decide), third]

end BtcLean.Impl.ISA.X86.Interpreter
