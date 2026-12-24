import BtcLean.Impl.ISA.X86.InterpreterDupCode
import BtcLean.Impl.ISA.PieceCopy
import BtcLean.Impl.ISA.X86.RepStosq

/-!
  # The code of HASH160 on x86-64

  The handler requests a vector of twenty bytes and clears it. It hashes
  the top element with SHA-256 and the digest with RIPEMD-160.

  Checked claims:
  * The machine steps before and after each call.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {fs sp vec out place stop a b : Word} {r : Nat → Word}
  {f : Flags} {n count : Nat}

/-- The top element is found, and the result gets a block. -/
theorem hashEnter {head : Word} (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp)
    (top : r 4 = sp) (frame : r 5 = sp + 1840#64) (code : r 6 = word 0xa9)
    (vecAt : readLE m (sp + 160#64) 8 = vec) (read : UserSpan p.readable vec 24)
    (first : readLE m vec 8 = out) (last : readLE m (vec + 8#64) 8 = head + 24#64)
    (at_ : head = out + word (24 * count)) (small : count ≤ 1364) :
    CheckedArrives p ⟨evalEntry + 2564, r, f, m, fs⟩ (fun t => ∃ heap,
      Changes (spots sp [(960#64, 24)]) m heap ∧
      Calling sp fs (put (put (put r 3 20#64) 13 head) 14 20#64) heap (HeapService.new).base
        (evalEntry + 2675) t ∧ t.regs 7 = word 20) := by
  have full := linked
  have ex := (linked.piece .hash).2
  replace linked := (linked.piece .hash).1
  simp only [Piece.image] at linked ex
  rw [show evalEntry + 2564 = Piece.hash.base + 0 by decide]
  have r8 : UserSpan p.readable (vec + 8#64) 8 := read.field 8 8 (by decide)
  have r0 : UserSpan p.readable vec 8 := by simpa using read.field 0 8 (by decide)
  obtain ⟨some, long, -⟩ := end_differs at_ small
  have cond : (decide ((BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64
      (BitVec.truncate 32 (word 169 + 18446744073709551450#64))))).toNat <
      (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat) ||
      BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64
        (BitVec.truncate 32 (word 169 + 18446744073709551450#64)))) ==
      BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)) = false := by decide
  x86_steps 4 linked ex room [cond, top, frame, vecAt, first, last, some, long, code,
    end_cancels, Bool.false_eq_true, ↓reduceIte, Counts.span, Counts.distance]
  refine enterPiece .tail 118 full (by decide) fun code exT => ?_
  simp only [Piece.image] at code exT
  x86_steps 1 code exT room [top]
  refine enterPiece .hash 81 full (by decide) fun code exT => ?_
  simp only [Piece.image] at code exT
  x86_steps 3 code exT room [top, frame]
  refine ⟨by dsimp only; decide, _, .refl, _, ?_, ⟨by dsimp only [HeapService.base]; decide,
    rfl, by rw [linkSlot_eq]; rfl, by rw [linkSlot_eq]; rfl,
    by simp [calleeSaved, put_apply]⟩, rfl⟩
  spot_changes

/-- Run another part of the code. -/
private theorem andThen {s : State} {P Q : State → Prop} (h : CheckedArrives p s P)
    (more : ∀ t, P t → CheckedArrives p t Q) : CheckedArrives p s Q := by
  obtain ⟨pc, t, first, mid⟩ := h
  obtain ⟨-, u, path, done⟩ := more t mid
  exact ⟨pc, u, first.trans path, done⟩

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

/-- The rest of the block is cleared in steps of eight bytes, from an
aligned address. -/
private theorem hashFill {d e : Word} (linked : Linked p m) (zero : r 0 = 0#64)
    (from_ : r 6 = b + d) (size : r 2 = e) (blank : r 7 = 0#64)
    (write : UserSpan p.writable b 20) (one : e = 8#64 ∨ e = 16#64)
    (fit : d.toNat + e.toNat ≤ 20) :
    CheckedArrives p ⟨evalEntry + 2755, r, f, m, fs⟩ (fun t =>
      t.pc = evalEntry + 2768 ∧ t.fsBase = fs ∧ (∀ j, j ≠ 0 → j ≠ 1 → t.regs j = r j) ∧
      Changes [(b, 20)] m t.mem) := by
  have ex := (linked.piece .hash).2
  replace linked := (linked.piece .hash).1
  simp only [Piece.image] at linked ex
  rw [show evalEntry + 2755 = Piece.hash.base + 191 by decide]
  have at0 : BitVec.ofNat 64 d.toNat = d := by simp
  have w0 : UserSpan p.writable (b + d) 8 := by
    have := write.field d.toNat 8 (by rcases one with rfl | rfl <;> simp at fit <;> omega)
    rwa [at0] at this
  have low : Changes [(b, 20)] m (storeLE 8 m (b + d) 0#64) := by
    refine .store (off := d.toNat) (List.mem_singleton_self (b, 20)) ?_ (by rw [at0]) _ _
    rcases one with rfl | rfl <;> simp at fit ⊢ <;> omega
  have none : BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) = 0#64 := by decide
  have next : BitVec.zeroExtend 64 (BitVec.truncate 32 8#64) = 8#64 := by decide
  rcases one with rfl | rfl
  · x86_steps 2 linked ex linked [zero, from_, size, blank, none, next] 191
    rw [ite_eq_right (by decide)]
    exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl,
      fun j n0 n1 => by simp [put_apply, n0, n1], low⟩
  · have w8 : UserSpan p.writable (b + (d + 8#64)) 8 := by
      have := write.field (d.toNat + 8) 8 (by simp at fit; omega)
      rwa [BitVec.ofNat_add, at0] at this
    have high : Changes [(b, 20)] m
        (storeLE 8 (storeLE 8 m (b + d) 0#64) (b + (d + 8#64)) 0#64) := by
      refine low.trans (.store (off := d.toNat + 8) (List.mem_singleton_self (b, 20)) ?_
        (by rw [BitVec.ofNat_add, at0]) _ _)
      simp at fit ⊢
      omega
    x86_steps 2 linked ex linked [zero, from_, size, blank, none, next] 191
    rw [ite_eq_left (by decide)]
    x86_steps 2 linked ex linked [zero, from_, size, blank, none, next,
      show BitVec.zeroExtend 64 (BitVec.truncate 32 16#64) = 16#64 by decide] 191
    rw [ite_eq_right (by decide)]
    exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl,
      fun j n0 n1 => by simp [put_apply, n0, n1], high⟩

/-- Storing the value that is already there changes nothing. -/
private theorem same_store {a : Word} (at_ : readLE m a 8 = vec) : storeLE 8 m a vec = m := by
  funext x
  simp only [storeLE]
  split
  · next lt =>
    rw [← at_, readLE_byte m a (by decide) lt]
    exact congrArg m (by bv_omega)
  · rfl

/-- The vector is finished, and the opcode selects the digests. -/
private theorem hashFilled (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp)
    (frame : r 5 = sp + 1840#64) (saved : r 10 = vec) (end_ : r 3 = stop)
    (vecAt : readLE m (sp + 160#64) 8 = vec) (opcode : readLE m (sp + 180#64) 4 = word 0xa9) :
    CheckedArrives p ⟨evalEntry + 2768, r, f, m, fs⟩ (fun t =>
      t.pc = evalEntry + 9523 ∧ t.fsBase = fs ∧ (∀ j, j ≠ 0 → t.regs j = r j) ∧
      t.mem = storeLE 8 m (sp + 968#64) stop) := by
  have full := linked
  have ex := (linked.piece .hash).2
  replace linked := (linked.piece .hash).1
  simp only [Piece.image] at linked ex
  rw [show evalEntry + 2768 = Piece.hash.base + 204 by decide]
  x86_steps 5 linked ex room [frame, saved, end_, vecAt, opcode, same_store vecAt]
  x86_steps 1 linked ex room []
  exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl,
    fun j n0 => by simp [put_apply, n0], rfl⟩

/-- The block of the result is cleared. -/
theorem hashClear (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp)
    (top : r 4 = sp) (frame : r 5 = sp + 1840#64) (size : r 14 = 20#64) (more : r 3 = 20#64)
    (block : r 0 = b) (vecAt : readLE m (sp + 160#64) 8 = vec)
    (opcode : readLE m (sp + 180#64) 4 = word 0xa9) (write : UserSpan p.writable b 20)
    (away : Apart (b, 20) (sp - BitVec.ofNat 64 65760, 67616)) :
    CheckedArrives p ⟨evalEntry + 2675, r, f, m, fs⟩ (fun t =>
      t.pc = evalEntry + 9523 ∧ t.fsBase = fs ∧ t.regs 4 = sp ∧ t.regs 5 = r 5 ∧
      t.regs 12 = r 12 ∧ t.regs 13 = r 13 ∧
      Changes ((b, 20) :: spots sp [(960#64, 24)]) m t.mem ∧
      readLE t.mem (sp + 960#64) 8 = b ∧ readLE t.mem (sp + 968#64) 8 = b + 20#64 ∧
      readLE t.mem (sp + 976#64) 8 = b + 20#64) := by
  have full := linked
  have ex := (linked.piece .hash).2
  replace linked := (linked.piece .hash).1
  simp only [Piece.image] at linked ex
  rw [show evalEntry + 2675 = Piece.hash.base + 111 by decide]
  have w0 : UserSpan p.writable b 1 := by simpa using write.field 0 1 (by decide)
  have w1 : UserSpan p.writable (b + 1#64) 8 := write.field 1 8 (by decide)
  have w12 : UserSpan p.writable (b + 12#64) 8 := write.field 12 8 (by decide)
  have far : DisjointRead b 20 (sp - BitVec.ofNat 64 65760) 67616 := away.reads
  have nineteen : BitVec.zeroExtend 64 (BitVec.truncate 32 19#64) = 19#64 := by decide
  x86_steps 6 linked ex room [top, frame, size, more, block, vecAt, StackReads.beyond far,
    StackReads.beyondTop far, opcode, nineteen] 191
  obtain ⟨d, e, at_, size', one, fit⟩ : ∃ d e : Word, b + 9#64 &&& 18446744073709551608#64 = b + d ∧
      BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32
        (19#64 + (b + (1#64 + -(b + 9#64 &&& 18446744073709551608#64))))) &&&
          18446744073709551608#64)) = e ∧ (e = 8#64 ∨ e = 16#64) ∧ d.toNat + e.toNat ≤ 20 := by
    refine ⟨(b + 9#64 &&& 18446744073709551608#64) - b, _, by bv_omega, rfl, by bv_decide, ?_⟩
    have short : (b + 9#64 &&& 18446744073709551608#64) - b ≤ 9#64 := by bv_decide
    have both : (b + 9#64 &&& 18446744073709551608#64) - b + BitVec.zeroExtend 64
        (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32
          (19#64 + (b + (1#64 + -(b + 9#64 &&& 18446744073709551608#64))))) &&&
            18446744073709551608#64)) ≤ 20#64 := by bv_decide
    have less : BitVec.zeroExtend 64
        (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32
          (19#64 + (b + (1#64 + -(b + 9#64 &&& 18446744073709551608#64))))) &&&
            18446744073709551608#64)) ≤ 16#64 := by bv_decide
    generalize (b + 9#64 &&& 18446744073709551608#64) - b = x at *
    generalize BitVec.zeroExtend 64 (BitVec.truncate 32 _) = y at *
    bv_omega
  rw [size', at_]
  generalize mem : storeLE 8 _ (b + 12#64) 0#64 = heap at *
  have keep : Changes ((b, 20) :: spots sp [(960#64, 24)]) m heap := by
    rw [← mem]
    refine blockStore (blockStore (slotStore (slotStore ?_ _ (by decide)) _ (by decide)) _
      (by decide)) _ (by decide)
    simpa using blockStore (b := b) (j := 20) (k := 1) (v := 0#64) .refl 0#64 (by decide)
  have first : readLE heap (sp + 960#64) 8 = b := by
    rw [← mem]
    x86_norm [StackReads.beyond far, StackReads.beyondTop far]
  have third : readLE heap (sp + 976#64) 8 = b + 20#64 := by
    rw [← mem]
    x86_norm [StackReads.beyond far, StackReads.beyondTop far]
    exact BitVec.add_comm _ _
  have vec' : readLE heap (sp + 160#64) 8 = vec := by
    rw [← mem]
    x86_norm [StackReads.beyond far, StackReads.beyondTop far, vecAt]
  have op' : readLE heap (sp + 180#64) 4 = word 0xa9 := by
    rw [← mem]
    x86_norm [StackReads.beyond far, StackReads.beyondTop far, opcode]
  rw [show Piece.hash.base + 191#64 = evalEntry + 2755 by decide]
  have none : BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) = 0#64 := by decide
  have full' := full.changes keep (List.forall_mem_cons.mpr
    ⟨write, List.forall_mem_singleton.mpr (room.store 960#64 24 (by decide))⟩)
  refine andThen (hashFill full' (b := b) none rfl rfl none write one fit) ?_
  rintro ⟨pc, r', f', m', fs'⟩ ⟨pcE, tls, kept, more'⟩
  dsimp only at *
  subst pcE tls
  have clear (o : Word) (n : Nat) (fit : (o + 65760#64).toNat + n ≤ 67616) :
      readLE m' (sp + o) n = readLE heap (sp + o) n := by
    refine more'.read (Clear.apart (r := (sp + o, n)) (List.forall_mem_singleton.mpr
      (away.mono_right ?_)))
    have := Part.at_ (s := (sp - 65760#64, 67616)) (o + 65760#64) n fit
    rwa [show sp - 65760#64 + (o + 65760#64) = sp + o by
      rw [BitVec.add_comm o, ← BitVec.add_assoc, BitVec.sub_add_cancel]] at this
  have second := full'.changes more' (List.forall_mem_singleton.mpr write)
  refine andThen (hashFilled second room ((kept 5 (by decide) (by decide)).trans frame)
    ((kept 10 (by decide) (by decide)).trans rfl) ((kept 3 (by decide) (by decide)).trans rfl)
    ((clear 160#64 8 (by decide)).trans vec') ((clear 180#64 4 (by decide)).trans op')) ?_
  rintro w ⟨pcW, tlsW, keptW, same⟩
  have reg (j : Nat) (n0 : j ≠ 0) (n1 : j ≠ 1) := (keptW j n0).trans (kept j n0 n1)
  refine ⟨by rw [pcW]; decide, w, .refl, pcW, tlsW, (reg 4 (by decide) (by decide)).trans top,
    (reg 5 (by decide) (by decide)).trans frame, reg 12 (by decide) (by decide),
    reg 13 (by decide) (by decide), ?_, ?_, ?_, ?_⟩
  · rw [same]
    exact slotStore (keep.trans more'.wider) _ (by decide)
  · rw [same]
    x86_norm [clear 960#64 8 (by decide), first]
  · rw [same]
    x86_norm [frame]
    exact BitVec.add_comm _ _
  · rw [same]
    x86_norm [clear 976#64 8 (by decide), third]

end BtcLean.Impl.ISA.X86.Interpreter
