import BtcLean.Impl.ISA.PieceCopy
import BtcLean.Impl.ISA.SpentKind
import BtcLean.Impl.ISA.X86.FetchPrevOutCopy
import BtcLean.Impl.ISA.X86.SigHashesCompare
import BtcLean.Impl.ISA.X86.SigHashesDouble
import BtcLean.Impl.ISA.X86.SigHashesScanRegs

/-!
  # The scan of the inputs in newTxSigHashes on x86-64

  newTxSigHashes looks at each input. An outpoint of 32 zero bytes with the
  index 0xffffffff is a null outpoint. An input with a null outpoint, or whose
  spent script is not a Taproot program, needs the version 0 rules. The other
  inputs need the Taproot rules. This module follows one turn of the scan up to
  the comparison of the hash with zero.

  Checked claims:
  * An outpoint with another index goes to the test of the spent script.
  * Otherwise the function calls memequal with a copy of the hash and 32 zero
    bytes.
-/

namespace BtcLean.Impl.ISA.X86.SigHashes

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Segwit (Fields)
open BtcLean.Impl.ISA.SigHashes (NullAt TapAt)
open BtcLean.Impl.ISA.Taproot
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.Taproot

set_option maxRecDepth 32768

variable {p : Permissions} {H : GoHeap} {sp g link tx ptr len cap o v0 v1 table n row : Word}
  {depth cost k : Nat} {I : Word → Prop} {start : Memory} {s : State} {known : Fields}

/-- The state of the scan at the address `pc`. The flags `v1` and `v0` are the
low bytes of two registers. -/
structure Scanning (p : Permissions) (H : GoHeap) (sp g : Word) (depth : Nat) (I : Word → Prop)
    (start : Memory) (o link tx ptr len cap table n : Word) (cost : Nat) (pc : Word) (k : Nat)
    (v0 v1 : Word) (s : State) : Prop where
  /-- The frame and the result. -/
  hold : Filling p H sp g depth I start o (Runs pc sp g)
    (scanFields link tx ptr len cap o table n) [] cost s
  /-- The registers. -/
  regs : ScanRegs s.regs sp tx ptr len table n k
  /-- An earlier input needs the version 0 rules. -/
  old : s.regs 11 &&& 0xff = v0 &&& 0xff
  /-- An earlier input needs the Taproot rules. -/
  new : s.regs 10 &&& 0xff = v1 &&& 0xff

local macro "at_" : tactic => `(tactic| (simp only [word]; bv_decide))

set_option maxHeartbeats 1000000 in
-- The proof runs a long block of machine code.
/-- The function copies the outpoint of the next input to its frame. -/
theorem scanCopy (user : Canonical p)
    (code : Linked p I start (body, btcdAMD64NewTxSigHashesBody))
    (h : Scanning p H sp g depth I start o link tx ptr len cap table n cost (body + 160) k v0 v1 s)
    (few : n.toNat < 2 ^ 63) (lt : k < n.toNat)
    (cell : Span (fun x => p.readable x ∧ I x) (table + word (8 * k)) 8)
    (at_ : readLE start (table + word (8 * k)) 8 = row)
    (span : Span (fun x => p.readable x ∧ I x) row 36) :
    CheckedArrives p s fun u =>
      Scanning p H sp g depth I start o link tx ptr len cap table n cost (body + 213) k v0 v1 u ∧
        ∀ j, j < 36 → u.mem (sp + word 164 + word j) = start (row + word j) := by
  have run := h.hold.run
  refine from_pc run.pc ?_
  have frame := h.hold.seat.locals.frame
  have text := code.now frame
  have ex := code.1
  dsimp only at text ex
  have shift : table + (word k <<< 3) = table + word (8 * k) := by rw [eightfold]
  have a0 := (frame.read (cell.mono fun _ h => h.2)).trans at_
  x86_block text
  rw [ite_eq_right (by
    rw [h.regs.index, h.regs.count, decide_eq_true_iff]
    exact not_le.mpr ((counter few lt.le).mpr lt))]
  x86_block text
  simp only [zeroAdd, addZero, h.regs.index, h.regs.table, shift, a0, run.stack]
  refine ⟨user.read (cell.mono fun _ h => h.1), ?_⟩
  have write : UserSpan p.writable (sp + word 164) 36 :=
    user.write (frame.held.high frame.held.write (by change _ ≤ 320; decide))
  have read : UserSpan p.readable row 36 := user.read (span.mono fun _ h => h.1)
  have safe := frame.apart code.2.1 (off := 164) (k := 36) (by change _ ≤ 320; decide)
  have gap := frame.apart (span.mono fun _ h => h.2) (off := 164) (k := 36)
    (by change _ ≤ 320; decide)
  refine FetchPrevOut.transferVector (dst := sp + word 164) (o := 0) text safe read write gap
    .start (by decide) (by decide) (by at_) (by at_) (by at_) (by at_) fun out image one => ?_
  x86_block image
  simp only [zeroAdd]
  refine FetchPrevOut.transferVector (dst := sp + word 164) (o := 16) text safe read write gap
    one (by decide) (by decide) (by at_) (by at_) (by at_) (by at_) fun out image two => ?_
  x86_block image 213
  simp only [zeroAdd]
  refine FetchPrevOut.transferVector (dst := sp + word 164) (o := 20) text safe read write gap
    two (by decide) (by decide) (by at_) (by at_) (by at_) (by at_) fun out image three => ?_
  have copied := three.all (by omega)
  have seat := h.hold.seat.step (rs := [(164, 36)]) (more := 0)
    (frame.own (rs := GoLocals.parts _ [(164, 36)]) (l := 164) (n := 36)
      (by change _ ≤ 320; decide) ⟨_, List.mem_singleton_self _, .refl _⟩ copied.changes)
    (of_decide_eq_true rfl) (by decide) (by change ∀ r ∈ [(164, 36)], r.1 + r.2 ≤ 320; decide)
  refine ⟨by dsimp only; decide, _, .refl,
    ⟨⟨⟨rfl, run.stack, run.thread, run.low, run.high⟩, seat⟩,
      ⟨h.regs.tx, h.regs.table, h.regs.count, h.regs.len, h.regs.ptr, h.regs.zero,
        h.regs.index⟩, h.old, h.new⟩, fun j lt => ?_⟩
  refine Eq.trans ?_ ((copied.bytes j lt trivial).trans (frame.same _ (span.2 j lt).2))
  exact congrArg out (BitVec.add_assoc _ _ _).symm

/-- The index in the copy of the outpoint. -/
theorem copiedIndex {m : Memory}
    (bytes : ∀ j, j < 36 → m (sp + word 164 + word j) = start (row + word j)) :
    readLE m (sp + 196) 4 = readLE start (row + 32) 4 := by
  have byte (i : Nat) (small : i < 4) :
      m (sp + 196 + BitVec.ofNat 64 i) = start (row + 32 + BitVec.ofNat 64 i) := by
    have left : sp + 196 + BitVec.ofNat 64 i = sp + word 164 + word (32 + i) := by
      interval_cases i <;> same_at
    have right : row + 32 + BitVec.ofNat 64 i = row + word (32 + i) := by
      interval_cases i <;> same_at
    rw [left, right]
    exact bytes _ (by omega)
  exact sameWord byte

/-- The comparison of the index with 0xffffffff. -/
theorem lastIndex (m : Memory) (a : Word) :
    (BitVec.zeroExtend 64 (BitVec.truncate 32 (readLE m a 4)) ==
      BitVec.zeroExtend 64 (BitVec.truncate 32 (-1 : Word))) =
        decide (readLE m a 4 = 0xffffffff) := by
  rw [show BitVec.zeroExtend 64 (BitVec.truncate 32 (readLE m a 4)) = _ from readLE_half m a]
  rfl

set_option maxHeartbeats 1000000 in
-- The proof runs a long block of machine code.
/-- An outpoint with another index is not null, and the function goes to the
test of the spent script. -/
theorem scanOther (user : Canonical p)
    (code : Linked p I start (body, btcdAMD64NewTxSigHashesBody))
    (h : Scanning p H sp g depth I start o link tx ptr len cap table n cost (body + 213) k v0 v1 s)
    (index : readLE s.mem (sp + 196) 4 ≠ 0xffffffff) :
    CheckedArrives p s (Scanning p H sp g depth I start o link tx ptr len cap table n cost
      (body + 371) k v0 v1) := by
  have run := h.hold.run
  refine from_pc run.pc ?_
  have text := code.now h.hold.seat.locals.frame
  have ex := code.1
  dsimp only at text ex
  x86_block text
  simp only [zeroAdd, run.stack]
  refine ⟨h.hold.get user (by decide), ?_⟩
  rw [lastIndex, ite_eq_right (by simpa using index)]
  x86_block text
  x86_block text
  exact ⟨by dsimp only; decide, _, .refl, ⟨⟨rfl, run.stack, run.thread, run.low, run.high⟩,
    h.hold.seat⟩, ⟨h.regs.tx, h.regs.table, h.regs.count, h.regs.len, h.regs.ptr, h.regs.zero,
      h.regs.index⟩, h.old, h.new⟩

/-- A byte of four words. -/
theorem wordsByte (m : Memory) (a : Word) (j : Nat) :
    m (a + word j) = ((words m a (j / 8)) >>> (8 * (j % 8))).truncate 8 := by
  rw [words, readLE_byte _ _ (by decide) (Nat.mod_lt _ (by decide)), BitVec.add_assoc]
  exact congrArg (fun x => m (a + x))
    ((congrArg (BitVec.ofNat 64) (Nat.div_add_mod j 8).symm).trans (BitVec.ofNat_add _ _))

/-- The current words at a place in the frame are known words. -/
theorem Filling.look {c : State → Prop} {l : Fields}
    (h : Filling p H sp g depth I start o c l known cost s) (off : Nat) (inner : off + 32 ≤ 320) :
    Filling p H sp g depth I start o c (quad off (words s.mem (sp + word off)) ++ l) known cost s :=
  { h with seat := { h.seat with locals := h.seat.locals.known off inner } }

set_option maxHeartbeats 1000000 in
-- The proof runs a long block of machine code.
/-- For the index 0xffffffff the function compares the hash with zero. -/
theorem scanLast (user : Canonical p)
    (code : Linked p I start (body, btcdAMD64NewTxSigHashesBody))
    (h : Scanning p H sp g depth I start o link tx ptr len cap table n cost (body + 213) k v0 v1 s)
    (index : readLE s.mem (sp + 196) 4 = 0xffffffff) (deep : 8 ≤ depth) :
    CheckedArrives p s fun u =>
      Filling p H sp g depth I start o (Calls btcdAMD64MemEqualBase (body + 270) sp g)
        (quad 164 (words s.mem (sp + word 164)) ++ ([(200, 8, word k), (130, 1, v1 &&& 0xff),
          (131, 1, v0 &&& 0xff)] ++ scanFields link tx ptr len cap o table n)) [] cost u ∧
        u.regs 0 = sp + word 164 ∧ u.regs 3 = sp + word 98 ∧ u.regs 1 = 32 := by
  have hold := h.hold.look 164 (by decide)
  generalize words s.mem (sp + word 164) = w at hold ⊢
  have run := h.hold.run
  refine from_pc run.pc ?_
  have text := code.now h.hold.seat.locals.frame
  have ex := code.1
  dsimp only at text ex
  x86_block text
  simp only [zeroAdd, run.stack]
  refine ⟨h.hold.get user (by decide), ?_⟩
  rw [lastIndex, ite_eq_left (by simpa using index)]
  x86_block text
  simp only [zeroAdd, run.stack]
  refine seatOne user hold.seat code 200 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => (Scan.read_eight _ _ _).trans h.regs.index) fun m0 seat text => ?_
  x86_block text
  simp only [zeroAdd, run.stack]
  refine seatOne user seat code 130 1 (of_decide_eq_true rfl) (by decide)
    (fun _ => (read_low _ _ _).trans h.new) fun m0 seat text => ?_
  x86_block text
  simp only [zeroAdd, run.stack]
  refine seatOne user seat code 131 1 (of_decide_eq_true rfl) (by decide)
    (fun _ => (read_low _ _ _).trans h.old) fun m0 seat text => ?_
  x86_block text
  simp only [zeroAdd, run.stack]
  exact ⟨below user seat.locals.frame deep, by dsimp only; decide, _, .refl,
    .asked (seat.forget (by simp) (by simp)) deep (enters% run) (by decide), rfl, h.regs.zero, rfl⟩

end BtcLean.Impl.ISA.X86.SigHashes
