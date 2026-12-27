import BtcLean.Impl.ISA.BlockImages.CoreBlockAMD64
import BtcLean.Impl.ISA.RV64.Chain.HashWords
import BtcLean.Impl.ISA.RV64.Chain.MerkleScan
import BtcLean.Impl.ISA.X86.Chain.MerkleFrame.MerkleRegs

/-!
  # The search for equal neighbours in Core's merkle computation on x86-64

  If the caller asks for it, every round first compares the hashes of each pair.

  Checked claims:
  * `scanPairs`: the flag is set exactly if it was set before or if the level has a pair
    of equal hashes.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean BtcLean.Merkle BtcLean.Impl.BitcoinCore
open BtcLean.Impl.Btcd.RiscV (Word Memory readLE put)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Keeps)
open BtcLean.Impl.ISA.RV64.Chain (Hashes Spells hash_words offsets_ne pairs_word scanned
  shown_slice)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Wide

variable {p : Permissions} {lib : Library} {a : Word} {heap : Memory} {u : Nat → Word}
  {g : Flags} {fs : Word} {xs : List Hash256} {f : Bool}

/-- The code compares two pairs of words at once. -/
theorem xor_both {a b c d : Word} : (a ^^^ b) ||| (c ^^^ d) = 0#64 ↔ a = b ∧ c = d := by
  rw [BitVec.or_eq_zero_iff, BitVec.xor_eq_zero_iff, BitVec.xor_eq_zero_iff]

/-- The registers that the search keeps. -/
abbrev scanKept : List Nat := [3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 48]

/-- The end of one pair. The flag covers this pair. -/
structure PairScanned (a : Word) (f : Bool) (fs : Word) (u : Nat → Word) (heap : Memory)
    (t : State) : Prop where
  /-- The memory is the same. -/
  same : t.mem = heap
  /-- The thread base is the same. -/
  tls : t.fsBase = fs
  /-- The other registers are the same. -/
  keeps : Keeps (10 :: scanKept) t.regs u
  /-- The next pair. -/
  next : t.regs 0 = a + 64#64
  /-- The flag. -/
  flag : t.regs 15 = if f then 1#64 else 0#64
  /-- The next code. -/
  pc : t.pc = if a + 64#64 = u 10 then coreAMD64ComputeMerkleRootBase + 308#64
    else coreAMD64ComputeMerkleRootBase + 256#64

set_option maxRecDepth 65536 in
/-- The step to the next pair. -/
theorem scanNext {q : Nat → Word} (code : Linked p CoreBlockAMD64.image heap)
    (keeps : Keeps (10 :: scanKept) q u) (q0 : q 0 = a)
    (q15 : q 15 = if f then 1#64 else 0#64) :
    Leads p lib ⟨coreAMD64ComputeMerkleRootBase + 299#64, q, g, heap, fs⟩
      (PairScanned a f fs u heap) := by
  have code' := code .computeMerkleRoot
  have q10 : q 10 = u 10 := keeps 10 (by decide)
  replace keeps : Keeps (10 :: scanKept) (put q 0 (a + 64#64)) u := by
    clear q0 q15 q10
    x_keeps
  x_run code' 256 308
  exact .done ⟨rfl, rfl, keeps, by x_fact, by x_fact, rfl⟩

set_option maxRecDepth 65536 in
/-- One pair. -/
theorem scanPair {x y : Hash256} {rest : List Hash256} (code : Linked p CoreBlockAMD64.image heap)
    (own : Shown (reads p) 1 (a, 64)) (row : Hashes a (x :: y :: rest) heap) (u0 : u 0 = a)
    (u3 : u 3 = 1#64) (u15 : u 15 = if f then 1#64 else 0#64) :
    Leads p lib ⟨coreAMD64ComputeMerkleRootBase + 256#64, u, g, heap, fs⟩
      (PairScanned a (f || x == y) fs u heap) := by
  have code' := code .computeMerkleRoot
  have one : Spells a x.bytes heap := by
    have := row 0 (Nat.succ_pos _)
    rwa [Nat.mul_zero, word, BitVec.add_zero] at this
  have two : Spells (a + 32#64) y.bytes heap := row 1 (Nat.succ_lt_succ (Nat.succ_pos _))
  have same := hash_words one two
  simp only [BitVec.add_assoc, addLiterals] at same
  have kept (v w : Word) : Keeps (10 :: scanKept) (put (put u 2 v) 1 w) u := by
    clear u0 u3 u15
    x_keeps
  have kept' (v w z : Word) : Keeps (10 :: scanKept) (put (put (put u 15 z) 2 v) 1 w) u := by
    clear u0 u3 u15
    x_keeps
  x_run code' 299
  simp only [xor_both]
  refine leads_branch (fun yes => ?_) fun no => ?_
  · x_run code' 299
    simp only [xor_both]
    refine scanNext code (kept' _ _ _) (by x_fact) ?_
    simp only [↓readPut]
    have all : (x == y) = true ↔ readLE heap (a + 16#64) 8 = readLE heap (a + 48#64) 8 ∧
        readLE heap (a + 24#64) 8 = readLE heap (a + 56#64) 8 := by
      rw [beq_iff_eq, same, ← and_assoc, and_iff_right yes]
    by_cases eq : x == y
    · rw [ite_eq_left (all.mp eq), eq, Bool.or_true]
      rfl
    · rw [ite_eq_right fun now => eq (all.mpr now), Bool.eq_false_iff.mpr eq, Bool.or_false]
      cases f <;> rfl
  · have other : (f || x == y) = f := by
      rw [beq_eq_false_iff_ne.mpr fun eq => no ⟨(same.mp eq).1, (same.mp eq).2.1⟩, Bool.or_false]
    rw [other]
    exact scanNext code (kept _ _) (by x_fact) (by x_fact)

/-- All pairs of a level with at least one pair. RAX is the first hash and R10 the end of the
pairs. -/
theorem scanPairs {a : Word} {x y : Hash256} {rest : List Hash256} {u : Nat → Word}
    {g : Flags} {f : Bool} {k : Nat} (code : Linked p CoreBlockAMD64.image heap)
    (own : Shown (reads p) 1 (a, 64 * (k + 1))) (count : rest.length / 2 = k)
    (small : 64 * (k + 1) < 2 ^ 64) (row : Hashes a (x :: y :: rest) heap) (u0 : u 0 = a)
    (u3 : u 3 = 1#64) (u10 : u 10 = a + BitVec.ofNat 64 (64 * (k + 1)))
    (u15 : u 15 = if f then 1#64 else 0#64) :
    Leads p lib ⟨coreAMD64ComputeMerkleRootBase + 256#64, u, g, heap, fs⟩ fun t =>
      t.pc = coreAMD64ComputeMerkleRootBase + 308#64 ∧ t.mem = heap ∧ t.fsBase = fs ∧
      Keeps scanKept t.regs u ∧
      t.regs 15 = if f || levelMutation (x :: y :: rest) then 1#64 else 0#64 := by
  have head := shown_slice own (o := 0) (k := 64) (by omega)
  rw [BitVec.add_zero] at head
  refine (scanPair code head row u0 u3 u15).bind ?_
  rintro ⟨_, q, g, _, seg⟩ ⟨same, tls, keeps, q0, q15, pc⟩
  dsimp only at same tls keeps q0 q15 pc
  replace same := same.symm
  replace tls := tls.symm
  subst same tls
  have tail : Keeps scanKept q u := fun n mem => keeps n (.tail _ mem)
  rw [u10] at pc
  cases k with
  | zero =>
    rw [ite_eq_left rfl] at pc
    refine .done ⟨pc, rfl, rfl, tail, ?_⟩
    have none : levelMutation rest = false := by
      match rest, count with
      | [], _ => rfl
      | [_], _ => rfl
      | _ :: _ :: _, count => simp at count; omega
    rwa [levelMutation, none, Bool.or_false]
  | succ k =>
    rw [ite_eq_right (offsets_ne (by omega) small)] at pc
    subst pc
    match rest, count with
    | [], count => simp at count
    | [_], count => simp at count
    | x' :: y' :: rest, count =>
      have next : Hashes (a + 64#64) (x' :: y' :: rest) _ := fun i lt => by
        have := row (i + 2) (by simpa using lt)
        rwa [show 32 * (i + 2) = 64 + 32 * i by omega, word, BitVec.ofNat_add,
          ← BitVec.add_assoc] at this
      have rest_ := shown_slice own (o := 64) (k := 64 * (k + 1)) (by omega)
      have less : rest.length / 2 = k := by
        rw [List.length_cons, List.length_cons] at count
        omega
      refine (scanPairs (k := k) code rest_ less (by omega) next q0
        ((keeps 3 (by decide)).trans u3) ?_ q15).mono ?_
      · rw [keeps 10 (.head _), u10, BitVec.add_assoc, ← BitVec.ofNat_add,
          show 64 * (k + 1 + 1) = 64 + 64 * (k + 1) by omega]
      · rintro t ⟨pc, same, tls, keeps, flag⟩
        refine ⟨pc, same, tls, fun n mem => (keeps n mem).trans (tail n mem), ?_⟩
        rw [levelMutation, ← Bool.or_assoc]
        exact flag

/-- The registers that the start of a round keeps. -/
abbrev roundKept : List Nat := [3, 4, 5, 8, 9, 11, 12, 13, 14, 48]

/-- The lowest bit of a number tells its parity. -/
theorem low_parity (n : Nat) :
    ((BitVec.ofNat 64 n).setWidth 32 &&& 1#32).setWidth 64 = 0#64 ↔ n % 2 = 0 := by
  have low : (((BitVec.ofNat 64 n).setWidth 32 &&& 1#32).setWidth 64).toNat = n % 2 := by
    rw [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
      show (1#32).toNat = 1 from rfl, Nat.and_one_is_mod]
    omega
  rw [← low]
  exact ⟨fun eq => by rw [eq]; rfl, fun eq => BitVec.eq_of_toNat_eq eq⟩

set_option maxRecDepth 65536 in
/-- The start of a round. It then goes on by the parity of the number of hashes. -/
theorem leads_scan {c : Word} (code : Linked p CoreBlockAMD64.image heap)
    (own : Shown (reads p) 1 (c, 32 * xs.length)) (some : 1 < xs.length)
    (small : 32 * xs.length < 2 ^ 63) (row : Hashes c xs heap) (u3 : u 3 = 1#64)
    (u8 : u 8 = c) (u11 : u 11 = BitVec.ofNat 64 xs.length)
    (u6 : u 6 = BitVec.ofNat 64 xs.length) (u15 : u 15 = if f then 1#64 else 0#64) :
    Leads p lib ⟨coreAMD64ComputeMerkleRootBase + 210#64, u, g, heap, fs⟩ fun t =>
      t.pc = (if xs.length % 2 = 0 then coreAMD64ComputeMerkleRootBase + 105#64
        else coreAMD64ComputeMerkleRootBase + 317#64) ∧ t.mem = heap ∧ t.fsBase = fs ∧
      Keeps roundKept t.regs u ∧
      t.regs 15 = if scanned (u 5) f xs then 1#64 else 0#64 := by
  have code' := code .computeMerkleRoot
  x_run code' 96 218
  refine leads_branch (fun null => ?_) fun place => ?_
  · rw [show scanned (u 5) f xs = f from ite_eq_left null]
    have kept (v : Word) : Keeps roundKept (put u 6 v) u := by
      clear u3 u8 u11 u6 u15
      x_keeps
    x_run code' 105 317
    simp only [low_parity]
    exact .done ⟨rfl, rfl, rfl, kept _, by x_fact⟩
  · x_run code' 256
    rw [toNat_small (by omega)]
    refine leads_branch (fun few => absurd few (by omega)) fun _ => ?_
    x_run code' 256
    rw [← BitVec.add_assoc, BitVec.add_comm c, BitVec.add_assoc, pairs_word some small,
      show scanned (u 5) f xs = (f || levelMutation xs) from ite_eq_right place]
    have kept (v w x z : Word) :
        Keeps roundKept (put (put (put (put u 10 v) 6 w) 2 x) 0 z) u := by
      clear u3 u8 u11 u6 u15
      x_keeps
    match xs, some with
    | x :: y :: rest, _ =>
      have half : (x :: y :: rest).length / 2 = rest.length / 2 + 1 := by
        rw [List.length_cons, List.length_cons]
        omega
      have size : (x :: y :: rest).length = rest.length + 2 := rfl
      have front := shown_slice own (o := 0) (k := 64 * (rest.length / 2 + 1)) (by omega)
      rw [BitVec.add_zero] at front
      refine (scanPairs (k := rest.length / 2) (f := f) code front rfl (by omega) row (by x_fact)
        (by x_fact) (by rw [← half]; x_fact) (by x_fact)).bind ?_
      rintro ⟨_, q, g, _, seg⟩ ⟨pc, same, tls, keeps, flag⟩
      dsimp only at pc same tls keeps flag
      subst pc same tls
      have q6 := keeps 6 (by decide)
      simp only [↓readPut] at q6
      replace keeps : Keeps roundKept q u := fun n mem =>
        (keeps n (by revert mem; revert n; decide)).trans (kept _ _ _ _ n mem)
      x_run code' 105 317
      simp only [low_parity]
      exact .done ⟨rfl, rfl, rfl, keeps, flag⟩

end BtcLean.Impl.ISA.X86.Chain
