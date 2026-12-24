import BtcLean.Impl.ISA.RV64.SavedStackCopy

/-!
  # The push loop of btcd's setStack on RV64

  setStack pushes the given slice headers one by one. The array of the stack has
  room for all of them, so no push allocates.

  Checked claims:
  * One round appends one header and raises the length by one.
  * The whole loop leaves exactly the given headers on the stack.
-/

namespace BtcLean.Impl.ISA.RV64.SavedStack

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions} {m0 m : Memory} {r : Nat → Word} {st data q cap : Word} {n k : Nat}

/-- One push of setStack: the new length, then the header. -/
def push (m : Memory) (st dst src : Word) (k : Nat) : Memory :=
  put m (storeLE 8 m (st + 8) (word (k + 1))) dst src

/-- The place after the loop test: the body or the epilogue. -/
def fillTurn (k n : Nat) : Word :=
  if k < n then btcdRV64SetStackBase + 74 else btcdRV64SetStackBase + 240

private theorem scale (k : Nat) : word (24 * k) = 24 * word k := by
  rw [word, word, BitVec.ofNat_mul]; rfl

private theorem at_index (a c : Word) (k : Nat) :
    24 * word k + (a + c) = a + word (24 * k) + c := by
  rw [scale, ← BitVec.add_assoc, BitVec.add_comm _ a]

private theorem at_top (a c : Word) (k : Nat) :
    24 * (word k + 1) + (-24 + (a + c)) = a + word (24 * k) + c := by
  rw [scale, BitVec.mul_comm, BitVec.add_mul, show (1 : Word) * 24 = 24 by decide, BitVec.add_assoc,
    ← BitVec.add_assoc 24, show (24 : Word) + -24 = 0 by decide,
    show 0 + (a + c) = a + c from BitVec.zero_add _, BitVec.mul_comm, ← BitVec.add_assoc,
    BitVec.add_comm _ a]

/-- The loop test selects the place given by `fillTurn`. -/
theorem fillTest (le : k ≤ n) (small : n < 2 ^ 31) :
    (if decide ((word n).toInt ≤ (word k).toInt) = true then btcdRV64SetStackBase + 240#64
      else btcdRV64SetStackBase + 74#64) = fillTurn k n := by
  unfold fillTurn
  rcases Nat.lt_or_ge k n with lt | ge
  · have := below lt small
    rw [ite_eq_right (by rw [decide_eq_true_iff]; omega), ite_eq_left lt]
    rfl
  obtain rfl : k = n := by omega
  rw [ite_eq_left (by simp), ite_eq_right (by omega)]
  rfl

/-- One round of the loop pushes one header. -/
theorem fillRound {src dst : Word} (mapped : Mapped btcdRV64SetStackBase btcdRV64SetStack m)
    (ex : TextAccess p btcdRV64SetStackBase btcdRV64SetStack.size)
    (ptr : r 6 = st) (size : r 5 = word n) (i : r 8 = word k) (from_ : r 7 = data)
    (lt : k < n) (small : n < 2 ^ 31) (room : n ≤ cap.toNat)
    (array : readLE m st 8 = q) (count : readLE m (st + 8) 8 = word k)
    (space : readLE m (st + 16) 8 = cap)
    (at_ : src = data + word (24 * k)) (into : dst = q + word (24 * k))
    (flag : DataAccess p.readable btcdRV64Barrier 4) (off : readLE m btcdRV64Barrier 4 = 0)
    (away : DisjointRead dst 24 btcdRV64Barrier 4) (lengthAway : DisjointRead
        (st + 8) 8 btcdRV64Barrier 4)
    (safe : DisjointRead dst 24 btcdRV64SetStackBase btcdRV64SetStack.size)
    (lengthSafe : DisjointRead (st + 8) 8 btcdRV64SetStackBase btcdRV64SetStack.size)
    (source : ∀ x ∈ [0, 8, 16], DataAccess p.readable (src + x) 8)
    (target : ∀ x ∈ [0, 8, 16], DataAccess p.writable (dst + x) 8)
    (record : ∀ x ∈ [0, 8, 16], DataAccess p.readable (st + x) 8)
    (own : DataAccess p.writable (st + 8) 8) :
    CheckedArrives p ⟨btcdRV64SetStackBase + 74, r, m⟩ (fun t => t.pc = fillTurn (k + 1) n ∧
      t.regs 2 = r 2 ∧ t.regs 5 = word n ∧ t.regs 6 = st ∧ t.regs 7 = data ∧
      t.regs 8 = word (k + 1) ∧ t.regs 27 = r 27 ∧ t.mem = push m st dst src k) := by
  have zero {P : Word → Prop} {a : Word} (h : P (a + 0)) : P a := by rwa [plus_zero] at h
  have base (a : Word) : 24 * word k + a = a + word (24 * k) := by
    have eq := at_index a 0 k
    rw [plus_zero, plus_zero] at eq
    exact eq
  have fits : (word k + 1).toNat ≤ cap.toNat := by
    have one : (1 : Word).toNat = 1 := rfl
    rw [BitVec.toNat_add, word, BitVec.toNat_ofNat, one]
    omega
  rv_window mapped ex
  rw [ptr, from_, i, base data, at_index data 8, at_index data 16, ← at_, array, count, space]
  refine ⟨record 8 (by decide), zero (P := fun a => DataAccess _ a 8) (source 0 (by decide)),
    source 8 (by decide), source 16 (by decide),
    zero (P := fun a => DataAccess _ a 8) (record 0 (by decide)), record 16 (by decide), ?_⟩
  rw [ite_eq_left (by rw [decide_eq_true_iff]; exact fits)]
  rv_window mapped ex
  simp only [ptr]
  refine ⟨own, ?_⟩
  change CheckedArrives p ⟨_, _, storeLE 8 m (st + 8) _⟩ _
  have mapped0 : Mapped btcdRV64SetStackBase btcdRV64SetStack (storeLE 8 m (st + 8) (word k + 1)) :=
    mapped.afterStore 8 _ lengthSafe
  rv_window mapped0 ex
  rw [at_top q 8, ← into]
  refine ⟨target 8 (by decide), ?_⟩
  change CheckedArrives p ⟨_, _, storeLE 8 _ (dst + 8) _⟩ _
  have mapped1 := mapped_store (off := 8) (n := 8) (v := readLE m (src + 8) 8) safe (by decide)
    mapped0
  rv_window mapped1 ex
  rw [at_top q 16, ← into]
  refine ⟨target 16 (by decide), ?_⟩
  change CheckedArrives p ⟨_, _, storeLE 8 _ (dst + 16) _⟩ _
  have mapped2 := mapped_store (off := 16) (n := 8) (v := readLE m (src + 16) 8) safe (by decide)
    mapped1
  rv_window mapped2 ex
  have still : readLE (storeLE 8 (storeLE 8 (storeLE 8 m (st + 8) (word k + 1)) (dst + 8)
      (readLE m (src + 8) 8)) (dst + 16) (readLE m (src + 16) 8)) btcdRV64Barrier 4 = 0 := by
    rw [← off, ← lengthAway.read_store m (word k + 1)]
    exact Framed.write (off := 16) (by decide)
      (Framed.write (off := 8) (by decide) fun _ _ _ => rfl) _ _ away
  change DataAccess p.readable btcdRV64Barrier 4 ∧ CheckedArrives p
    ⟨if decide (BitVec.zeroExtend 64 (readLE _ btcdRV64Barrier 4) = 0) = true then _ else _, _, _⟩ _
  refine ⟨flag, ?_⟩
  rw [still]
  rw [ite_eq_left (by decide)]
  change CheckedArrives p ⟨btcdRV64SetStackBase + 64, _, _⟩ _
  have mapped3 := mapped_store (off := 0) (n := 8) (v := readLE m src 8) safe (by decide) mapped2
  rw [plus_zero] at mapped3
  rv_window mapped2 ex
  have top : 24 * (word k + 1) + (-24 + q) = dst := by
    have eq := at_top q 0 k
    rw [plus_zero, plus_zero, ← into] at eq
    exact eq
  rw [top]
  refine ⟨zero (P := fun a => DataAccess _ a 8) (target 0 (by decide)), ?_⟩
  change CheckedArrives p ⟨_, _, storeLE 8 _ dst _⟩ _
  rv_window mapped3 ex
  have next : word k + 1 = word (k + 1) := by rw [word, word, BitVec.ofNat_add]; rfl
  rw [size, i, next, fillTest lt small]
  refine ⟨_, .refl, rfl, rfl, size, ptr, from_, rfl, rfl, ?_⟩
  rfl

/-- The first `k` headers are in place. -/
def Placed (m0 m : Memory) (q data : Word) (k : Nat) : Prop :=
  ∀ j, j < k → ∀ x ∈ [(0 : Word), 8, 16],
    readLE m (q + word (24 * j) + x) 8 = readLE m0 (data + word (24 * j) + x) 8

/-- Only the array and the length of the stack change. -/
def Filled (m0 m : Memory) (st q : Word) (n : Nat) : Prop :=
  ∀ a j, DisjointRead q (24 * n) a j → DisjointRead (st + 8) 8 a j → readLE m a j = readLE m0 a j

/-- The loop pushes the remaining headers. -/
theorem fills (few : n < 2 ^ 31) (room : n ≤ cap.toNat)
    (ex : TextAccess p btcdRV64SetStackBase btcdRV64SetStack.size)
    (record : ∀ x ∈ [0, 8, 16], DataAccess p.readable (st + x) 8)
    (own : DataAccess p.writable (st + 8) 8)
    (fields : readLE m0 st 8 = q ∧ readLE m0 (st + 16) 8 = cap)
    (flag : DataAccess p.readable btcdRV64Barrier 4) (off : readLE m0 btcdRV64Barrier 4 = 0)
    (source : Span p.readable data (24 * n)) (sourceAligned : data.toNat % 8 = 0)
    (target : Span p.writable q (24 * n)) (targetAligned : q.toNat % 8 = 0)
    (code : DisjointRead q (24 * n) btcdRV64SetStackBase btcdRV64SetStack.size ∧
      DisjointRead (st + 8) 8 btcdRV64SetStackBase btcdRV64SetStack.size)
    (barrier : DisjointRead q (24 * n) btcdRV64Barrier 4 ∧
      DisjointRead (st + 8) 8 btcdRV64Barrier 4)
    (header : DisjointRead q (24 * n) st 24)
    (apart : DisjointRead q (24 * n) data (24 * n) ∧ DisjointRead (st + 8) 8 data (24 * n))
    (todo : Nat) :
    ∀ (k : Nat) (r : Nat → Word) (m : Memory), k + todo = n →
      Mapped btcdRV64SetStackBase btcdRV64SetStack m → r 6 = st → r 5 = word n →
      r 8 = word k → r 7 = data → readLE m (st + 8) 8 = word k → Filled m0 m st q n →
      Placed m0 m q data k →
      CheckedArrives p ⟨fillTurn k n, r, m⟩ fun t => t.pc = btcdRV64SetStackBase + 240 ∧
        t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧ readLE t.mem (st + 8) 8 = word n ∧
        Filled m0 t.mem st q n ∧ Placed m0 t.mem q data n := by
  induction todo with
  | zero =>
    intro k r m sum _ _ _ _ _ length frame done
    obtain rfl : k = n := by omega
    exact ⟨_, .refl, by simp [fillTurn], rfl, rfl, length, frame, done⟩
  | succ todo ih =>
    intro k r m sum method ptr size i src length frame done
    have lt : k < n := by omega
    have fit : (word (24 * k)).toNat + 24 ≤ 24 * n := by
      rw [word, BitVec.toNat_ofNat]; omega
    have inside {a : Word} {j : Nat} (h : DisjointRead q (24 * n) a j) :
        DisjointRead (q + word (24 * k)) 24 a j := by
      have := h.storeField _ 24 fit
      rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
    have still {a : Word} {j : Nat} (one : DisjointRead (q + word (24 * k)) 24 a j)
        (two : DisjointRead (st + 8) 8 a j) :
        readLE (push m st (q + word (24 * k)) (data + word (24 * k)) k) a j = readLE m a j :=
      (put_frame _ _ _ _ a j one).trans (two.read_store _ _)
    have low : DisjointRead (st + 8) 8 st 8 := by
      simpa using DisjointRead.atOffsets st (dst := 8) (src := 0) (width := 8) (count := 8)
          (by decide)
    have high : DisjointRead (st + 8) 8 (st + 16) 8 := DisjointRead.atOffsets st (by decide)
    have h0 : DisjointRead q (24 * n) st 8 := by simpa using header.field 0 8 (by decide)
    have h16 : DisjointRead q (24 * n) (st + 16) 8 := header.field 16 8 (by decide)
    have h8 : DisjointRead q (24 * n) (st + 8) 8 := header.field 8 8 (by decide)
    rw [fillTurn, ite_eq_left lt]
    obtain ⟨⟨pc, r1, m1⟩, run, at_, sp, size1, ptr1, src1, i1, thread, mem⟩ :=
      fillRound method ex ptr size i src lt few room ((frame _ _ h0 low).trans fields.1) length
        ((frame _ _ h16 high).trans fields.2) rfl rfl flag
        ((frame _ _ barrier.1 barrier.2).trans off) (inside barrier.1) barrier.2 (inside code.1)
        code.2 (fun x mem => slot source sourceAligned lt few mem)
        (fun x mem => slot target targetAligned lt few mem) record own
    dsimp only at at_ sp size1 ptr1 src1 i1 thread mem
    subst pc m1
    have placed : Placed m0 (push m st (q + word (24 * k)) (data + word (24 * k)) k) q data
        (k + 1) := by
      intro j lt1 x mem
      have ⟨fit, _, _⟩ := small_x mem
      by_cases eq : j = k
      · subst eq
        rw [push, put_read _ _ _ _ mem]
        rw [cell mem]
        exact frame _ _ (apart.1.field _ 8 (by omega)) (apart.2.field _ 8 (by omega))
      refine (still (apart_cell (Ne.symm eq) lt (by omega) few mem) ?_).trans
        (done j (by omega) x mem)
      rw [cell mem]
      exact h8.flip.field _ 8 (by omega)
    obtain ⟨t, rest, pc, sp', thread', result⟩ :=
      ih (k + 1) r1 _ (by omega)
        ((put_frame _ _ _ _).mapped (inside code.1) (method.afterStore 8 _ code.2)) ptr1 size1 i1
            src1
        ((put_frame _ _ _ _ _ _ (inside h8)).trans (Scan.read_eight _ _ _))
        (fun a j one two => (still (inside one) two).trans (frame a j one two)) placed
    exact ⟨t, run.trans rest, pc, sp'.trans sp, thread'.trans thread, result⟩

end BtcLean.Impl.ISA.RV64.SavedStack
