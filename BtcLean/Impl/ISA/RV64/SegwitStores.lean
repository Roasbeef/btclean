import BtcLean.Impl.ISA.RV64.SegwitCalls
import BtcLean.Impl.ISA.RV64.SegwitPrologue

/-!
  # The field stores of the btcd BIP143 serializer on RV64

  The serializer stores an integer byte by byte into a scratch object before
  it writes the object. These blocks run from the end of one call to the
  first load of the next one.

  Checked claims:
  * The stored bytes are the little-endian bytes of the loaded field.
-/

namespace BtcLean.Impl.ISA.RV64.Segwit

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Segwit
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions} {H : GoHeap} {sp g tab d : Word} {depth : Nat} {I : Word → Prop}
  {start first m : Memory} {l : Fields} {cost : Nat} {msg : List UInt8} {r : Nat → Word}
  {o tx row x b1 b2 b3 : Word}

private theorem byte_store (m : Memory) (a v : Word) (x : Word) :
    storeLE 1 m a v x = if x = a then v.truncate 8 else m x := by
  unfold storeLE
  by_cases same : x = a
  · simp [same]
  have far : ¬(x - a).toNat < 1 := by
    intro near
    have zero : x - a = 0 := BitVec.eq_of_toNat_eq (by simpa using near)
    exact same (by simpa using BitVec.sub_eq_iff_eq_add.mp zero)
  rw [ite_eq_right same]
  exact ite_eq_right far

/-- Byte stores at consecutive addresses, lowest byte first. -/
def spill (m : Memory) (o : Word) : List Word → Memory
  | [] => m
  | b :: bs => spill (storeLE 1 m o b) (o + 1) bs

/-- Stores of the bytes of one integer make one wide store. -/
theorem spill_word (m : Memory) (o x : Word) (n : Nat) (bs : List Word) (len : bs.length = n)
    (small : n ≤ 8)
    (bytes : ∀ i (hi : i < bs.length), bs[i].truncate 8 = (x >>> (8 * i)).truncate 8) :
    spill m o bs = storeLE n m o x := by
  have all : ∀ (bs : List Word) (m : Memory) (o a : Word), bs.length ≤ 8 → spill m o bs a =
      if h : (a - o).toNat < bs.length then bs[(a - o).toNat].truncate 8 else m a := by
    intro bs
    induction bs with
    | nil => intro m o a _; rfl
    | cons b bs ih =>
      intro m o a small
      simp only [List.length_cons] at small
      rw [spill, ih _ _ _ (by omega), byte_store]
      by_cases first : a = o
      · subst first
        have far : ¬(a - (a + 1)).toNat < bs.length := by
          rw [← BitVec.sub_sub, BitVec.sub_self]
          change ¬(18446744073709551615 : Nat) < _
          omega
        have zero : (a - a).toNat = 0 := by rw [BitVec.sub_self]; rfl
        rw [dite_eq_right far, ite_eq_left rfl, dite_eq_left (by simp)]
        simp only [zero, List.getElem_cons_zero]
      have step : (a - o).toNat = (a - (o + 1)).toNat + 1 := by
        have ne : a - o ≠ 0 := fun h => first (by simpa using BitVec.sub_eq_iff_eq_add.mp h)
        have pos : (a - o).toNat ≠ 0 := fun h => ne (BitVec.eq_of_toNat_eq (by simpa using h))
        rw [← BitVec.sub_sub]
        have le : (1 : Word) ≤ a - o := by
          change 1 ≤ (a - o).toNat
          omega
        rw [BitVec.toNat_sub_of_le le]
        change _ = _ - 1 + 1
        omega
      simp only [step, List.length_cons, Nat.add_lt_add_iff_right, List.getElem_cons_succ,
        ite_eq_right first]
  funext a
  rw [all bs m o a (by omega)]
  unfold storeLE
  by_cases inside : (a - o).toNat < bs.length
  · rw [dite_eq_left inside, bytes]
    exact (ite_eq_left (len ▸ inside)).symm
  rw [dite_eq_right inside]
  exact (ite_eq_right (len ▸ inside)).symm

/-- Four byte stores of one integer. -/
theorem spill4 {o x b0 b1 b2 b3 : Word} (h0 : b0.truncate 8 = x.truncate 8)
    (h1 : b1.truncate 8 = (x >>> 8).truncate 8) (h2 : b2.truncate 8 = (x >>> 16).truncate 8)
    (h3 : b3.truncate 8 = (x >>> 24).truncate 8) :
    storeLE 1 (storeLE 1 (storeLE 1 (storeLE 1 m o b0) (o + 1) b1) (o + 2) b2) (o + 3) b3 =
      storeLE 4 m o x := by
  have all := spill_word m o x 4 [b0, b1, b2, b3] rfl (by decide) fun i hi => by
    have small : i < 4 := hi
    interval_cases i
    exacts [by simpa using h0, h1, h2, h3]
  simp only [spill, BitVec.add_assoc] at all
  exact all

/-- Eight byte stores of one integer. -/
theorem spill8 {o x b0 b1 b2 b3 b4 b5 b6 b7 : Word} (h0 : b0.truncate 8 = x.truncate 8)
    (h1 : b1.truncate 8 = (x >>> 8).truncate 8) (h2 : b2.truncate 8 = (x >>> 16).truncate 8)
    (h3 : b3.truncate 8 = (x >>> 24).truncate 8) (h4 : b4.truncate 8 = (x >>> 32).truncate 8)
    (h5 : b5.truncate 8 = (x >>> 40).truncate 8) (h6 : b6.truncate 8 = (x >>> 48).truncate 8)
    (h7 : b7.truncate 8 = (x >>> 56).truncate 8) :
    storeLE 1 (storeLE 1 (storeLE 1 (storeLE 1 (storeLE 1 (storeLE 1 (storeLE 1 (storeLE 1 m o b0)
      (o + 1) b1) (o + 2) b2) (o + 3) b3) (o + 4) b4) (o + 5) b5) (o + 6) b6) (o + 7) b7 =
      storeLE 8 m o x := by
  have all := spill_word m o x 8 [b0, b1, b2, b3, b4, b5, b6, b7] rfl (by decide) fun i hi => by
    have small : i < 8 := hi
    interval_cases i
    exacts [by simpa using h0, h1, h2, h3, h4, h5, h6, h7]
  simp only [spill, BitVec.add_assoc] at all
  exact all

/-- One byte of an object can be written. -/
theorem byteAt {n : Nat} (own : Span p.writable o n) (k : Nat) (lt : k < n) :
    DataAccess p.writable (o + word k) 1 := ⟨Nat.mod_one _, own.field k 1 (by omega)⟩

/-- Save the scratch object. -/
theorem saveScratch (h : Seat p H sp g tab d depth I start first l cost msg m)
    (code : Linked p I start (here, btcdRV64WitnessSignatureHashFunc)) (stack : r 2 = sp) :
    CheckedArrives p ⟨here + 102, r, m⟩ (fun u =>
      u = ⟨here + 104, r, storeLE 8 m (sp + 184) (r 10)⟩) := by
  have text := code.now h.frame
  have ex := code.1
  dsimp only at text ex
  rv_window text ex
  rw [stack]
  exact ⟨h.grant (by decide), _, .refl, rfl⟩

/-- Store the version. -/
theorem storeVersion (h : Seat p H sp g tab d depth I start first l cost msg m)
    (code : Linked p I start (here, btcdRV64WitnessSignatureHashFunc))
    (stack : r 2 = sp) (txAt : readLE m (sp + 128) 8 = tx)
    (read : DataAccess p.readable tx 4) (own : Span p.writable (r 10) 4) :
    CheckedArrives p ⟨here + 104, r, m⟩ (fun u =>
      u.pc = here + 138 ∧ u.regs 2 = sp ∧ u.regs 27 = r 27 ∧ u.regs 10 = r 10 ∧ u.mem =
        storeLE 4 m (r 10) (readLE m tx 4)) := by
  have text := code.now h.frame
  have ex := code.1
  dsimp only at text ex
  rv_window text ex
  simp only [stack, txAt]
  refine ⟨h.get (by decide), read, putCode text ex (by simpa [word] using byteAt own 0 (by decide))
    fun text => ?_⟩
  rv_window text ex
  refine putCode text ex (byteAt own 1 (by decide)) fun text => ?_
  rv_window text ex
  refine putCode text ex (byteAt own 2 (by decide)) fun text => ?_
  rv_window text ex
  refine putCode text ex (byteAt own 3 (by decide)) fun text => ?_
  refine ⟨_, .refl, by dsimp only; decide, stack, rfl, rfl, ?_⟩
  exact spill4 (by bv_decide) (by bv_decide) (by bv_decide) (by bv_decide)

/-- Save the zero hash. -/
theorem saveZero (h : Seat p H sp g tab d depth I start first l cost msg m)
    (code : Linked p I start (here, btcdRV64WitnessSignatureHashFunc))
    (stack : r 2 = sp) :
    CheckedArrives p ⟨here + 168, r, m⟩ (fun u =>
      u = ⟨here + 170, r, storeLE 8 m (sp + 176) (r 10)⟩) := by
  have text := code.now h.frame
  have ex := code.1
  dsimp only at text ex
  rv_window text ex
  rw [stack]
  exact ⟨h.grant (by decide), _, .refl, rfl⟩

/-- Save the bit for ANYONECANPAY. -/
theorem storeFlag (h : Seat p H sp g tab d depth I start first l cost msg m)
    (code : Linked p I start (here, btcdRV64WitnessSignatureHashFunc))
    (stack : r 2 = sp) (typeAt : readLE m (sp + 56) 4 = x) :
    CheckedArrives p ⟨here + 170, r, m⟩ (fun u =>
      u.pc = here + 180 ∧ u.regs 2 = sp ∧ u.regs 27 = r 27 ∧ u.regs 10 = r 10 ∧
        u.regs 6 = x &&& 128 ∧ u.mem = storeLE 4 m (sp + 76) (x &&& 128)) := by
  have text := code.now h.frame
  have ex := code.1
  dsimp only at text ex
  rv_window text ex
  simp only [stack, typeAt]
  exact ⟨h.get (by decide), h.grant (by decide), _, .refl, by dsimp only; decide, stack, rfl, rfl,
    rfl, rfl⟩

/-- Store the output index of the signed input. -/
theorem storeVout (h : Seat p H sp g tab d depth I start first l cost msg m)
    (code : Linked p I start (here, btcdRV64WitnessSignatureHashFunc))
    (stack : r 2 = sp) (rowAt : readLE m (sp + 120) 8 = row)
    (read : DataAccess p.readable (row + 32) 4) (own : Span p.writable (r 10) 4) :
    CheckedArrives p ⟨here + 378, r, m⟩ (fun u =>
      u.pc = here + 414 ∧ u.regs 2 = sp ∧ u.regs 27 = r 27 ∧ u.regs 10 = r 10 ∧ u.mem =
        storeLE 4 m (r 10) (readLE m (row + 32) 4)) := by
  have text := code.now h.frame
  have ex := code.1
  dsimp only at text ex
  rv_window text ex
  simp only [stack, rowAt]
  refine ⟨h.get (by decide), read, putCode text ex (by simpa [word] using byteAt own 0 (by decide))
    fun text => ?_⟩
  rv_window text ex
  refine putCode text ex (byteAt own 1 (by decide)) fun text => ?_
  rv_window text ex
  refine putCode text ex (byteAt own 2 (by decide)) fun text => ?_
  rv_window text ex
  refine putCode text ex (byteAt own 3 (by decide)) fun text => ?_
  refine ⟨_, .refl, by dsimp only; decide, stack, rfl, rfl, ?_⟩
  exact spill4 (by bv_decide) (by bv_decide) (by bv_decide) (by bv_decide)

/-- Save the output mode, and the mode with its lowest bit set. -/
theorem storeMode (h : Seat p H sp g tab d depth I start first l cost msg m)
    (code : Linked p I start (here, btcdRV64WitnessSignatureHashFunc))
    (stack : r 2 = sp) (typeAt : readLE m (sp + 56) 4 = x) :
    CheckedArrives p ⟨here + 782, r, m⟩ (fun u =>
      u.pc = here + 798 ∧ u.regs 2 = sp ∧ u.regs 27 = r 27 ∧
        u.mem = storeLE 4 (storeLE 4 m (sp + 76) (x &&& 31)) (sp + 72) (x &&& 31 ||| 1)) := by
  have text := code.now h.frame
  have ex := code.1
  dsimp only at text ex
  rv_window text ex
  simp only [stack, typeAt]
  refine ⟨h.get (by decide), putCode text ex (h.grant (by decide)) fun text => ?_⟩
  rv_window text ex
  simp only [stack]
  exact ⟨h.grant (by decide), _, .refl, by dsimp only; decide, stack, rfl, rfl⟩

/-- Store the amount in the scratch object. -/
theorem storeAmount (h : Seat p H sp g tab d depth I start first l cost msg m)
    (code : Linked p I start (here, btcdRV64WitnessSignatureHashFunc))
    (stack : r 2 = sp) (amountAt : readLE m (sp + 104) 8 = x) (cellAt : readLE m (sp + 184) 8 = o)
    (own : Span p.writable o 8) :
    CheckedArrives p ⟨here + 798, r, m⟩ (fun u =>
      u.pc = here + 864 ∧ u.regs 2 = sp ∧ u.regs 27 = r 27 ∧ u.regs 11 = o ∧
        u.mem = storeLE 8 m o x) := by
  have text := code.now h.frame
  have ex := code.1
  dsimp only at text ex
  rv_window text ex
  simp only [stack, amountAt, cellAt]
  refine ⟨h.get (by decide), h.get (by decide),
    putCode text ex (by simpa [word] using byteAt own 0 (by decide)) fun text => ?_⟩
  rv_window text ex
  refine putCode text ex (byteAt own 1 (by decide)) fun text => ?_
  rv_window text ex
  refine putCode text ex (byteAt own 2 (by decide)) fun text => ?_
  rv_window text ex
  refine putCode text ex (byteAt own 3 (by decide)) fun text => ?_
  rv_window text ex
  refine putCode text ex (byteAt own 4 (by decide)) fun text => ?_
  rv_window text ex
  refine putCode text ex (byteAt own 5 (by decide)) fun text => ?_
  rv_window text ex
  refine putCode text ex (byteAt own 6 (by decide)) fun text => ?_
  rv_window text ex
  refine putCode text ex (byteAt own 7 (by decide)) fun text => ?_
  refine ⟨_, .refl, by dsimp only; decide, stack, rfl, rfl, ?_⟩
  exact spill8 rfl rfl rfl rfl rfl rfl rfl rfl

/-- Store the sequence of the signed input in the scratch object. -/
theorem storeSequence (h : Seat p H sp g tab d depth I start first l cost msg m)
    (code : Linked p I start (here, btcdRV64WitnessSignatureHashFunc))
    (stack : r 2 = sp) (rowAt : readLE m (sp + 120) 8 = row) (cellAt : readLE m (sp + 184) 8 = o)
    (read : DataAccess p.readable (row + 88) 4) (own : Span p.writable o 4) :
    CheckedArrives p ⟨here + 880, r, m⟩ (fun u =>
      u.pc = here + 916 ∧ u.regs 2 = sp ∧ u.regs 27 = r 27 ∧ u.regs 11 = o ∧
        u.mem = storeLE 4 m o (readLE m (row + 88) 4)) := by
  have text := code.now h.frame
  have ex := code.1
  dsimp only at text ex
  rv_window text ex
  simp only [stack, rowAt, cellAt]
  refine ⟨h.get (by decide), read, h.get (by decide),
    putCode text ex (by simpa [word] using byteAt own 0 (by decide)) fun text => ?_⟩
  rv_window text ex
  refine putCode text ex (byteAt own 1 (by decide)) fun text => ?_
  rv_window text ex
  refine putCode text ex (byteAt own 2 (by decide)) fun text => ?_
  rv_window text ex
  refine putCode text ex (byteAt own 3 (by decide)) fun text => ?_
  refine ⟨_, .refl, by dsimp only; decide, stack, rfl, rfl, ?_⟩
  exact spill4 (by bv_decide) (by bv_decide) (by bv_decide) (by bv_decide)

/-- The high bits of a 32-bit word, as the instruction SRLIW computes them. -/
def high (x : Word) (k : Nat) : Word := BitVec.signExtend 64 (BitVec.truncate 32 x >>> k)

/-- Store the lock time in the scratch object, and save three bytes of the hash
type. -/
theorem storeLock (h : Seat p H sp g tab d depth I start first l cost msg m)
    (code : Linked p I start (here, btcdRV64WitnessSignatureHashFunc))
    (stack : r 2 = sp) (txAt : readLE m (sp + 128) 8 = tx) (typeAt : readLE m (sp + 56) 4 = x)
    (cellAt : readLE m (sp + 184) 8 = o) (read : DataAccess p.readable (tx + 56) 4)
    (own : Span p.writable o 4) (far1 : DisjointRead (sp + 68) 4 (sp + 184) 8)
    (far2 : DisjointRead (sp + 64) 4 (sp + 184) 8) (far3 : DisjointRead (sp + 60) 4 (sp + 184) 8) :
    CheckedArrives p ⟨here + 1158, r, m⟩ (fun u =>
      u.pc = here + 1216 ∧ u.regs 2 = sp ∧ u.regs 27 = r 27 ∧ u.regs 11 = o ∧ u.mem =
        storeLE 4 (storeLE 4 (storeLE 4 (storeLE 4 m (sp + 68) (high x 8)) (sp + 64) (high x 16))
          (sp + 60) (high x 24)) o (readLE m (tx + 56) 4)) := by
  have text := code.now h.frame
  have ex := code.1
  dsimp only at text ex
  rv_window text ex
  simp only [stack, txAt, typeAt]
  refine ⟨h.get (by decide), read, h.get (by decide),
    putCode text ex (h.grant (by decide)) fun text => ?_⟩
  rv_window text ex
  simp only [stack]
  refine putCode text ex (h.grant (by decide)) fun text => ?_
  rv_window text ex
  simp only [stack]
  refine putCode text ex (h.grant (by decide)) fun text => ?_
  have away {b : Word} (at_ : DisjointRead b 4 (sp + 184) 8) (q : Memory) (w : Word) :
      readLE (storeLE 4 q b w) (sp + 184) 8 = readLE q (sp + 184) 8 := at_.read_store q w
  have cell (w1 w2 w3 : Word) : readLE (storeLE 4 (storeLE 4 (storeLE 4 m (sp + 68) w1)
      (sp + 64) w2) (sp + 60) w3) (sp + 184) 8 = o :=
    (away far3 _ _).trans ((away far2 _ _).trans ((away far1 _ _).trans cellAt))
  rv_window text ex
  simp only [stack, cell]
  refine ⟨h.get (by decide), putCode text ex (by simpa [word] using byteAt own 0 (by decide))
    fun text => ?_⟩
  rv_window text ex
  refine putCode text ex (byteAt own 1 (by decide)) fun text => ?_
  rv_window text ex
  refine putCode text ex (byteAt own 2 (by decide)) fun text => ?_
  rv_window text ex
  refine putCode text ex (byteAt own 3 (by decide)) fun text => ?_
  refine ⟨_, .refl, by dsimp only; decide, stack, rfl, rfl, ?_⟩
  exact spill4 (by bv_decide) (by bv_decide) (by bv_decide) (by bv_decide)

/-- Store the hash type in the scratch object. -/
theorem storeType (h : Seat p H sp g tab d depth I start first l cost msg m)
    (code : Linked p I start (here, btcdRV64WitnessSignatureHashFunc))
    (stack : r 2 = sp) (typeAt : readLE m (sp + 56) 4 = x) (cellAt : readLE m (sp + 184) 8 = o)
    (byte1 : readLE m (sp + 68) 4 = b1) (byte2 : readLE m (sp + 64) 4 = b2)
    (byte3 : readLE m (sp + 60) 4 = b3) (own : Span p.writable o 4)
    (far1 : DisjointRead o 4 (sp + 68) 4) (far2 : DisjointRead o 4 (sp + 64) 4)
    (far3 : DisjointRead o 4 (sp + 60) 4) (same1 : b1.truncate 8 = (x >>> 8).truncate 8)
    (same2 : b2.truncate 8 = (x >>> 16).truncate 8)
    (same3 : b3.truncate 8 = (x >>> 24).truncate 8) :
    CheckedArrives p ⟨here + 1232, r, m⟩ (fun u =>
      u.pc = here + 1268 ∧ u.regs 2 = sp ∧ u.regs 27 = r 27 ∧ u.regs 11 = o ∧
        u.mem = storeLE 4 m o x) := by
  have text := code.now h.frame
  have ex := code.1
  dsimp only at text ex
  rv_window text ex
  simp only [stack, typeAt, cellAt]
  have keep {b : Word} (far : DisjointRead o 4 b 4) (q : Memory) (k : Nat) (lt : k < 4) (w : Word) :
      readLE (storeLE 1 q (o + word k) w) b 4 = readLE q b 4 :=
    ((far.flip.field k 1 (by omega)).flip).read_store q w
  have keep0 {b : Word} (far : DisjointRead o 4 b 4) (q : Memory) (w : Word) :
      readLE (storeLE 1 q o w) b 4 = readLE q b 4 := by
    simpa [word] using keep far q 0 (by decide) w
  refine ⟨h.get (by decide), h.get (by decide),
    putCode text ex (by simpa [word] using byteAt own 0 (by decide)) fun text => ?_⟩
  rv_window text ex
  simp only [stack, keep0 far1, byte1]
  refine ⟨h.get (by decide), putCode text ex (byteAt own 1 (by decide)) fun text => ?_⟩
  rv_window text ex
  have two : readLE (storeLE 1 (storeLE 1 m o x) (o + 1) b1) (sp + 64) 4 = b2 :=
    (keep far2 _ 1 (by decide) _).trans ((keep0 far2 _ _).trans byte2)
  simp only [stack, two]
  refine ⟨h.get (by decide), putCode text ex (byteAt own 2 (by decide)) fun text => ?_⟩
  rv_window text ex
  have three : readLE (storeLE 1 (storeLE 1 (storeLE 1 m o x) (o + 1) b1) (o + 2) b2)
      (sp + 60) 4 = b3 :=
    (keep far3 _ 2 (by decide) _).trans ((keep far3 _ 1 (by decide) _).trans
      ((keep0 far3 _ _).trans byte3))
  simp only [stack, three]
  refine ⟨h.get (by decide), putCode text ex (byteAt own 3 (by decide)) fun text => ?_⟩
  refine ⟨_, .refl, by dsimp only; decide, stack, rfl, rfl, ?_⟩
  exact spill4 rfl same1 same2 same3

end BtcLean.Impl.ISA.RV64.Segwit
