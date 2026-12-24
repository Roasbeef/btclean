import BtcLean.Impl.ISA.RV64.VerifyScriptDeleteScan

/-!
  # Room for the unread suffix after a deletion

  After at least one match the routine appends the unread suffix. It
  keeps the result inline, keeps its buffer, grows the buffer or asks for
  a first one. These blocks differ from the ones inside the scan only in
  their addresses and in the registers that hold each value.

  Checked claims:
  * tailInline and tailExternal reach the final move with no call.
  * tailRealloc and tailMalloc pass the grown capacity to the allocator.
  * tailCopy moves the old inline bytes to the new buffer.
  * tailGrown and tailAdopt store the buffer and its capacity.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.ScriptDelete

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.SpendImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access)
open Tokenizer (word)
open Scan (Framed)
open KeyHash (deleteFrame codeObject codeCount read_storeWord)
open scoped KeyHash

set_option maxRecDepth 65536

variable {r q a : Nat → Word} {m : Memory} {size idx len n removed cap : Nat} {s t : State}

/-- The registers that the final append keeps across its library calls. -/
def Tail (r q : Nat → Word) (size idx n removed : Nat) : Prop :=
  (q 2 = deleteFrame ∧ q 3 = r 3 ∧ q 4 = r 4 ∧ q 24 = codeObject) ∧
    q 8 = codeAt size idx ∧ q 19 = word removed ∧ q 23 = codeAt size size ∧
    q 9 = word n ∧ q 18 = word n

/-- The routine is about to shift the empty suffix of its result. The
destination already has room for the unread bytes. -/
def AtFinal (r : Nat → Word) (size idx len n removed : Nat) (t : State) : Prop :=
  t.pc = coreRV64FindAndDeleteBase + 582 ∧ Tail r t.regs size idx n removed ∧
    t.regs 20 = resultData (len + n) + word len ∧
    t.regs 10 = resultData (len + n) + word len + word n ∧ t.regs 12 = 0

/-- The tail registers survive a library call. -/
theorem Tail.keep (h : Tail r q size idx n removed)
    (eq : ∀ j, j ∈ [2, 3, 4, 8, 9, 18, 19, 23, 24] → a j = q j) :
    Tail r a size idx n removed := by
  obtain ⟨⟨top, gp, tp, obj⟩, cur, found, stop, wide, low⟩ := h
  exact ⟨⟨(eq 2 (by decide)).trans top, (eq 3 (by decide)).trans gp,
    (eq 4 (by decide)).trans tp, (eq 24 (by decide)).trans obj⟩, (eq 8 (by decide)).trans cur,
    (eq 19 (by decide)).trans found, (eq 23 (by decide)).trans stop,
    (eq 9 (by decide)).trans wide, (eq 18 (by decide)).trans low⟩

/-- A nonzero number of matches selects the final append. -/
theorem Regs.tail (regs : Regs r q size idx len removed)
    (rest : q 9 = word n ∧ q 18 = word n) : Tail r q size idx n removed :=
  ⟨⟨regs.1.1.1, regs.1.1.2.1, regs.1.1.2.2.1, regs.1.1.2.2.2.2⟩, regs.1.2.1, regs.1.2.2.1,
      regs.1.2.2.2.2.1, rest⟩

/-- The count register is nonzero after a match. -/
theorem found_ne (pos : 0 < removed) (bound : removed ≤ 10000) : (word removed == 0) = false := by
  rw [beq_eq_false_iff_ne]
  intro eq
  have same := congrArg BitVec.toNat eq
  rw [word_toNat (by omega), show (0 : Word).toNat = 0 from rfl] at same
  omega

/-- The suffix fits into the inline result. -/
theorem tailInline
    (mapped : Text.Mapped coreRV64FindAndDeleteBase coreRV64FindAndDelete m)
    (ex : TextAccess permissions coreRV64FindAndDeleteBase coreRV64FindAndDelete.size)
    (regs : Tail r q size idx n removed) (old : q 22 = word len) (fit : len + n ≤ 28)
    (pos : 0 < removed) (few : removed ≤ 10000) :
    CheckedArrives permissions ⟨coreRV64FindAndDeleteBase + 536, q, m⟩ (fun t =>
      AtFinal r size idx len n removed t ∧ t.mem = m) := by
  have held := regs
  obtain ⟨⟨top, _⟩, _, found, _, _, low⟩ := held
  rv_window mapped ex
  rw [found, found_ne pos few, ite_eq_right (by decide)]
  rv_window mapped ex
  rw [old, word_toNat (by omega), show (28 : Word).toNat = 28 from rfl,
    ite_eq_right (by simp; omega)]
  rv_window mapped ex
  rw [old, low, word_add, Tokenizer.extend_small (by omega : len + n < 2 ^ 31),
    word_toNat (by omega), show (28 : Word).toNat = 28 from rfl, ite_eq_right (by simp; omega)]
  rv_block mapped 582
  rw [top, old, word_low (by omega), BitVec.sub_self]
  have at' : resultData (len + n) = resultObject := ite_eq_left fit
  refine ⟨_, .refl, ⟨rfl, ?_, ?_, ?_, rfl⟩, rfl⟩
  · simpa (config := { decide := true }) only [Tail, put_apply, ↓reduceIte] using regs
  · rw [at']
    exact (BitVec.add_assoc deleteFrame 72 (word len)).symm
  rw [at', ← low, BitVec.add_assoc]
  exact (BitVec.add_assoc deleteFrame 72 (word len + q 18)).symm

/-- The suffix fits into the current buffer. -/
theorem tailExternal
    (mapped : Text.Mapped coreRV64FindAndDeleteBase coreRV64FindAndDelete m)
    (ex : TextAccess permissions coreRV64FindAndDeleteBase coreRV64FindAndDelete.size)
    (regs : Tail r q size idx n removed) (old : q 22 = word (len + 29))
    (ptr : readLE m resultObject 8 = resultBuffer)
    (room : readLE m (deleteFrame + 80) 4 = word cap) (small : cap ≤ 15000)
    (large : 28 < len) (fit : len + n ≤ cap)
    (pos : 0 < removed) (few : removed ≤ 10000) :
    CheckedArrives permissions ⟨coreRV64FindAndDeleteBase + 536, q, m⟩ (fun t =>
      AtFinal r size idx len n removed t ∧ t.mem = m) := by
  have held := regs
  obtain ⟨⟨top, _⟩, _, found, _, _, low⟩ := held
  change readLE m (deleteFrame + 72) 8 = _ at ptr
  rv_window mapped ex
  rw [found, found_ne pos few, ite_eq_right (by decide)]
  rv_window mapped ex
  rw [old, word_toNat (by omega), show (28 : Word).toNat = 28 from rfl,
    ite_eq_left (by simp)]
  rv_window mapped ex
  rw [top, ptr, room]
  rw [old, low, unbias (by omega), word_add, Tokenizer.extend_small (by omega : cap < 2 ^ 31),
    Tokenizer.extend_small (by omega : len + n < 2 ^ 31), word_toNat (by omega),
    word_toNat (by omega), ite_eq_right (by simp; omega)]
  refine ⟨access (by decide), access (by decide), ?_⟩
  rv_window mapped ex
  have at' : resultData (len + n) = resultBuffer := ite_eq_right (by omega)
  rw [Tokenizer.extend_small (by omega : len < 2 ^ 31)]
  refine ⟨_, .refl, ⟨rfl, ?_, ?_, ?_, rfl⟩, rfl⟩
  · simpa (config := { decide := true }) only [Tail, put_apply, ↓reduceIte] using regs
  · rw [at']; rfl
  rw [at', BitVec.add_assoc, ← low]; rfl

/-- The routine has asked realloc for a larger buffer. -/
def AtTailRealloc (r : Nat → Word) (m : Memory) (size idx len n removed : Nat) (t : State) :
    Prop :=
  t.pc = reallocEntry ∧ t.regs 1 = coreRV64FindAndDeleteBase + 874 ∧
    t.regs 10 = resultBuffer ∧ t.regs 11 = word (grown (len + n)) ∧
    Tail r t.regs size idx n removed ∧ t.regs 22 = word (grown (len + n)) ∧
    t.regs 21 = word len ∧ t.mem = m

/-- A buffer without room for the suffix is passed to realloc. -/
theorem tailRealloc
    (mapped : Text.Mapped coreRV64FindAndDeleteBase coreRV64FindAndDelete m)
    (ex : TextAccess permissions coreRV64FindAndDeleteBase coreRV64FindAndDelete.size)
    (regs : Tail r q size idx n removed) (old : q 22 = word (len + 29))
    (ptr : readLE m resultObject 8 = resultBuffer)
    (room : readLE m (deleteFrame + 80) 4 = word cap)
    (large : 28 < len) (full : cap < len + n) (bound : len + n ≤ 10000)
    (pos : 0 < removed) (few : removed ≤ 10000) :
    CheckedArrives permissions ⟨coreRV64FindAndDeleteBase + 536, q, m⟩
      (AtTailRealloc r m size idx len n removed) := by
  have held := regs
  obtain ⟨⟨top, _⟩, _, found, _, _, low⟩ := held
  change readLE m (deleteFrame + 72) 8 = _ at ptr
  have size' : grown (len + n) < 2 ^ 31 := by unfold grown; omega
  have over : 28 < grown (len + n) := by unfold grown; omega
  rv_window mapped ex
  rw [found, found_ne pos few, ite_eq_right (by decide)]
  rv_window mapped ex
  rw [old, word_toNat (by omega), show (28 : Word).toNat = 28 from rfl,
    ite_eq_left (by simp)]
  rv_window mapped ex
  rw [top, ptr, room]
  refine ⟨access (by decide), access (by decide), ?_⟩
  rw [old, low, unbias (by omega), word_add, Tokenizer.extend_small (by omega : cap < 2 ^ 31),
    Tokenizer.extend_small (by omega : len + n < 2 ^ 31), word_toNat (by omega),
    word_toNat (by omega), ite_eq_left (by simp; omega)]
  rv_window mapped ex
  rw [BitVec.add_comm _ (word (len + n)), grown_word bound, Tokenizer.extend_small size',
    word_toNat (by omega), show (28 : Word).toNat = 28 from rfl, ite_eq_right (by simp; omega)]
  rv_window mapped ex
  rw [word_low (by omega)]
  rw [Tokenizer.extend_small (by omega : len < 2 ^ 31)]
  refine ⟨_, .refl, rfl, rfl, rfl, rfl, ?_, rfl, rfl, rfl⟩
  simpa (config := { decide := true }) only [Tail, put_apply, ↓reduceIte] using regs

/-- The routine has asked malloc for a first buffer. -/
def AtTailMalloc (r : Nat → Word) (m : Memory) (size idx len n removed : Nat) (t : State) :
    Prop :=
  t.pc = coreRV64MallocPLTBase ∧ t.regs 1 = coreRV64FindAndDeleteBase + 1010 ∧
    t.regs 10 = word (grown (len + n)) ∧ Tail r t.regs size idx n removed ∧
    t.regs 22 = word len ∧ t.regs 21 = word (grown (len + n)) ∧ t.mem = m

/-- An inline result without room asks for a first buffer. -/
theorem tailMalloc
    (mapped : Text.Mapped coreRV64FindAndDeleteBase coreRV64FindAndDelete m)
    (ex : TextAccess permissions coreRV64FindAndDeleteBase coreRV64FindAndDelete.size)
    (regs : Tail r q size idx n removed) (old : q 22 = word len)
    (small : len ≤ 28) (large : 28 < len + n) (bound : len + n ≤ 10000)
    (pos : 0 < removed) (few : removed ≤ 10000) :
    CheckedArrives permissions ⟨coreRV64FindAndDeleteBase + 536, q, m⟩
      (AtTailMalloc r m size idx len n removed) := by
  have held := regs
  obtain ⟨⟨top, _⟩, _, found, _, _, low⟩ := held
  have size' : grown (len + n) < 2 ^ 31 := by unfold grown; omega
  have over : 28 < grown (len + n) := by unfold grown; omega
  rv_window mapped ex
  rw [found, found_ne pos few, ite_eq_right (by decide)]
  rv_window mapped ex
  rw [old, word_toNat (by omega), show (28 : Word).toNat = 28 from rfl,
    ite_eq_right (by simp; omega)]
  rv_window mapped ex
  rw [old, low, word_add, Tokenizer.extend_small (by omega : len + n < 2 ^ 31),
    word_toNat (by omega), show (28 : Word).toNat = 28 from rfl, ite_eq_left (by simp; omega)]
  rv_window mapped ex
  rw [BitVec.add_comm _ (word (len + n)), grown_word bound, Tokenizer.extend_small size',
    word_toNat (by omega), show (28 : Word).toNat = 28 from rfl, ite_eq_right (by simp; omega)]
  rv_window mapped ex
  rw [word_low (by omega)]
  refine ⟨_, .refl, rfl, rfl, rfl, ?_, old, rfl, rfl⟩
  simpa (config := { decide := true }) only [Tail, put_apply, ↓reduceIte] using regs

/-- The routine has asked for its old inline bytes to be copied. -/
def AtTailCopy (r : Nat → Word) (m : Memory) (size idx len n removed cap : Nat) (t : State) :
    Prop :=
  t.pc = coreRV64MemcpyPLTBase ∧ t.regs 1 = coreRV64FindAndDeleteBase + 1034 ∧
    t.regs 10 = resultBuffer ∧ t.regs 11 = resultObject ∧ t.regs 12 = word len ∧
    Tail r t.regs size idx n removed ∧ t.regs 20 = resultBuffer ∧ t.regs 22 = word len ∧
    t.regs 25 = word len ∧ t.regs 21 = word cap ∧ t.mem = m

/-- A non-null buffer becomes the destination of the old inline bytes. -/
theorem tailCopy
    (mapped : Text.Mapped coreRV64FindAndDeleteBase coreRV64FindAndDelete m)
    (ex : TextAccess permissions coreRV64FindAndDeleteBase coreRV64FindAndDelete.size)
    (regs : Tail r q size idx n removed) (old : q 22 = word len) (ptr : q 10 = resultBuffer)
    (wide : q 21 = word cap) (small : len ≤ 28) :
    CheckedArrives permissions ⟨coreRV64FindAndDeleteBase + 1010, q, m⟩
      (AtTailCopy r m size idx len n removed cap) := by
  have top := regs.1.1
  rv_window mapped ex
  rw [ptr, ite_eq_right (by decide)]
  rv_window mapped ex
  rw [old, top, word_low (by omega)]
  refine ⟨_, .refl, rfl, rfl, ptr, rfl, rfl, ?_, rfl, old, rfl, wide, rfl⟩
  simpa (config := { decide := true }) only [Tail, put_apply, ↓reduceIte] using regs

/-- What both allocating branches leave in the result object. -/
def Adopted (r : Nat → Word) (m : Memory) (size idx len n removed cap : Nat) (t : State) : Prop :=
  AtFinal r size idx len n removed t ∧ readLE t.mem resultObject 8 = resultBuffer ∧
    readLE t.mem (deleteFrame + 80) 4 = word cap ∧
    readLE t.mem (deleteFrame + 100) 4 = word (len + 29) ∧ Framed m t.mem resultObject 32

/-- A non-null reply replaces the pointer and the capacity. -/
theorem tailGrown
    (mapped : Text.Mapped coreRV64FindAndDeleteBase coreRV64FindAndDelete m)
    (ex : TextAccess permissions coreRV64FindAndDeleteBase coreRV64FindAndDelete.size)
    (regs : Tail r q size idx n removed) (ptr : q 10 = resultBuffer)
    (wide : q 22 = word cap) (used : q 21 = word len)
    (count : readLE m (deleteFrame + 100) 4 = word (len + 29)) (large : 28 < len)
    (bound : cap ≤ 15000) :
    CheckedArrives permissions ⟨coreRV64FindAndDeleteBase + 874, q, m⟩
      (Adopted r m size idx len n removed cap) := by
  have top := regs.1.1
  have low := regs.2.2.2.2.2
  rv_window mapped ex
  rv_stores mapped ex as moved with [top]
  rw [ptr, ite_eq_right (by decide)]
  rw [ptr] at moved
  rv_window moved ex
  rv_stores moved ex as stored with [top, wide]
  rv_window stored ex
  rw [ptr, used]
  have at' : resultData (len + n) = resultBuffer := ite_eq_right (by omega)
  refine ⟨_, .refl, ⟨rfl, ?_, ?_, ?_, rfl⟩, ?_, ?_, ?_, ?_⟩
  · simpa (config := { decide := true }) only [Tail, put_apply, ↓reduceIte] using regs
  · rw [at']; rfl
  · rw [at', ← low, BitVec.add_assoc]; rfl
  · change readLE _ (deleteFrame + 72) 8 = _
    simp (disch := decide) only [DisjointRead.read_field]
    exact readLE_store64 _ _ _
  · exact read_storeWord _ _ (by omega)
  · dsimp only
    simp (disch := decide) only [DisjointRead.read_field]
    exact count
  exact frameStore (off := 8) (by decide) (by decide)
    (frameStore (off := 0) (by decide) (by decide) fun _ _ _ => rfl)

/-- After the copy the object names the buffer, its capacity and the old size. -/
theorem tailAdopt
    (mapped : Text.Mapped coreRV64FindAndDeleteBase coreRV64FindAndDelete m)
    (ex : TextAccess permissions coreRV64FindAndDeleteBase coreRV64FindAndDelete.size)
    (regs : Tail r q size idx n removed) (ptr : q 20 = resultBuffer) (old : q 22 = word len)
    (used : q 25 = word len) (wide : q 21 = word cap) (small : len ≤ 28)
    (large : 28 < len + n) (bound : cap ≤ 15000) :
    CheckedArrives permissions ⟨coreRV64FindAndDeleteBase + 1034, q, m⟩
      (Adopted r m size idx len n removed cap) := by
  have top := regs.1.1
  have low := regs.2.2.2.2.2
  rv_window mapped ex
  rv_stores mapped ex as stored with [top]
  rv_window stored ex
  rw [old, ptr, used, wide, show word len + 29 = word (len + 29) from word_add len 29,
    Tokenizer.extend_small (by omega : len + 29 < 2 ^ 31)]
  have at' : resultData (len + n) = resultBuffer := ite_eq_right (by omega)
  refine ⟨_, .refl, ⟨rfl, ?_, ?_, ?_, rfl⟩, ?_, ?_, ?_, ?_⟩
  · simpa (config := { decide := true }) only [Tail, put_apply, ↓reduceIte] using regs
  · rw [at']; rfl
  · rw [at', ← low, BitVec.add_assoc]; rfl
  · change readLE _ (deleteFrame + 72) 8 = _
    simp (disch := decide) only [DisjointRead.read_field]
    exact readLE_store64 _ _ _
  · dsimp only
    simp (disch := decide) only [DisjointRead.read_field]
    exact read_storeWord _ _ (by omega)
  · exact read_storeWord _ _ (by omega)
  exact frameStore (off := 28) (by decide) (by decide) (frameStore (off := 8) (by decide)
    (by decide) (frameStore (off := 0) (by decide) (by decide) fun _ _ _ => rfl))

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.ScriptDelete
