import BtcLean.Impl.ISA.RV64.VerifyScriptDeleteFit
import BtcLean.Impl.ISA.RV64.VerifyScriptCodeStart

/-!
  # Moving an inline result to the heap

  When the pending bytes no longer fit in 28 bytes, the scan asks malloc
  for half as much again as the new size. It copies the old inline bytes
  and then writes the pointer, the capacity and the tagged size.

  Checked claims:
  * The request is the new size plus half of it.
  * The object finally names the new buffer, its capacity and the old size.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.ScriptDelete

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access)
open Tokenizer (word)
open Scan (Framed)
open KeyHash (deleteFrame DeleteLive codeCount read_storeWord)
open scoped KeyHash

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m : Memory} {size idx len n removed cap total : Nat}
  {kept : List UInt8} {s t : State}

/-- The capacity that the scan requests for a result of this size. -/
def grown (total : Nat) : Nat := total + total / 2

/-- The 32-bit shift and addition compute the requested capacity. -/
theorem grown_word (bound : total ≤ 10000) :
    ((word total + ((word total).truncate 32 >>> 1).signExtend 64).truncate 32).signExtend 64 =
      (word (grown total) : Word) := by
  have half : (word total).truncate 32 >>> 1 = (word (total / 2)).truncate 32 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ushiftRight, word, BitVec.toNat_ofNat, BitVec.truncate,
      BitVec.toNat_setWidth, Nat.shiftRight_eq_div_pow]
    omega
  rw [half, Tokenizer.extend_small (by omega), word_add,
    Tokenizer.extend_small (by omega : total + total / 2 < 2 ^ 31), grown]

/-- A store at a named offset stays inside the frame that starts at another offset. -/
theorem frameStore {base p v off : Word} {heap : Memory} {width total : Nat}
    (place : p = base + off)
    (fits : off.toNat + width ≤ total) (prev : Framed m heap base total) :
    Framed m (storeLE width heap p v) base total :=
  place ▸ Framed.write fits prev

/-- The registers that the append keeps across its library calls. -/
def Pending (r q : Nat → Word) (size idx n removed : Nat) : Prop :=
  Cursors r q size idx removed ∧ q 18 = word n ∧ q 25 = word n ∧ q 27 = codeAt size (idx + n)

/-- The scan has asked malloc for a first buffer. -/
def AtMalloc (r : Nat → Word) (m : Memory) (size idx len n removed : Nat) (t : State) : Prop :=
  t.pc = coreRV64MallocPLTBase ∧ t.regs 1 = coreRV64FindAndDeleteBase + 490 ∧
    t.regs 10 = word (grown (len + n)) ∧ Pending r t.regs size idx n removed ∧
    t.regs 22 = word len ∧ readLE t.mem (deleteFrame + 16) 4 = word (grown (len + n)) ∧
    Framed m t.mem (deleteFrame + 16) 16

set_option maxHeartbeats 800000 in
-- Decode the checked block up to the linked malloc entry.
/-- The scan spills the capacity and passes it to malloc. -/
theorem askMalloc
    (mapped : Text.Mapped coreRV64FindAndDeleteBase coreRV64FindAndDelete m)
    (ex : TextAccess permissions coreRV64FindAndDeleteBase coreRV64FindAndDelete.size)
    (regs : Regs r q size idx len removed) (locals : Locals m size (idx + n))
    (small : len ≤ 28) (large : 28 < len + n) (bound : len + n ≤ 10000) :
    CheckedArrives permissions ⟨coreRV64FindAndDeleteBase + 114, q, m⟩
      (AtMalloc r m size idx len n removed) := by
  obtain ⟨cursors, old⟩ := regs
  have held := cursors
  obtain ⟨⟨top, _⟩, pos, _, cap, _⟩ := held
  obtain ⟨_, dst, it⟩ := locals
  rw [codeCount, ite_eq_left small] at old
  rv_window mapped ex
  rw [top, it, pos, codeAt_sub, old, word_add, cap,
    Tokenizer.extend_small (by omega : n + len < 2 ^ 31), word_toNat (by omega),
    show (28 : Word).toNat = 28 from rfl, ite_eq_left (by simp; omega)]
  refine ⟨access (by decide), ?_⟩
  have size' : grown (n + len) < 2 ^ 31 := by unfold grown; omega
  have over : 28 < grown (n + len) := by unfold grown; omega
  rv_window mapped ex
  rw [grown_word (by omega), Tokenizer.extend_small size', word_toNat (by omega), cap,
    show (28 : Word).toNat = 28 from rfl, ite_eq_right (by simp; omega)]
  rv_window mapped ex
  rv_stores mapped ex as saved with [top]
  rw [word_low (by omega), Tokenizer.extend_small (by omega : n < 2 ^ 31)]
  refine ⟨_, .refl, rfl, rfl, ?_, ⟨?_, rfl, rfl, rfl⟩, old, ?_, ?_⟩
  · rw [Nat.add_comm len n]; rfl
  · simpa (config := { decide := true }) only [Cursors, DeleteLive, put_apply, ↓reduceIte]
      using cursors
  · rw [Nat.add_comm len n]
    exact read_storeWord _ _ (by omega)
  exact frameStore (off := 0) (by decide) (by decide) fun _ _ _ => rfl

/-- The scan has asked for its old inline bytes to be copied. -/
def AtCopy (r : Nat → Word) (m : Memory) (size idx len n cap removed : Nat) (t : State) : Prop :=
  t.pc = coreRV64MemcpyPLTBase ∧ t.regs 1 = coreRV64FindAndDeleteBase + 518 ∧
    t.regs 10 = resultBuffer ∧ t.regs 11 = resultObject ∧ t.regs 12 = word len ∧
    Pending r t.regs size idx n removed ∧ t.regs 9 = resultBuffer ∧ t.regs 22 = word len ∧
    readLE t.mem (deleteFrame + 16) 8 = word len ∧
    readLE t.mem (deleteFrame + 24) 4 = word cap ∧ Framed m t.mem (deleteFrame + 16) 16

set_option maxHeartbeats 800000 in
-- Decode the checked block up to the linked memcpy entry.
/-- A non-null buffer becomes the destination of the old inline bytes. -/
theorem askCopy
    (mapped : Text.Mapped coreRV64FindAndDeleteBase coreRV64FindAndDelete m)
    (ex : TextAccess permissions coreRV64FindAndDeleteBase coreRV64FindAndDelete.size)
    (regs : Pending r q size idx n removed) (old : q 22 = word len) (ptr : q 10 = resultBuffer)
    (saved : readLE m (deleteFrame + 16) 4 = word cap) (small : len ≤ 28) (bound : cap ≤ 15000) :
    CheckedArrives permissions ⟨coreRV64FindAndDeleteBase + 490, q, m⟩
      (AtCopy r m size idx len n cap removed) := by
  obtain ⟨cursors, wide, low, next⟩ := regs
  have top := cursors.1.1
  rv_window mapped ex
  rw [top, saved, ptr, ite_eq_right (by decide), Tokenizer.extend_small (by omega : cap < 2 ^ 31)]
  refine ⟨access (by decide), ?_⟩
  rv_window mapped ex
  rv_stores mapped ex as stored with [top]
  rw [old, word_low (by omega)]
  refine ⟨_, .refl, rfl, rfl, ptr, rfl, rfl, ⟨?_, wide, low, next⟩, rfl, old, ?_, ?_, ?_⟩
  · simpa (config := { decide := true }) only [Cursors, DeleteLive, put_apply, ↓reduceIte]
      using cursors
  · exact readLE_store64 _ _ _
  · dsimp only
    simp (disch := decide) only [DisjointRead.read_field]
    exact read_storeWord _ _ (by omega)
  exact frameStore (off := 0) (by decide) (by decide)
    (frameStore (off := 8) (by decide) (by decide) fun _ _ _ => rfl)

set_option maxHeartbeats 800000 in
-- Decode four stores of different widths.
/-- After the copy the object names the buffer, its capacity and the
old size, and the scan is ready to append the pending bytes. -/
theorem adoptBuffer
    (mapped : Text.Mapped coreRV64FindAndDeleteBase coreRV64FindAndDelete m)
    (ex : TextAccess permissions coreRV64FindAndDeleteBase coreRV64FindAndDelete.size)
    (regs : Pending r q size idx n removed) (old : q 22 = word len) (ptr : q 9 = resultBuffer)
    (used : readLE m (deleteFrame + 16) 8 = word len)
    (saved : readLE m (deleteFrame + 24) 4 = word cap) (small : len ≤ 28) (bound : cap ≤ 15000)
    (large : 28 < len + n) :
    CheckedArrives permissions ⟨coreRV64FindAndDeleteBase + 518, q, m⟩ (fun t =>
      AtShift r size idx len n removed t ∧ readLE t.mem resultObject 8 = resultBuffer ∧
      readLE t.mem (deleteFrame + 80) 4 = word cap ∧
      readLE t.mem (deleteFrame + 100) 4 = word (len + 29) ∧
      Framed m t.mem resultObject 32) := by
  obtain ⟨cursors, wide, low, next⟩ := regs
  have top := cursors.1.1
  rv_window mapped ex
  rw [top, used, saved, Tokenizer.extend_small (by omega : cap < 2 ^ 31)]
  refine ⟨access (by decide), access (by decide), ?_⟩
  rv_stores mapped ex as stored with [top]
  rv_window stored ex
  rw [old, ptr, show word len + 29 = word (len + 29) from word_add len 29,
    Tokenizer.extend_small (by omega : len + 29 < 2 ^ 31), low]
  have at' : resultData (len + n) = resultBuffer := ite_eq_right (by omega)
  refine ⟨_, .refl, ⟨rfl, ?_, ?_, ?_, rfl, wide, low, next⟩, ?_, ?_, ?_, ?_⟩
  · simpa (config := { decide := true }) only [Cursors, DeleteLive, put_apply, ↓reduceIte]
      using cursors
  · rw [at']; rfl
  · rw [at', BitVec.add_assoc]; rfl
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
