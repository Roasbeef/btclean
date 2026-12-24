import BtcLean.Impl.ISA.RV64.VerifyScriptDeleteService
import BtcLean.Impl.ISA.RV64.VerifyKeyHashDeletePattern

/-!
  # The FindAndDelete state for any script code

  The scan reads the script code, the encoded signature and its own
  partial result. Both the script code and the result can be stored
  inline or on the heap, independently of each other.

  Checked claims:
  * The scan keeps its cursors across updates of temporary registers.
  * Positions in a script code of at most 10,000 bytes have distinct addresses.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.ScriptDelete

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifyWitness (away)
open Tokenizer (word)
open Scan (Framed)
open KeyHash (deleteFrame deleteScratch DeleteLive ScriptImage StoredCode codeObject codeBuffer
  codeData codeCount PatternAt patternData)
open Core.SequencePool (signatureBuffer)

set_option maxRecDepth 65536

variable {r q a : Nat → Word} {m heap : Memory} {size idx len n removed cursor : Nat}
  {script code pattern kept : List UInt8} {data : Word}

/-- The first byte of a result of n bytes. -/
def resultData (n : Nat) : Word := if n ≤ 28 then resultObject else resultBuffer

/-- The address of byte i in a script code of the given size. -/
def codeAt (size i : Nat) : Word := codeData size + word i

/-- The first uncopied byte, the number of matches, the end of the
script code and three fixed arguments. -/
def Cursors (r q : Nat → Word) (size idx removed : Nat) : Prop :=
  DeleteLive r q ∧ q 8 = codeAt size idx ∧ q 19 = word removed ∧ q 20 = 28 ∧
    q 23 = codeAt size size ∧ q 26 = deleteFrame + 60

/-- The working registers also hold the tagged result size. -/
def Regs (r q : Nat → Word) (size idx len removed : Nat) : Prop :=
  Cursors r q size idx removed ∧ q 22 = word (codeCount len)

/-- The two spilled addresses and the cursor. -/
def Locals (m : Memory) (size cursor : Nat) : Prop :=
  readLE m (deleteFrame + 0) 8 = deleteFrame + 64 ∧
    readLE m (deleteFrame + 8) 8 = resultObject ∧
    readLE m (deleteFrame + 64) 8 = codeAt size cursor

/-- An external result has a pointer and a capacity that covers it. -/
def Allocated (m : Memory) (used : Nat) : Prop :=
  readLE m resultObject 8 = resultBuffer ∧
    ∃ cap, used ≤ cap ∧ cap ≤ 15000 ∧ readLE m (deleteFrame + 80) 4 = word cap

/-- The local result object holds exactly the bytes kept so far. -/
structure Kept (kept : List UInt8) (m : Memory) : Prop where
  /-- The tagged size selects inline or external storage. -/
  count : readLE m (deleteFrame + 100) 4 = word (codeCount kept.length)
  /-- A long result lives in the allocated buffer. -/
  external : 28 < kept.length → Allocated m kept.length
  /-- The selected storage contains the kept bytes. -/
  bytes : Core.ScriptRange m (resultData kept.length)
    (resultData kept.length + word kept.length) kept

/-- Both regions that the scan writes, including its reader's frame. -/
def Reads (m heap : Memory) : Prop :=
  ∀ a k, DisjointRead deleteScratch 336 a k → DisjointRead resultBuffer 15000 a k →
    readLE heap a k = readLE m a k

theorem Reads.refl : Reads m m := fun _ _ _ _ => rfl

theorem Reads.trans {final : Memory} (h : Reads m heap) (tail : Reads heap final) :
    Reads m final := fun a k x y => (tail a k x y).trans (h a k x y)

/-- Writes inside the frames alone satisfy the two-region bound. -/
theorem Reads.frame (h : Framed m heap deleteScratch 336) : Reads m heap :=
  fun a k x _ => h a k x

theorem codeData_toNat (size : Nat) :
    (codeData size).toNat = if size ≤ 28 then 30120 else 0x4700000 := by
  unfold codeData
  split <;> decide

theorem resultData_toNat (n : Nat) :
    (resultData n).toNat = if n ≤ 28 then 29912 else 0x4800000 := by
  unfold resultData
  split <;> decide

theorem codeAt_toNat (bound : size ≤ 10000) (le : idx ≤ size) :
    (codeAt size idx).toNat = (codeData size).toNat + idx := by
  have base := codeData_toNat size
  rw [codeAt, BitVec.toNat_add, word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := idx) (by omega),
    Nat.mod_eq_of_lt]
  split at base <;> omega

theorem codeAt_add (size i n : Nat) : codeAt size (i + n) = codeAt size i + word n := by
  simp only [codeAt, word, BitVec.ofNat_add, BitVec.add_assoc]

/-- The distance between two positions is a plain count. -/
theorem codeAt_sub (size i n : Nat) : codeAt size (i + n) - codeAt size i = word n := by
  rw [codeAt_add, BitVec.add_comm, BitVec.add_sub_cancel]

theorem word_add (i n : Nat) : word i + word n = word (i + n) :=
  (BitVec.ofNat_add _ _).symm

theorem word_toNat (small : n < 2 ^ 64) : (word n).toNat = n := by
  rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]

/-- Clearing the high half keeps a 32-bit count. -/
theorem word_low (small : n < 2 ^ 32) : word n <<< 32 >>> 32 = word n := by
  apply BitVec.eq_of_toNat_eq
  simp only [word, BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
    Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  omega

/-- The cursors survive any update of the other registers. -/
theorem Cursors.keep (h : Cursors r q size idx removed)
    (eq : ∀ j, j ∈ [2, 3, 4, 8, 19, 20, 21, 23, 24, 26] → a j = q j) :
    Cursors r a size idx removed := by
  obtain ⟨live, cur, found, cap, stop, op⟩ := h
  refine ⟨live.keep ?_, (eq 8 (by decide)).trans cur, (eq 19 (by decide)).trans found,
    (eq 20 (by decide)).trans cap, (eq 23 (by decide)).trans stop, (eq 26 (by decide)).trans op⟩
  intro j hj
  apply eq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj ⊢
  omega

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.ScriptDelete
