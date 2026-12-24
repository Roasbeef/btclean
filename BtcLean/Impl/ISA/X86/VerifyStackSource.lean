import BtcLean.Impl.ISA.RV64.VerifyStackItem
import BtcLean.Impl.ISA.X86.VerifyStackPool

/-!
  # One item of the original x86-64 stack

  The copy loop reads a header and its payload from the pool. The item may
  be empty, in which case all three pointers are null.

  Checked claims:
  * The caller, the code and the pool stay intact in each iteration.
  * An item that starts in the pool can be read after earlier iterations.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.StackBackup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged (backup)
open BtcLean.Impl.ISA.RV64.VerifySplitFixture.StackBackup (cell area place cell_toNat area_toNat)
open VerifyWitness (sp)

set_option maxRecDepth 65536

variable {m out heap : Memory} {src buf a : Word} {i j n : Nat} {xs : List UInt8}

/-- The pool of the unlocking script holds these bytes. -/
def InPool (a : Word) (n : Nat) : Prop := 0x4000000 ≤ a.toNat ∧ a.toNat + n ≤ 0x4300000

/-- A header of the original stack with its payload. -/
structure SourceItem (m : Memory) (src buf : Word) (xs : List UInt8) : Prop where
  /-- The header lies in the pool. -/
  header : InPool src 24
  /-- A stack item has at most 520 bytes. -/
  bound : xs.length ≤ 520
  /-- The payload lies in the pool. -/
  bytes : xs ≠ [] → InPool buf xs.length
  /-- An empty vector has null pointers. -/
  null : xs = [] → buf = 0
  /-- The header describes the payload without spare capacity. -/
  holds : Output.Holds m src buf (buf + word xs.length) xs

/-- One iteration may change its own header, its own payload and the
verifier's single CALL slot. -/
def Kept (i : Nat) (m out : Memory) : Prop :=
  ∀ a n, Span (occupied (area i)) a n → DisjointRead (sp + 1864#64) 8 a n →
    DisjointRead (cell i) 24 a n → readLE out a n = readLE m a n

/-- Consecutive operations of one iteration preserve the same reads. -/
theorem Kept.trans (left : Kept i m heap) (right : Kept i heap out) : Kept i m out :=
  fun _ _ span link dst => (right _ _ span link dst).trans (left _ _ span link dst)

/-- Pool data is protected in every iteration. -/
theorem InPool.span (h : InPool a n) (legal : i < 1000) : Span (occupied (area i)) a n := by
  have eq := area_toNat legal.le
  apply RV64.EngineWitness.interval (h.2.trans (by decide))
  intro x _ upper
  exact .inl (by have := h.2; omega)

/-- The caller, the code and the scripts are protected in every iteration. -/
theorem initial (h : Span live a n) (legal : i < 1000) : Span (occupied (area i)) a n :=
  h.mono fun x low => .inl (by
    have eq := area_toNat legal.le
    have := lower x low
    omega)

/-- Every header of the copy is protected from the payload calls. -/
theorem headerLive (legal : i < 1000) (other : j < 1000) :
    Span (occupied (area i)) (cell j) 24 := by
  have one := area_toNat legal.le
  have two := cell_toNat other.le
  apply RV64.EngineWitness.interval (by omega)
  intro x _ upper
  exact .inl (by omega)

/-- Later payload calls protect the earlier payloads. -/
theorem areaLive (legal : i < 1000) (lt : j < i) (bound : n ≤ 520) :
    Span (occupied (area i)) (area j) n := by
  have one := area_toNat legal.le
  have two := area_toNat (i := j) (by omega)
  apply RV64.EngineWitness.interval (by omega)
  intro x _ upper
  exact .inl (by omega)

/-- The CALL slot does not meet anything above the caller. -/
theorem linkApart (start : 0x4000000 ≤ a.toNat) (fits : a.toNat + n ≤ 2 ^ 64) :
    DisjointRead (sp + 1864#64) 8 a n :=
  separate (by decide) fits (.inl (le_trans (by decide) start))

/-- No header of the copy meets data that ends before the region. -/
theorem cellAway (legal : i < 1000) (early : a.toNat + n ≤ 0x4300000) :
    DisjointRead (cell i) 24 a n := by
  have eq := cell_toNat legal.le
  exact separate (by omega) (early.trans (by decide)) (.inr (by omega))

/-- No header of the copy meets the caller, the code or the scripts. -/
theorem cellInitial (legal : i < 1000) (low : a.toNat + n ≤ 0x4000000) :
    DisjointRead (cell i) 24 a n := cellAway legal (low.trans (by decide))

/-- The loop keeps every read of the pool. -/
theorem Kept.pool (h : Kept i m out) (legal : i < 1000) (at' : InPool a n) :
    readLE out a n = readLE m a n :=
  h _ _ (at'.span legal) (linkApart at'.1 (at'.2.trans (by decide))) (cellAway legal at'.2)

/-- The loop keeps every read of the caller except its CALL slot. -/
theorem Kept.low (h : Kept i m out) (legal : i < 1000) (low : a.toNat + n ≤ 0x4000000)
    (gap : DisjointRead (sp + 1864#64) 8 a n) : readLE out a n = readLE m a n :=
  h _ _ (initial (held low) legal) gap (cellInitial legal low)

/-- The loop keeps the linked images. -/
theorem Kept.mapped {code : Array (BitVec 8)} (h : Kept i m out) (legal : i < 1000)
    (low : a.toNat + code.size ≤ 0x4000000) (above : 0x2a000 ≤ a.toNat)
    (image : Mapped a code m) : Mapped a code out := by
  intro j hj
  rw [← image j hj]
  have fit : (a + BitVec.ofNat 64 j).toNat = a.toNat + j := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have eq := h.low (a := a + BitVec.ofNat 64 j) (n := 1) legal (by omega)
    (separate (by decide) (by omega) (.inl (le_trans (by decide) (above.trans (by omega)))))
  rw [Btcd.RiscV.readByte, Btcd.RiscV.readByte] at eq
  simpa [BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) eq

/-- A field of pool data lies in the pool. -/
theorem InPool.field {k : Nat} (h : InPool a n) (j : Nat) (fits : j + k ≤ n) :
    InPool (a + word j) k := by
  unfold InPool at h ⊢
  have eq : (a + word j).toNat = a.toNat + j := by
    rw [BitVec.toNat_add, word, BitVec.toNat_ofNat]
    omega
  omega

/-- An item of the original stack survives an iteration. -/
theorem SourceItem.after (item : SourceItem m src buf xs)
    (same : ∀ a n, InPool a n → readLE out a n = readLE m a n) : SourceItem out src buf xs := by
  refine { item with holds := ⟨item.holds.1.after fun k hk => same _ _ (item.header.field k hk),
    fun k hk => ?_⟩ }
  have full : xs ≠ [] := fun nil => by rw [nil] at hk; exact Nat.not_lt_zero _ hk
  have eq := same (buf + word k) 1 ((item.bytes full).field k hk)
  rw [Btcd.RiscV.readByte, Btcd.RiscV.readByte] at eq
  refine Eq.trans ?_ (item.holds.2 k hk)
  simpa [BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) eq

end BtcLean.Impl.ISA.X86.Verify.SequencePool.StackBackup
