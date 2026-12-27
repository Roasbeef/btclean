import BtcLean.Impl.ISA.RV64.Chain.CopyLoop
import BtcLean.Impl.ISA.X86.Chain.OutsideCalls
import BtcLean.Impl.ISA.X86.Chain.Reached

/-!
  # A byte loop with any registers on x86-64

  Core has inline loops that copy a few bytes. A predicate says which registers point to the next
  byte.

  Checked claims:
  * `leads_byteLoop`: the loop copies the bytes and changes nothing else.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Frozen)
open BtcLean.Impl.ISA.RV64.Chain (Spells changes_copy changes_frozen
  changes_parts owned_slice part_slice shown_slice written_zero)
open BtcLean.Impl.ISA.Symbolic
open Wide

variable {p : Permissions} {lib : Library} {u : Nat → Word} {g : Flags} {fs d src head done : Word}
  {data : List UInt8} {start heap : Memory}

/-- The rounds from the byte `i` on. -/
private theorem loopRounds {R : Nat → (Nat → Word) → Prop} {i j : Nat}
    (more : i + (j + 1) = data.length)
    (round : ∀ i u g heap, i < data.length → Frozen (user p) start heap →
      Shown (reads p) 1 (src + BitVec.ofNat 64 i, 1) →
      Owned (reads p) (writes p) 1 (d + BitVec.ofNat 64 i, 1) → R i u →
      Leads p lib ⟨head, u, g, heap, fs⟩ fun t =>
        t.pc = (if i + 1 = data.length then done else head) ∧ t.fsBase = fs ∧
        Changes [(d + BitVec.ofNat 64 i, 1)] heap t.mem ∧
        readLE t.mem (d + BitVec.ofNat 64 i) 1 = readLE heap (src + BitVec.ofNat 64 i) 1 ∧
        R (i + 1) t.regs)
    (old : Frozen (user p) start heap) (source : Shown (reads p) 1 (src, data.length))
    (same : Spells src data heap) (gap : Apart (d, data.length) (src, data.length))
    (dst : Owned (reads p) (writes p) 1 (d, data.length)) (wrap : d.toNat + data.length < 2 ^ 64)
    (written : RV64.Chain.Written d data i heap) (now : R i u) :
    Leads p lib ⟨head, u, g, heap, fs⟩ (Reached done fs fun q out =>
      Changes [(d, data.length)] heap out ∧ Spells d data out ∧ R data.length q) := by
  induction j using Nat.strong_induction_on generalizing i u g heap with
  | _ j ih =>
  have to_ := owned_slice dst (o := i) (k := 1) (by omega)
  have part : Part (d + BitVec.ofNat 64 i, 1) (d, data.length) := part_slice (by omega)
  refine (round i u g heap (by omega) old (shown_slice source (by omega)) to_ now).bind ?_
  rintro ⟨pc, q, g, out, seg⟩ ⟨at_, tls, stores, read, now⟩
  dsimp only at at_ tls stores read now
  subst at_ tls
  have next := written.next (by omega) (by omega) same stores read
  have changes : Changes [(d, data.length)] heap out := changes_parts stores (by simpa using part)
  have still : Frozen (user p) heap out :=
    changes_frozen (p := user p) stores (by simpa using to_.write)
  by_cases last : i + 1 = data.length
  · rw [ite_eq_left last]
    rw [last] at next now
    exact reached ⟨changes, fun k lt => next k lt lt, now⟩
  · rw [ite_eq_right last]
    obtain ⟨j, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    refine (ih j (Nat.lt_succ_self j) (i := i + 1) (by omega) (old.trans still)
      (same.copied (changes_copy changes (by simpa using gap))) next now).mono ?_
    rintro t ⟨at_, tls, rest, all, last⟩
    exact ⟨at_, tls, changes.trans rest, all, last⟩

/-- The whole loop. The premise `round` is one round of the code at `head`, and `R i` says what the
registers are before the byte `i`. -/
theorem leads_byteLoop {R : Nat → (Nat → Word) → Prop} (some : 0 < data.length)
    (round : ∀ i u g heap, i < data.length → Frozen (user p) start heap →
      Shown (reads p) 1 (src + BitVec.ofNat 64 i, 1) →
      Owned (reads p) (writes p) 1 (d + BitVec.ofNat 64 i, 1) → R i u →
      Leads p lib ⟨head, u, g, heap, fs⟩ fun t =>
        t.pc = (if i + 1 = data.length then done else head) ∧ t.fsBase = fs ∧
        Changes [(d + BitVec.ofNat 64 i, 1)] heap t.mem ∧
        readLE t.mem (d + BitVec.ofNat 64 i) 1 = readLE heap (src + BitVec.ofNat 64 i) 1 ∧
        R (i + 1) t.regs)
    (source : Shown (reads p) 1 (src, data.length)) (same : Spells src data start)
    (gap : Apart (d, data.length) (src, data.length))
    (dst : Owned (reads p) (writes p) 1 (d, data.length)) (wrap : d.toNat + data.length < 2 ^ 64)
    (first : R 0 u) :
    Leads p lib ⟨head, u, g, start, fs⟩ (Reached done fs fun q out =>
      Changes [(d, data.length)] start out ∧ Spells d data out ∧ R data.length q) := by
  obtain ⟨j, more⟩ : ∃ j, 0 + (j + 1) = data.length := ⟨data.length - 1, by omega⟩
  exact loopRounds more round .refl source same gap dst wrap written_zero first

end BtcLean.Impl.ISA.X86.Chain
