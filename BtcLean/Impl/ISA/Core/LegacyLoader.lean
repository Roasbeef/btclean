import BtcLean.Impl.ISA.Core.LegacyImage
import BtcLean.Impl.ISA.Core.SplitScript
import BtcLean.Impl.ISA.Spend.TxOverlay

/-!
  # Loading Core's split caller over transaction memory

  The sequence loader owns each listed segment. Installing scriptSig
  replaces one page of that image. All other bytes retain the explicit
  fallback, including the checker arguments and the transaction when
  the loader segments avoid the two reserved intervals.

  Checked claims:
  * A zero fallback gives the original split caller.
  * Every listed field and image outside the scriptSig page is intact.
  * The script page and disjoint loader preserve the full legacy region.
-/

namespace BtcLean.Impl.ISA.Core.Legacy.Loader

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment)
open Tokenizer (Keeps word)

/-- The segment fits without wrapping and misses the checker arguments
and the transaction arena. -/
def clear (s : Segment) : Bool :=
  let start := s.start.toNat
  let stop := start + s.size
  decide (stop ≤ 2 ^ 64 ∧ (stop ≤ 0x4808 ∨ 0x4828 ≤ start) ∧
    (stop ≤ 0x2400000 ∨ 0x3500000 ≤ start))

/-- Load the sequence fixture over the fallback and install the unlocking page. -/
def memory (fallback : Memory) (segments : List Segment) (sig : List UInt8) : Memory :=
  SplitScript.install (Segment.loadWith fallback segments) sig

variable {segments : List Segment} {fallback : Memory} {sig pk : List UInt8}
  {a value : Word} {i : Nat} {code : Array (BitVec 8)}

/-- A zero fallback recovers the original split memory at every address. -/
theorem zero (segments : List Segment) (sig : List UInt8) :
    memory (fun _ => 0) segments sig = SplitScript.install (Segment.load segments) sig := by
  rw [memory, Segment.loadWith_zero]

/-- Checking the fixed segments on either side of the external locking
script suffices for every script within the size limit. -/
theorem clear_of_script (small : pk.length ≤ 10000) (before : (segments.take i).all clear)
    (atScript : segments[i]? = some (.image 0x10000 (pk.map UInt8.toBitVec).toArray))
    (after : (segments.drop (i + 1)).all clear) : segments.all clear = true := by
  obtain ⟨within, entry⟩ := List.getElem?_eq_some_iff.mp atScript
  rw [← List.take_append_drop i segments, List.drop_eq_getElem_cons within, entry,
    List.all_append, List.all_cons, before, after]
  simp only [Bool.true_and, Bool.and_true, clear, Segment.image, List.size_toArray,
    List.length_map, decide_eq_true_eq]
  rw [show (0x10000 : Word).toNat = 0x10000 from rfl]
  omega

/-- The listed loader segments and the scriptSig page preserve every
byte of the two reserved intervals in the fallback memory. -/
theorem keeps (available : segments.all clear = true) :
    Keeps region fallback (memory fallback segments sig) := by
  intro p inside
  unfold region at inside
  have page : ¬(p - 0x2000).toNat < 4096 := by
    rw [BitVec.toNat_sub, show (0x2000 : Word).toNat = 0x2000 from rfl]
    omega
  rw [memory, SplitScript.install, ite_eq_right page]
  apply Segment.outsideWith
  intro seg mem
  have ok := List.all_eq_true.mp available seg mem
  simp only [clear, decide_eq_true_eq] at ok
  rw [BitVec.toNat_sub]
  omega

/-- Any field outside the scriptSig page reads back its listed value. -/
theorem readField (ok : Segment.ordered 0 segments = true)
    (idx : segments[i]? = some (.field a value)) (gap : DisjointRead 0x2000 4096 a 8) :
    readLE (memory fallback segments sig) a 8 = value :=
  (SplitScript.frame _ _ _ _ gap).trans (Segment.readFieldWith ok idx)

/-- Any array outside the scriptSig page retains its original bytes. -/
theorem mapped (ok : Segment.ordered 0 segments = true)
    (idx : segments[i]? = some (.image a code)) (gap : DisjointRead 0x2000 4096 a code.size) :
    Text.Mapped a code (memory fallback segments sig) :=
  (SplitScript.frame _ _).mapped gap (Segment.mappedWith ok idx)

/-- A four-byte prevector size in the low half of a listed word
retains the value originally stored by the sequence loader. -/
theorem readSize {n : Nat} (ok : Segment.ordered 0 segments = true)
    (idx : segments[i]? = some (.field a (word n))) (fit : n < 2 ^ 32)
    (gap : DisjointRead 0x2000 4096 a 4) :
    readLE (memory fallback segments sig) a 4 = word n := by
  rw [memory, SplitScript.frame _ _ _ _ gap]
  apply Field.readNat _ fit
  intro j hj
  exact Segment.installedWith ok (Segment.listed idx) j (by
    change j < 8
    omega)

/-- The locking bytes remain at the advertised external address
after the separate unlocking page is installed. -/
theorem locking (ok : Segment.ordered 0 segments = true) (small : pk.length ≤ 10000)
    (idx : segments[i]? = some (.image 0x10000 (pk.map UInt8.toBitVec).toArray)) :
    ScriptRange (memory fallback segments sig) 0x10000 (0x10000 + word pk.length) pk := by
  have data := SequenceScript.script ok idx small (by decide)
  have range : DisjointRead 0x2000 4096 0x10000 (pk.map UInt8.toBitVec).toArray.size := by
    apply SplitScript.apart
    rw [List.size_toArray, List.length_map, show (0x10000 : Word).toNat = 0x10000 from rfl]
    omega
  apply data.after
  intro j hj
  have seen := mapped (fallback := fallback) (sig := sig) ok idx range j (by simpa using hj)
  exact seen.trans (Segment.mapped ok idx j (by simpa using hj)).symm

end BtcLean.Impl.ISA.Core.Legacy.Loader
