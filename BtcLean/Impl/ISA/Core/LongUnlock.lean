import BtcLean.Impl.ISA.Core.LegacyLoader

/-!
  # An unlocking script of any size for the two Core callers

  The page of `SplitScript` holds 3840 bytes of script. A transaction in a
  block can carry an unlocking script of almost one MiB, and the rules refuse
  every script of more than 10,000 bytes. Here the object stays in that page
  and its bytes lie in their own area of one MiB behind the transaction.

  Checked claims:
  * The size, the pointer and the bytes are those of the script, for every
    script of at most one MiB.
  * All memory outside the page and the area stays as it was, in particular
    the locking script, the arguments of the checker and the transaction.
-/

namespace BtcLean.Impl.ISA.Core.LongUnlock

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Tokenizer (Keeps word)
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment)

variable {m : Memory} {bytes : List UInt8} {a x : Word} {n : Nat} {code : Array (BitVec 8)}

/-- The address of the script bytes. -/
def src : Word := 0x3500000

private def parts (bytes : List UInt8) : List Segment :=
  [.field 0x2000 src, .field 0x201c (word (bytes.length + 29)),
    .image src ((bytes.take 1048576).map UInt8.toBitVec).toArray]

/-- The memory with the object and the bytes of the unlocking script. -/
def install (m : Memory) (bytes : List UInt8) : Memory := Segment.loadWith m (parts bytes)

/-- The range misses the page of the object and the area of the bytes. -/
abbrev Away (a : Word) (n : Nat) : Prop :=
  a.toNat + n ≤ 2 ^ 64 ∧ (a.toNat + n ≤ 0x2000 ∨ 0x3000 ≤ a.toNat) ∧
    (a.toNat + n ≤ 0x3500000 ∨ 0x3600000 ≤ a.toNat)

/-- Every other byte stays. -/
theorem kept (away : Away x 1) : install m bytes x = m x := by
  obtain ⟨-, page, area⟩ := away
  refine Segment.outsideWith fun s mem => ?_
  simp only [parts, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl
  · rw [BitVec.toNat_sub, show (Segment.field 0x2000 src).start.toNat = 0x2000 from rfl]
    change 8 ≤ _
    omega
  · rw [BitVec.toNat_sub, show (Segment.field 0x201c (word (bytes.length + 29))).start.toNat =
      0x201c from rfl]
    change 8 ≤ _
    omega
  · rw [BitVec.toNat_sub, show (Segment.image src _).start.toNat = 0x3500000 from rfl]
    simp only [Segment.image, List.size_toArray, List.length_map, List.length_take]
    omega

private theorem inside (away : Away a n) {j : Nat} (lt : j < n) : Away (a + word j) 1 := by
  obtain ⟨fit, page, area⟩ := away
  have at_ : (a + word j).toNat = a.toNat + j := by
    rw [word, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  unfold Away
  rw [at_]
  omega

/-- Every other number stays. -/
theorem frame (away : Away a n) : readLE (install m bytes) a n = readLE m a n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have before : Away a n := by
      unfold Away at away ⊢
      omega
    have last := kept (m := m) (bytes := bytes) (inside away (Nat.lt_succ_self n))
    rw [word] at last
    rw [readLE, readLE, ih before, last]

/-- Every other image stays. -/
theorem mapped (away : Away a code.size) (image : Mapped a code m) :
    Mapped a code (install m bytes) :=
  fun j lt => (kept (inside away lt)).trans (image j lt)

/-- Another script object stays. -/
theorem storage {obj data : Word} (away : Away obj 32) (h : Storage m obj data n) :
    Storage (install m bytes) obj data n := by
  have end_ : (obj + 28).toNat = obj.toNat + 28 := by
    rw [BitVec.toNat_add, show (28 : Word).toNat = 28 from rfl]
    unfold Away at away
    omega
  have size : Away (obj + 28) 4 := by
    unfold Away at away ⊢
    rw [end_]
    omega
  have first : Away obj 8 := by
    unfold Away at away ⊢
    omega
  rwa [Storage, frame size, frame first]

/-- So do the bytes of another script. -/
theorem range {stop : Word} {other : List UInt8} (away : Away a other.length)
    (h : ScriptRange m a stop other) : ScriptRange (install m bytes) a stop other :=
  h.after fun _ lt => kept (inside away lt)

/-- The arguments of the checker and the transaction stay. -/
theorem keeps {before : Memory} (h : Keeps Legacy.region before m) :
    Keeps Legacy.region before (install m bytes) := fun x at_ => by
  refine (kept ?_).trans (h x at_)
  unfold Legacy.region at at_
  unfold Away
  omega

/-- The object and the bytes are there. -/
theorem script (m : Memory) (short : bytes.length ≤ 1048576) :
    Storage (install m bytes) 0x2000 src bytes.length ∧
      ScriptRange (install m bytes) src (src + word bytes.length) bytes := by
  have all : bytes.take 1048576 = bytes := List.take_of_length_le short
  have ok : Segment.ordered 0 (parts bytes) = true := by
    simp only [parts, all, Segment.ordered, Segment.field, Segment.image, List.size_toArray,
      List.length_map, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨by decide, by decide, ⟨by decide, ?_⟩, trivial⟩
    change 0x3500000 + bytes.length ≤ 2 ^ 64
    omega
  refine ⟨.inr ⟨SequenceScript.readSizeWith (i := 1) ok rfl (by omega),
      Segment.readFieldWith (i := 0) ok rfl⟩,
    ?_⟩
  refine ⟨?_, by omega, fun j lt => ?_⟩
  · rw [BitVec.toNat_add, word, BitVec.toNat_ofNat, show src.toNat = 0x3500000 from rfl]
    omega
  · have listed : (parts bytes)[2]? = some (.image src (bytes.map UInt8.toBitVec).toArray) := by
      rw [parts, all]
      rfl
    have seen := Segment.installedWith (fallback := m) ok (Segment.listed listed) j
      (by simpa [Segment.image] using lt)
    simpa [install, Segment.image, word, getElem!_pos, lt] using seen

end BtcLean.Impl.ISA.Core.LongUnlock
