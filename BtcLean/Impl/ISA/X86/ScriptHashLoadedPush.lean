import BtcLean.Impl.ISA.CorePushOnlyImages
import BtcLean.Impl.ISA.X86.VerifyUnlockFlagLoader

/-!
  # The code of IsPushOnly beside a loaded x86-64 spend

  The common image table does not list IsPushOnly. Its two functions lie in
  a gap of the table, so they can come from the memory of the caller.

  Checked claims:
  * The table leaves that gap free, for every script.
  * Both functions are mapped at their linked addresses.
  * The checker and the transaction are not changed.
-/

namespace BtcLean.Impl.ISA.X86.ScriptHash.Loaded

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE readByte DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment separate)
open BtcLean.Impl.ISA.Tokenizer (word)
open Verify.SequencePool (parts)
open Verify.SequencePool.KeyHash (flagMemory)

set_option maxRecDepth 65536

variable {m : Memory} {empty : Bool} {sig pk : List UInt8} {a : Word} {n : Nat}

/-- The two functions. -/
def pushParts : List Segment :=
  [.image coreAMD64IsPushOnlyFromBase coreAMD64IsPushOnlyFrom,
    .image coreAMD64IsPushOnlyBase coreAMD64IsPushOnly]

/-- A memory that also holds the two functions. -/
def pushed (m : Memory) : Memory := Segment.loadWith m pushParts

/-- A segment that leaves their addresses free. -/
private def besidePush (s : Segment) : Bool :=
  decide (s.start.toNat + s.size ≤ 0x836d60 ∨
    (0x836e42 ≤ s.start.toNat ∧ s.start.toNat + s.size ≤ 2 ^ 64))

/-- The image table leaves their addresses free. -/
private theorem spare (small : pk.length ≤ 10000) (s : Segment) (mem : s ∈ parts pk) :
    s.start.toNat + s.size ≤ 0x836d60 ∨
      (0x836e42 ≤ s.start.toNat ∧ s.start.toNat + s.size ≤ 2 ^ 64) := by
  have data : (parts pk)[7]? = some (.image 0x10000 (pk.map UInt8.toBitVec).toArray) := rfl
  obtain ⟨within, entry⟩ := List.getElem?_eq_some_iff.mp data
  have before : ((parts pk).take 7).all besidePush = true := by
    change ((parts []).take 7).all besidePush = true
    decide +kernel
  have after : ((parts pk).drop 8).all besidePush = true := by
    change ((parts []).drop 8).all besidePush = true
    decide +kernel
  have all : (parts pk).all besidePush = true := by
    rw [← List.take_append_drop 7 (parts pk), List.drop_eq_getElem_cons within, entry,
      List.all_append, List.all_cons, before, after]
    simp only [Bool.true_and, Bool.and_true, besidePush, Segment.image, List.size_toArray,
      List.length_map, decide_eq_true_eq]
    rw [show (0x10000 : Word).toNat = 0x10000 from rfl]
    omega
  exact of_decide_eq_true (List.all_eq_true.mp all s mem)

/-- The loader keeps the caller's bytes in the gap. -/
theorem flagMemory_spare (small : pk.length ≤ 10000) (lo : 0x836d60 ≤ a.toNat)
    (hi : a.toNat + n ≤ 0x836e42) :
    readLE (flagMemory m empty sig pk) a n = readLE m a n := by
  have page : DisjointRead 0x2000 4096 a n :=
    separate (by decide) (by omega) (.inl (by exact le_trans (by decide) lo))
  have header : DisjointRead Core.SequenceWitness.address 24 a n :=
    separate (by decide) (by omega) (.inl (le_trans (by decide) lo))
  exact ((Core.SplitScript.frame _ _ _ _ page).trans (Segment.outsideReadWith fun s mem =>
    separate (by rcases spare small s mem with h | h <;> omega) (by omega)
      (by rcases spare small s mem with h | h <;> omega))).trans
    (Core.SequenceWitness.frame m empty _ _ header)

/-- Both functions are mapped. -/
theorem pushed_code (small : pk.length ≤ 10000) :
    Mapped coreAMD64IsPushOnlyBase coreAMD64IsPushOnly (flagMemory (pushed m) empty sig pk) ∧
      Mapped coreAMD64IsPushOnlyFromBase coreAMD64IsPushOnlyFrom
        (flagMemory (pushed m) empty sig pk) := by
  have ordered : Segment.ordered 0 pushParts = true := by decide +kernel
  have carry {base : Word} {code : Array (BitVec 8)} (from_ : Mapped base code (pushed m))
      (lo : 0x836d60 ≤ base.toNat) (hi : base.toNat + code.size ≤ 0x836e42) :
      Mapped base code (flagMemory (pushed m) empty sig pk) := by
    intro i lt
    have at_ : (base + word i).toNat = base.toNat + i := by
      rw [word, BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    have same := flagMemory_spare (m := pushed m) (empty := empty) (sig := sig) (n := 1) small
      (a := base + word i) (by omega) (by omega)
    rw [readByte, readByte] at same
    refine Eq.trans ?_ (from_ i lt)
    simpa using congrArg (BitVec.truncate 8) same
  exact ⟨carry (Segment.mappedWith (i := 1) ordered rfl) (by decide) (by decide +kernel),
    carry (Segment.mappedWith (i := 0) ordered rfl) (by decide) (by decide +kernel)⟩

/-- Other addresses keep their bytes. -/
theorem pushed_other (side : a.toNat < 0x836d60 ∨ 0x836e42 ≤ a.toNat) : pushed m a = m a := by
  have same := Segment.outsideReadWith (fallback := m) (parts := pushParts) (x := a) (n := 1)
    fun s mem => by
      simp only [pushParts, List.mem_cons, List.not_mem_nil, or_false] at mem
      have := a.isLt
      rcases mem with rfl | rfl
      · refine separate (by decide +kernel) (by omega) ?_
        change 0x836d60 + 153 ≤ a.toNat ∨ a.toNat + 1 ≤ 0x836d60
        omega
      · refine separate (by decide +kernel) (by omega) ?_
        change 0x836e00 + 66 ≤ a.toNat ∨ a.toNat + 1 ≤ 0x836e00
        omega
  rw [readByte, readByte] at same
  simpa [pushed] using congrArg (BitVec.truncate 8) same

end BtcLean.Impl.ISA.X86.ScriptHash.Loaded
