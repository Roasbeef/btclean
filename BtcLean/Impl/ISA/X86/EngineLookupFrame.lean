import BtcLean.Impl.ISA.X86.EngineLookupInput
import BtcLean.Impl.ISA.X86.EngineProgram

/-!
  # The frame of the x86-64 output lookup

  With a fetcher the output lookup makes calls of its own. Its frame then
  reaches 120 bytes below the return link, and it includes the slots for the
  arguments in the frame of the constructor.

  Checked claims:
  * The frame lies in memory that the parser calls already used.
  * Writes in the frame keep all constructor data.
-/

namespace BtcLean.Impl.ISA.X86.NewEngine

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions} {live allow : Word → Prop} {m heap out model : Memory} {r : Nat → Word}
  {sp vm pair script len cap a v : Word} {n : Nat}

/-- The lowest address that the output lookup writes. -/
def lookup (sp : Word) : Word := sp + (-120)

/-- The return link of the constructor is above the frame. -/
theorem lookup_top (sp : Word) : lookup sp + 120 = sp := by
  unfold lookup
  rw [BitVec.add_assoc]
  exact BitVec.add_zero _

/-- The memory of the lookup is memory that the parser calls already used. -/
theorem lookup_apart (away : Clear sp a n) : DisjointRead (lookup sp) 160 a n := by
  intro i bound
  have low : 256 ≤ (a + BitVec.ofNat 64 i - child sp).toNat := away.2.1 i bound
  have high : 296 ≤ (a + BitVec.ofNat 64 i - sp).toNat := away.1 i bound
  have first : a + BitVec.ofNat 64 i - child sp = a + BitVec.ofNat 64 i - lookup sp + 112 := by
    unfold child lookup
    generalize a + BitVec.ofNat 64 i = x
    bv_decide
  have second : a + BitVec.ofNat 64 i - sp = a + BitVec.ofNat 64 i - lookup sp + (-120) := by
    unfold lookup
    generalize a + BitVec.ofNat 64 i = x
    bv_decide
  rw [first] at low
  rw [second] at high
  generalize a + BitVec.ofNat 64 i - lookup sp = d at low high ⊢
  rw [BitVec.toNat_add, show (112 : Word).toNat = 112 from rfl] at low
  rw [BitVec.toNat_add, show (-120 : Word).toNat = 2 ^ 64 - 120 from by decide] at high
  have := d.isLt
  omega

private theorem upper (sp : Word) (i : Nat) (high : 120 ≤ i) :
    lookup sp + BitVec.ofNat 64 i = sp + BitVec.ofNat 64 (i - 120) := by
  conv_rhs => rw [← lookup_top sp]
  rw [BitVec.add_assoc]
  change _ = lookup sp + (BitVec.ofNat 64 120 + _)
  rw [← BitVec.ofNat_add, Nat.add_sub_of_le high]

/-- The frame of the lookup has every permission that the frames of the parser
and of the constructor have. -/
theorem lookupAccess (low : UserSpan allow (child sp) 256) (high : UserSpan allow sp 296) :
    UserSpan allow (lookup sp) 160 := by
  have below : child sp + 112 = lookup sp := by
    simp only [child, lookup, BitVec.add_assoc]
    rfl
  have bottom : UserSpan allow (lookup sp) 120 := by
    rw [← below]
    exact low.field 112 120 (by decide)
  constructor
  · have top := high.1
    have base := low.1
    rw [← child_top sp, BitVec.toNat_add] at top
    rw [← below, BitVec.toNat_add]
    change ((child sp).toNat + 232) % 2 ^ 64 + 296 ≤ 2 ^ 64 at top
    change ((child sp).toNat + 112) % 2 ^ 64 + 160 ≤ 2 ^ 64
    omega
  intro i hi
  by_cases small : i < 120
  · exact bottom.2 i small
  rw [upper sp i (by omega)]
  exact high.2 _ (by omega)

/-- A word that the constructor reads keeps its value. -/
theorem Seen.now (h : Seen p live sp m a v) (data : FrameData p live sp vm pair m r script len cap
    model heap) : readLE heap a 8 = v := (data.kept _ _ h.2.1 h.2.2.1).trans h.2.2.2

/-- The frame of the lookup misses a word that the constructor reads. -/
theorem Seen.lookup (h : Seen p live sp m a v) (free : StackClearAt true live sp) :
    DisjointRead (lookup sp) 160 a 8 := lookup_apart (free _ _ h.2.1 h.2.2.1).clear

/-- Writes in the frame of the lookup keep the constructor data. -/
theorem FrameData.inLookup (data : FrameData p live sp vm pair m r script len cap model heap)
    (free : StackClearAt true live sp) (engine : Clear sp vm 440) (array : Clear sp pair 48)
    (keep : Framed heap out (NewEngine.lookup sp) 160) :
    FrameData p live sp vm pair m r script len cap model out := by
  have preserve (off : Word) (n : Nat) (lo : 72 ≤ off.toNat) (fits : off.toNat + n ≤ 296) :
      readLE out (sp + off) n = readLE heap (sp + off) n := by
    refine keep _ _ fun i bound => ?_
    have addr : sp + off + BitVec.ofNat 64 i - NewEngine.lookup sp =
        120 + (off + BitVec.ofNat 64 i) := by
      unfold NewEngine.lookup
      generalize BitVec.ofNat 64 i = x
      bv_decide
    rw [addr, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat]
    change 160 ≤ (120 + (off.toNat + i % 2 ^ 64) % 2 ^ 64) % 2 ^ 64
    omega
  have same (off : Word) (fits : off.toNat + 8 ≤ 48) :
      readLE out (pair + off) 8 = readLE heap (pair + off) 8 :=
    keep _ _ (lookup_apart (array.field fits))
  refine ⟨data.engine, data.array, ?_, ?_, ?_, (preserve _ _ (by decide) (by decide)).trans
    data.pairSlot, (preserve _ _ (by decide) (by decide)).trans data.vmSlot,
    data.saved.transfer preserve, data.kept.trans fun a n alive away =>
      keep a n (lookup_apart (free a n alive away).clear)⟩
  · intro off fits
    have val := keep.byte (lookup_apart engine) fits
    simpa [word] using val.trans (by simpa [word] using data.bytes off fits)
  · unfold SliceAt
    rw [keep _ _ (by simpa using lookup_apart (array.field (off := 0) (j := 8) (by decide))),
      same _ (by decide), same _ (by decide)]
    exact data.unlocking
  · simp (disch := decide) only [SliceAt, BitVec.add_assoc, same]
    simpa only [SliceAt, BitVec.add_assoc] using data.locking

end BtcLean.Impl.ISA.X86.NewEngine
