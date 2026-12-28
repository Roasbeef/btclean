import BtcLean.Impl.ISA.X86.HashJoinedCalls
import BtcLean.Impl.ISA.X86.LoopCacheTools
import BtcLean.Impl.ISA.X86.LoopGuarded
import BtcLean.Impl.ISA.X86.LoopModelPrices
import BtcLean.Impl.ISA.X86.ModelLibrary
import BtcLean.Impl.ISA.X86.ModelStocked
import BtcLean.Impl.ISA.X86.SigCacheMade

/-!
  # The signature cache of the example on x86-64

  The caller of NewEngine may give the engine a signature cache, as btcd does. The object of the
  example is a cache from NewSigCache. Its lock, its map and the place for a new entry lie in the
  gap behind the arena, because goroutines share them. The two fields that never change follow
  the gap, and the caller relies on them.

  Checked claims:
  * No routine relies on the gap.
  * The object, the linked code and the runtime meet every premise about a cache from
    NewSigCache at once.
-/

namespace BtcLean.Impl.ISA.X86.Model

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Spend.TxRead (Spans)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.WitnessFixture (Room)
open BtcLean.Impl.ISA.X86.OpCheckSig (Lasting)
open BtcLean.Impl.ISA.X86.SigCache (Made Slot CacheObject existsCodes addCodes)

variable {body : TxBody} {i : Nat} {input : TxIn} {sig pk : List UInt8}
  {items : List (List UInt8)} {given : Given} {a : Word} {n : Nat}

/-- No routine relies on the gap behind the arena. -/
theorem hollow_shared (low : 0x790000000000 ≤ a.toNat) (high : a.toNat + n ≤ 0x790000001000) :
    Shared permissions writerAssert heap a n := by
  refine .loose (fun x mine => ?_) fun m x used => ?_
  · have := records mine
    have := a.isLt
    rw [BitVec.toNat_sub]
    omega
  have few : arena.used m ≤ 0xf1fff800000 := min_le_left _ _
  change x.toNat < 0x4000000 + 8 * arena.used m ∨
    0x4000000 + 8 * 0xf1fff800000 + 0x1000 ≤ x.toNat at used
  have := a.isLt
  have := x.isLt
  rw [BitVec.toNat_sub]
  omega

/-- The place for a new entry is at the start of the gap. -/
theorem hollow_slot : Slot permissions heap Services.slotAt where
  read := interval (by decide) fun x lo hi =>
    show 0x1000 ≤ x.toNat ∧ x.toNat < 2 ^ 47 by
      change 0x790000000000 ≤ x.toNat at lo
      change x.toNat < 0x790000000000 + 48 at hi
      omega
  write := interval (by decide) fun x lo hi =>
    show 0x4000000 ≤ x.toNat ∧ x.toNat < 2 ^ 47 by
      change 0x790000000000 ≤ x.toNat at lo
      change x.toNat < 0x790000000000 + 48 at hi
      omega
  shared := hollow_shared (by decide) (by decide)

/-- The memory above the transaction holds the fields of the cache. -/
private theorem start_high {x : Word} (high : 0x4000000 ≤ x.toNat)
    (away : x.toNat < 0x79fffffffff8) :
    start body i input sig pk x = Segment.loadWith (fun _ => 0) keeperParts x :=
  (start_plain (.inl away)).trans (ite_eq_right (by omega))

/-- The cache object of the example has its map at `entries`. -/
theorem keeper_object (r : Room ledge items) :
    CacheObject permissions heap (Lasting Relied old) (stocked body i input sig pk items given)
      keeper entries where
  lock := interval (by decide) fun x lo hi =>
    show 0x1000 ≤ x.toNat ∧ x.toNat < 2 ^ 47 by
      change 0x790000000fe8 ≤ x.toNat at lo
      change x.toNat < 0x790000000fe8 + 24 at hi
      omega
  counter := interval (by decide) fun x lo hi =>
    show 0x4000000 ≤ x.toNat ∧ x.toNat < 2 ^ 47 by
      change 0x790000000ff8 ≤ x.toNat at lo
      change x.toNat < 0x790000000ff8 + 4 at hi
      omega
  shared := hollow_shared (by decide) (by decide)
  fields := interval (by decide) fun x lo hi => by
    change 0x790000001000 ≤ x.toNat at lo
    change x.toNat < 0x790000001000 + 16 at hi
    refine ⟨show 0x1000 ≤ x.toNat ∧ x.toNat < 2 ^ 47 by omega,
      .inr (.inl ⟨lo, by omega⟩), ?_⟩
    rw [BitVec.toNat_sub, show old.toNat = 0x7d0000000000 from rfl]
    omega
  map := by
    refine (stocked_read r (by decide) (.inr (by decide))).trans ?_
    refine (Spans.keep (P := fun x : Word => 0x4000000 ≤ x.toNat ∧ x.toNat < 0x79fffffffff8)
      (fun _ h => start_high h.1 h.2) (interval (by decide) fun x lo hi =>
        ⟨le_trans (by decide) lo, lt_of_lt_of_le hi (by decide)⟩)).trans ?_
    exact Segment.readFieldWith (i := 0) keeper_ordered rfl
  made := by decide
  count := interval (by decide) fun x lo hi =>
    show 0x1000 ≤ x.toNat ∧ x.toNat < 2 ^ 47 by
      change 0x790000000800 ≤ x.toNat at lo
      change x.toNat < 0x790000000800 + 8 at hi
      omega

/-- Linked code of the example. -/
theorem keeper_code (l : Fits body i input sig pk) (r : Room ledge items)
    {t : Word × Array (BitVec 8)} (mem : t ∈ code) :
    Linked permissions (Lasting Relied old) (stocked body i input sig pk items given) t :=
  have h := stocked_symbol (given := given) r (symbol_root (List.mem_append_left data mem))
    (coded l mem)
  ⟨h.2.1, ⟨h.2.2.1.1, fun j hj => ⟨h.2.2.1.2 j hj, h.2.2.2 j hj⟩⟩, h.1⟩

/-- The permitted addresses of the example are user addresses. -/
theorem canonical : Canonical permissions := fun x h => by
  simp only [permissions] at h
  omega

/-- The cache of the example meets every premise about a cache from NewSigCache, for the library
of the example, its view of the heap and its inputs. The runtime functions of the cache need no
stack and nothing from the heap. -/
theorem keeper_made (l : Fits body i input sig pk) (r : Room ledge items) :
    Made permissions linkedLibrary heap 0 0 (Lasting Relied old)
      (stocked body i input sig pk items given) keeper entries where
  tools := (Services.loop_cache_tools hollow_slot).joined walled user
  object := keeper_object r
  check := keeper_code l r (by simp [code, remembering])
  existsCode t mem := by
    simp only [existsCodes, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact keeper_code l r (by simp [code, remembering, OpCheckSig.texts])
  addCode t mem := by
    simp only [addCodes, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact keeper_code l r (by simp [code, remembering])
  compares := ((services (d := reach) (by decide)).signing (fun _ => True)
    fun _ => 0).compares
  user := canonical
  barrier := interval (by decide) fun x lo hi =>
    show 0x1000 ≤ x.toNat ∧ x.toNat < 2 ^ 47 by
      change 0xfeb0f0 ≤ x.toNat at lo
      change x.toNat < 0xfeb0f0 + 4 at hi
      omega

end BtcLean.Impl.ISA.X86.Model
