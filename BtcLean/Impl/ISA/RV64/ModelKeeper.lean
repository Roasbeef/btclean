import BtcLean.Impl.ISA.RV64.GoRuntimeCache
import BtcLean.Impl.ISA.RV64.GoRuntimeSchnorr
import BtcLean.Impl.ISA.RV64.ModelCaller
import BtcLean.Impl.ISA.RV64.ModelCode
import BtcLean.Impl.ISA.RV64.SigCacheMeets

/-!
  # The signature cache of the example on RV64

  The caller of NewEngine may give the engine a signature cache, as btcd does.
  The object of the example is a cache from NewSigCache. Its lock, its map and
  the place for a new entry lie in the gap behind the arena, because goroutines
  share them. The two fields that never change follow the gap.

  Checked claims:
  * The object, the linked code and the runtime meet every premise about a
    cache from NewSigCache at once.
  * Hence CheckSignature returns the verdict of the check for a caller that
    passes this cache, and also for a caller that passes nil.
-/

namespace BtcLean.Impl.ISA.RV64.Model

open BtcLean.Impl.Btcd.RiscV (Word readLE)
open BtcLean.Impl.ISA.Multisig (Seen)
open BtcLean.Impl.ISA.RV64.Runtime (library)
open BtcLean.Impl.ISA.RV64.SigCache (Made MoveCode TapCache addCodes existsCodes)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 65536

/-- Find an entry of the list of symbols. -/
local macro "find_symbol" l:ident : tactic => `(tactic| (
  delta $l
  with_reducible repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))

variable {c : Scene} {a : Word} {n : Nat}

/-- No routine relies on the gap behind the arena. -/
theorem gap_shared (low : 0x70000000000000 ≤ a.toNat) (high : a.toNat + n ≤ 0x70000000001000) :
    Shared permissions writerAssert arena.strict a n := by
  refine .loose (fun x mine => ?_) fun m x used => ?_
  · have := records mine
    have := a.isLt
    rw [BitVec.toNat_sub]
    omega
  have few : arena.used m ≤ 7 * 2 ^ 49 - 2 ^ 23 := min_le_left _ _
  change x.toNat < 0x4000000 + 8 * arena.used m ∨
    0x4000000 + 8 * (7 * 2 ^ 49 - 2 ^ 23) + 0x1000 ≤ x.toNat at used
  have := x.isLt
  rw [BitVec.toNat_sub]
  omega

/-- The place for a new entry is at the start of the gap. -/
theorem entry_slot :
    SigCache.Slot permissions arena.strict (word (arena.low + 8 * arena.size)) where
  aligned := by decide
  read := readable_from (by decide) (by decide)
  write := interval (by decide) fun x low _ => le_trans (by decide) low
  shared := gap_shared (by decide) (by decide)

/-- The address of the map is in the cache. -/
theorem keeper_map (l : c.Fits) : readLE c.start (Scene.keeper + 24) 8 = Scene.entries := by
  have := Spend.TxFixture.slotAt (base := Scene.keeper + 24) (size := 2)
    (ptr := fun k => if k = 0 then Scene.entries else 50000) 0 (by decide)
    fun j hj _ => witness_at l (.tail _ (.head _)) j hj
  exact (congrArg (readLE _ · 8) (BitVec.add_zero _)).symm.trans this

/-- The object of the example is a signature cache from NewSigCache. -/
theorem keeper_made (l : c.Fits) : Made permissions (library arena) arena.strict 0 0 given c.start
    Scene.keeper Scene.entries where
  tools := Runtime.cache_tools usable entry_slot
  object := {
    aligned := by decide
    lock := readable_from (by decide) (by decide)
    counter := interval (by decide) fun x low _ => le_trans (by decide) low
    shared := gap_shared (by decide) (by decide)
    fields := interval (by decide) fun x low high => by
      rw [fields_at] at low high
      have here : given x := .inr (.inl ⟨low, high⟩)
      exact ⟨given_readable here, here⟩
    map := keeper_map l
    made := by decide
    count := ⟨by decide, readable_from (by decide) (by decide)⟩ }
  check := linked l (by find_symbol code)
  existsCode := by
    simp only [existsCodes, List.forall_mem_cons, List.not_mem_nil, false_imp_iff,
      implies_true, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact linked l (by find_symbol code)
  addCode := by
    simp only [addCodes, List.forall_mem_cons, List.not_mem_nil, false_imp_iff,
      implies_true, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      exact linked l (by find_symbol code)
  vector := (loop_image l.based).scalar
  barrier := Low.read (by unfold Low; decide) (by decide)

/-- The caller passes a cache exactly if the scene says so. -/
theorem signer_zero : c.signer = 0 ↔ c.keeps = false := by
  unfold Scene.signer
  cases c.keeps <;> decide

/-- CheckSignature may get the signature cache that the caller passes, or nil. -/
theorem signer_allowed (l : c.Fits) :
    SigCache.Allowed permissions signing.allows (Seen permissions given) c.start c.signer := by
  refine .now (I := given) (start := c.start) (Made.allowed (d := 0) (fee := 0) (fun _ =>
    ⟨linked l (by find_symbol code), linked l (by find_symbol code)⟩) fun some' =>
      ⟨Scene.entries, ?_⟩) (fun _ mem => ⟨given_readable mem, mem⟩) fun _ _ => rfl
  have here : c.signer = Scene.keeper := by
    cases on : c.keeps <;> simp [Scene.signer, on] at some' ⊢
  exact here ▸ keeper_made l

/-- The same holds for a BIP340 check. -/
theorem signer_tap (l : c.Fits) {most fee : Nat} :
    TapCache permissions (library arena) arena.strict 0x1000 most fee (Seen permissions given)
      c.start c.signer := by
  have := TapCache.held (Runtime.moves usable) (Runtime.schnorr (depth := 0xe70) (most := most)
    (fee := fee)) (signer_allowed l)
  rw [Nat.zero_add] at this
  exact this

end BtcLean.Impl.ISA.RV64.Model
