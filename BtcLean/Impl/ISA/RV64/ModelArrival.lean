import BtcLean.Impl.ISA.LoopArrival
import BtcLean.Impl.ISA.RV64.LoopSupplies
import BtcLean.Impl.ISA.RV64.ModelPrices

/-!
  # The heap and the stack after NewEngine in the example on RV64

  Checked claims:
  * When the runtime has given away between 6070 and 6081 words, the four objects of
    NewEngine and the stack are ready for Execute.
  * The runtime then still has enough memory for Execute.
  * The hash calls and the runtime calls of the example meet all contracts of the loop.
-/

namespace BtcLean.Impl.ISA.RV64.Model

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Loop (Arrival)
open BtcLean.Impl.ISA.RV64.Loop (Supplies)
open BtcLean.Impl.ISA.RV64.Runtime (library)
open BtcLean.Impl.ISA.Tokenizer (word)

variable {c : Scene} {m : Memory} {a x : Word} {n depth : Nat} {body : TxBody}

/-- What the runtime leaves alone while the four objects are in use. -/
private theorem safe_at (used : 6070 ≤ arena.used m) (free : ¬arena.Record x)
    (place : x.toNat < 0x4000000 + 8 * 6070 ∨ 0x600000000000 ≤ x.toNat) :
    arena.strict.Safe old m x := by
  refine ⟨?_, free, ?_⟩
  · change x.toNat < 0x4000000 + 8 * arena.used m ∨ 0x4000000 + 8 * 2 ^ 42 ≤ x.toNat
    omega
  change x.toNat < 2 ^ 46 ∨ old.toNat ≤ x.toNat
  rw [show old.toNat = 0x600000000000 from rfl]
  omega

/-- The stack, the goroutine and the inputs. -/
private theorem frame_at (l : c.Fits) (small : depth ≤ 2 ^ 40) (used : 6070 ≤ arena.used m)
    (same : ∀ x, given x → m x = c.start x) :
    GoFrame permissions arena.strict (seat depth) thread given m m where
  held := seat_held small
  aligned := (by decide : old.toNat % 8 = 0)
  used := by
    refine ⟨interval (show old.toNat + 48 ≤ 2 ^ 64 by decide) fun x lo hi =>
      safe_at used (fun mine => ?_) (.inr lo), fun x lo _ => .inr ?_⟩
    · have := records mine
      have high : 0x600000000000 ≤ x.toNat := lo
      omega
    change 2 ^ 46 ≤ x.toNat at lo
    change 0x4000000 + 8 * 2 ^ 42 ≤ x.toNat
    omega
  guard := ⟨by decide, readable_from (by decide) (by decide),
    Low.held (a := thread + 16) (n := 8) (by unfold Low; decide)⟩
  bound := by
    rw [(Spend.TxRead.Spans.keep same (Low.held (by unfold Low; decide))).trans
      (word_loaded l (v := 0) (field_mem (by simp [fields])))]
    change 0 + depth ≤ old.toNat
    rw [show old.toNat = 0x600000000000 from rfl]
    omega
  off x mem := seat_off small (by unfold given at mem; omega)
  same _ _ := rfl
  safe x mem := safe_at used (granted_place (.inl mem)).2 (by unfold given at mem; omega)

/-- An object that holds no input. -/
private theorem owned_at (small : depth ≤ 2 ^ 40) (used : 6070 ≤ arena.used m)
    (low : 0x4000000 ≤ a.toNat) (high : a.toNat + n ≤ 0x4000000 + 8 * 6070) :
    GoOwned permissions arena.strict (seat depth) given a n m where
  read := readable_from (by omega) (by omega)
  write := interval (by omega) fun x down up => show 0x4000000 ≤ x.toNat by omega
  safe := interval (by omega) fun x down up => safe_at used (fun mine => by
    have := records mine
    omega) (.inl (by omega))
  off := interval (by omega) fun x _ up => seat_off small (.inl (by omega))
  apart x mine := by
    unfold given at mine
    have := x.isLt
    rw [BitVec.toNat_sub]
    omega

/-- After NewEngine the heap and the stack are ready for Execute. -/
theorem arrival_at (l : c.Fits) (small : depth ≤ 2 ^ 40) (used : 6070 ≤ arena.used m)
    (same : ∀ x, given x → m x = c.start x) :
    Arrival permissions arena.strict (seat depth) thread given (spot 0) (spot 55) (spot 61)
      (spot 3070) m where
  frame := frame_at l small used same
  engine := owned_at small used (by decide) (by decide)
  list := owned_at small used (by decide) (by decide)
  items := owned_at small used (by decide) (by decide)
  others := owned_at small used (by decide) (by decide)

/-- The runtime has enough memory left. -/
theorem room_at (used : arena.used m ≤ 6081) (valid : arena.Valid m) :
    8 * (2 ^ 42 - 6081) ≤ arena.strict.room m := by
  rw [GoBump.strict_room valid]
  change _ ≤ 8 * (2 ^ 42 - arena.used m)
  omega

/-- The hash calls and the runtime calls meet all contracts of the loop. -/
theorem supplies (l : c.Fits) (same : body = c.body) :
    Supplies permissions (library arena) arena.strict c.hashes silent silent body 0x1000 32 inner
      0x1000 32 fee 0x2000 where
  calls := loop_library
  signatures := Runtime.calls usable le_rfl
  covers := hash_covers
  hash := by change 296 ≤ 0x1000 + 624; decide
  data := ⟨by decide, fun _ low _ => readable_pos (Nat.lt_of_lt_of_le (by decide) low)⟩
  fees := fees
  deep := by
    have one : c.hashes.depth = 0x1000 + 624 := rfl
    have two : silent.depth = 0 := rfl
    rw [one, two]
    decide
  single m a call code sig here long short := (check_small (here.trans same) l.bounds long
    short).trans (show 2 ^ 25 ≤ inner by decide)
  operands n k le few := by
    simp only [Multisig.operandCost, charge_eq, inner]
    omega
  several m call code here long few less short :=
    multisig_small (here.trans same) l.bounds long short ⟨few, less⟩

end BtcLean.Impl.ISA.RV64.Model
