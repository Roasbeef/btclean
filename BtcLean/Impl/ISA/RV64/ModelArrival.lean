import BtcLean.Impl.ISA.LoopArrival
import BtcLean.Impl.ISA.RV64.LoopSupplies
import BtcLean.Impl.ISA.RV64.ModelPrices

/-!
  # The heap and the stack after NewEngine in the example on RV64

  Checked claims:
  * When the runtime has given away at least 6070 words, the four objects of NewEngine and
    the stack are ready for Execute. The inputs of Execute can include later objects.
  * The runtime then still has enough memory for Execute.
  * The hash calls and the runtime calls of the example meet all contracts of the loop.
-/

namespace BtcLean.Impl.ISA.RV64.Model

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Loop (Arrival)
open BtcLean.Impl.ISA.RV64.Loop (Supplies)
open BtcLean.Impl.ISA.RV64.Runtime (library)
open BtcLean.Impl.ISA.Tokenizer (word)

variable {c : Scene} {m : Memory} {a x : Word} {n k depth : Nat} {body : TxBody}
  {J : Word → Prop}

/-- What the runtime leaves alone while the objects are in use. -/
private theorem safe_at (few : arena.used m ≤ 7 * 2 ^ 49 - 2 ^ 23) (free : ¬arena.Record x)
    (place : x.toNat < 0x4000000 + 8 * arena.used m ∨
      0x70000000001000 ≤ x.toNat ∧ x.toNat < 2 ^ 55 ∨ 0xc0000000000000 ≤ x.toNat) :
    arena.strict.Safe old m x := by
  refine ⟨?_, free, ?_⟩
  · change x.toNat < 0x4000000 + 8 * arena.used m ∨
      0x4000000 + 8 * (7 * 2 ^ 49 - 2 ^ 23) + 0x1000 ≤ x.toNat
    omega
  change x.toNat < 2 ^ 55 ∨ old.toNat ≤ x.toNat
  rw [show old.toNat = 0xc0000000000000 from rfl]
  omega

/-- The inputs of the example and maybe objects that follow the four of NewEngine. -/
def Within (J : Word → Prop) (m : Memory) : Prop :=
  (∀ x, given x → J x) ∧ ∀ x, J x → given x ∨
    0x4000000 + 8 * 6070 ≤ x.toNat ∧ x.toNat < 0x4000000 + 8 * arena.used m

/-- An input lies below the free part of the arena, behind the gap, or above the stack. -/
private theorem Within.place (h : Within J m) (used : 6070 ≤ arena.used m) (mem : J x) :
    (x.toNat < 0x4000000 + 8 * arena.used m ∨
      0x70000000001000 ≤ x.toNat ∧ x.toNat < 0x70000000001010 ∨ 0xe0000000000000 ≤ x.toNat) ∧
        ¬arena.Record x := by
  rcases h.2 x mem with (low | high) | next
  · exact ⟨.inl (by omega), low.2⟩
  all_goals exact ⟨by omega, fun mine => by have := records mine; omega⟩

/-- The stack, the goroutine and the inputs. -/
private theorem frame_at (l : c.Fits) (small : depth ≤ 2 ^ 40) (used : 6070 ≤ arena.used m)
    (few : arena.used m ≤ 7 * 2 ^ 49 - 2 ^ 23) (within : Within J m)
    (same : ∀ x, given x → m x = c.start x) :
    GoFrame permissions arena.strict (seat depth) thread J m m where
  held := seat_held small
  aligned := (by decide : old.toNat % 8 = 0)
  used := by
    refine ⟨interval (show old.toNat + 136 ≤ 2 ^ 64 by decide) fun x lo hi =>
      safe_at few (fun mine => ?_) (.inr (.inr lo)), fun x lo _ => .inr ?_⟩
    · have := records mine
      have high : 0xc0000000000000 ≤ x.toNat := lo
      omega
    change 2 ^ 55 ≤ x.toNat at lo
    change 0x4000000 + 8 * (7 * 2 ^ 49 - 2 ^ 23) + 0x1000 ≤ x.toNat
    omega
  guard := ⟨by decide, readable_from (by decide) (by decide),
    (Low.held (a := thread + 16) (n := 8) (by unfold Low; decide)).mono within.1⟩
  bound := by
    rw [(Spend.TxRead.Spans.keep same (Low.held (by unfold Low; decide))).trans
      (word_loaded l (v := 0) (field_mem (by simp [fields])))]
    change 0 + depth ≤ old.toNat
    rw [show old.toNat = 0xc0000000000000 from rfl]
    omega
  off x mem := seat_off small (by have := (within.place used mem).1; omega)
  same _ _ := rfl
  safe x mem := safe_at few (within.place used mem).2 (by have := (within.place used mem).1; omega)

/-- An object that holds no input. -/
private theorem owned_at (small : depth ≤ 2 ^ 40) (used : 6070 ≤ arena.used m)
    (few : arena.used m ≤ 7 * 2 ^ 49 - 2 ^ 23) (within : Within J m) (low : 0x4000000 ≤ a.toNat)
    (high : a.toNat + n ≤ 0x4000000 + 8 * 6070) :
    GoOwned permissions arena.strict (seat depth) J a n m where
  read := readable_from (by omega) (by omega)
  write := interval (by omega) fun x down up => show 0x4000000 ≤ x.toNat by omega
  safe := interval (by omega) fun x down up => safe_at few (fun mine => by
    have := records mine
    omega) (.inl (by omega))
  off := interval (by omega) fun x _ up => seat_off small (.inl (by omega))
  apart x mine := by
    have place := within.2 x mine
    unfold given at place
    have := x.isLt
    rw [BitVec.toNat_sub]
    omega

/-- After NewEngine the heap and the stack are ready for Execute, also when the inputs of
Execute include objects that follow the four of NewEngine. -/
theorem arrival_within (l : c.Fits) (small : depth ≤ 2 ^ 40) (used : 6070 ≤ arena.used m)
    (few : arena.used m ≤ 7 * 2 ^ 49 - 2 ^ 23) (within : Within J m)
    (same : ∀ x, given x → m x = c.start x) :
    Arrival permissions arena.strict (seat depth) thread J (spot 0) (spot 55) (spot 61)
      (spot 3070) m where
  frame := frame_at l small used few within same
  engine := owned_at small used few within (by decide) (by decide)
  list := owned_at small used few within (by decide) (by decide)
  items := owned_at small used few within (by decide) (by decide)
  others := owned_at small used few within (by decide) (by decide)

/-- After NewEngine the heap and the stack are ready for Execute. -/
theorem arrival_at (l : c.Fits) (small : depth ≤ 2 ^ 40) (used : 6070 ≤ arena.used m)
    (few : arena.used m ≤ 7 * 2 ^ 49 - 2 ^ 23) (same : ∀ x, given x → m x = c.start x) :
    Arrival permissions arena.strict (seat depth) thread given (spot 0) (spot 55) (spot 61)
      (spot 3070) m :=
  arrival_within l small used few ⟨fun _ => id, fun _ => .inl⟩ same

/-- The runtime has enough memory left. -/
theorem room_at (used : arena.used m ≤ k) (valid : arena.Valid m) :
    8 * (7 * 2 ^ 49 - 2 ^ 23 - k) ≤ arena.strict.room m := by
  rw [GoBump.strict_room valid]
  change _ ≤ 8 * (7 * 2 ^ 49 - 2 ^ 23 - arena.used m)
  omega

/-- The hash calls and the runtime calls meet all contracts of the loop. -/
theorem supplies (l : c.Fits) (same : body = c.body) :
    Supplies permissions (library arena) arena.strict c.hashes signing silent body 0x1000 32 inner
      0x1000 32 fee 0x2000 where
  calls := loop_library
  signatures := Runtime.calls usable le_rfl signs
  covers := hash_covers
  hash := by change 296 ≤ 0x1000 + 624; decide
  data := ⟨by decide, fun _ low _ => readable_pos (Nat.lt_of_lt_of_le (by decide) low)⟩
  fees := fees
  deep := by
    have one : c.hashes.depth = 0x1000 + 624 := rfl
    have two : signing.depth = 400 := rfl
    rw [one, two]
    decide
  single m a call code sig here long short := (check_small (here.trans same) l.bounds long
    short).trans (show 2 ^ 25 ≤ inner by decide)
  operands n k le few := by
    simp only [Multisig.operandCost, charge_eq, inner]
    omega
  several m call code here long few less short :=
    (multisig_small (here.trans same) l.bounds long short ⟨few, less⟩).trans
      (show 2 ^ 29 ≤ inner by decide)

end BtcLean.Impl.ISA.RV64.Model
