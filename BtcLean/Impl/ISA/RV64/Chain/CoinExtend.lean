import BtcLean.Impl.ISA.RV64.Chain.CoinRuntime
import BtcLean.Impl.ISA.RV64.Chain.Go.BlockInputs
import BtcLean.Impl.ISA.RV64.Chain.Go.CoinCache
import BtcLean.Impl.ISA.RV64.Chain.Go.Inputs

/-!
  # The inputs of the coin functions of btcd in a run with more inputs

  Checked claims:
  * `Extends.coinInputs`: the constants and the global variables stay inputs.
  * `Extends.outPoints`: so does a slice of outpoints.
  * `Extends.entries`: the entries that the cache returned stay in memory.
  * `Extends.coinsIn`: the coins of a view stay in memory.
-/

namespace BtcLean.Impl.ISA.RV64.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BlockRules
open BtcLean.Impl.ISA.RV64.Chain (CoinInputs)

variable {G : Program} {S S' : Given} {V : CoinMapView} {m : Memory} {a p : Word}
  {hs : List (Word × Nat)} {t : CoinTable} {n : Nat} {os : List OutPoint}

/-- The records of the opcodes stay inputs. -/
theorem Extends.opcodes (e : Extends S S') (h : OpcodeRecords G S) : OpcodeRecords G S' where
  slot_shown := h.slot_shown
  slot_own := e.within h.slot_own
  slot := (e.read h.slot_own).trans h.slot
  shown := h.shown
  own := e.within h.own
  mapped := by
    intro i lt j low
    have size : TokenizerImages.btcdRV64Opcodes.size = 256 := by decide +kernel
    refine (e.same _ (h.own _ ?_)).trans (h.mapped i lt j low)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hits_offset (by omega)
  error := e.constant h.error

/-- The constants of the functions for the coins stay inputs. -/
theorem Extends.coinInputs (e : Extends S S') (h : CoinInputs G S) : CoinInputs G S' where
  table := e.opcodes h.table
  entry := e.constant h.entry
  spent := e.constant h.spent
  outPoint := e.constant h.outPoint
  gl := { h.gl with
    ruleError := e.constant h.gl.ruleError
    limits := e.constant h.gl.limits
    scripts := e.constant h.gl.scripts
    zeroHash := e.text h.gl.zeroHash }
  types := by obtain ⟨⟩ := h.types; constructor <;> apply e.constant <;> assumption
  types' := by obtain ⟨⟩ := h.types'; constructor <;> apply e.constant <;> assumption

/-- A slice of outpoints stays an input. -/
theorem Extends.outPoints (e : Extends S S') (h : OutPointsAt G S a os) : OutPointsAt G S' a os :=
  { h with
    own := e.within h.own
    keys := fun i lt => by
      refine (key_same fun x hit => e.same x (h.own x ?_)).trans (h.keys i lt)
      exact part_of .add .base (by
        have := h.few
        simp only [BitVec.ofNat_eq_ofNat, BitVec.sub_zero, BitVec.toNat_ofNat]
        omega) x hit }

/-- The coins of a view stay in memory. -/
theorem Extends.coinsIn (e : Extends S S') (h : CoinsIn G S V m p hs t n) :
    CoinsIn G S' V m p hs t n := by
  obtain ⟨ms, es, f, eq, h⟩ := h
  exact ⟨ms, es, f, eq, e.coins h⟩

/-- The entries of a slice stay in memory. -/
theorem Extends.entries {d : Word} {cs : List (Word × Nat)} {es : List (Option CoinEntry)}
    (e : Extends S S') (h : EntriesAt G S m d cs es) (few : es.length < 2 ^ 31) :
    EntriesAt G S' m d cs es := by
  have at_ (i : Nat) (lt : i < es.length) :
      S'.data (d + BitVec.ofNat 64 (8 * i)) = S.data (d + BitVec.ofNat 64 (8 * i)) :=
    e.data (h.own.part (part_of .add .base (by
      simp only [BitVec.ofNat_eq_ofNat, BitVec.sub_zero, BitVec.toNat_ofNat]
      omega)))
  refine ⟨h.shown, e.within h.own, fun i lt => ?_, fun i lt some => at_ i lt ▸ h.mem i lt some⟩
  have here := h.entries i lt
  rw [← at_ i lt] at here
  cases one : es[i] with
  | none => rwa [one] at here
  | some x =>
    rw [one] at here
    exact e.coinEntry here

end BtcLean.Impl.ISA.RV64.Go
