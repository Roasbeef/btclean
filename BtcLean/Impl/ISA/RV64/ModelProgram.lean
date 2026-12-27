import BtcLean.Impl.ISA.RV64.LoopWitnessNeeds
import BtcLean.Impl.ISA.RV64.ModelLater
import BtcLean.Impl.ISA.RV64.ModelPrices
import BtcLean.Impl.ISA.RV64.ProgramTools

/-!
# The needs of a version-zero program in the example on RV64

A P2WPKH or P2WSH spend uses the BIP143 signature hash. Its code reads the amount of the
spent output and the cached hashes of the transaction.

Checked claims:

* `engine_word`: a constant word of the engine record keeps its value.
* `witness_needs`: the example meets all assumptions about the code, the library, the stack
  and the heap for these spends.
-/

namespace BtcLean.Impl.ISA.RV64.Model

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Seen)
open BtcLean.Impl.ISA.RV64.Loop
open BtcLean.Impl.ISA.RV64.Runtime (library)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (SpendContext)

variable {b : Board} {ctx : SpendContext} {program : List UInt8} {I : Word → Prop} {m : Memory}

/-- A word of the engine that is an input keeps its value. -/
theorem engine_word (same : ∀ x, granted x → I x ∧ m x = b.memory x) {k : Nat} (few : k < 61)
    (fixed : k < 16 ∨ k = 52) : readLE m (spot 0 + word (8 * k)) 8 = b.word k := by
  refine (Taproot.read_kept (P := granted) (fun x h => (same x h).2) ?_).trans (memory_word few)
  have at_ : (spot 0 + word (8 * k)).toNat = 0x4000000 + 8 * k := by
    rw [BitVec.toNat_add, spot_nat (by decide), word, BitVec.toNat_ofNat]
    omega
  exact interval (by omega) fun x lo hi => .inr (by omega)

/-- The scene is an input in each such memory. -/
private theorem scene_same (same : ∀ x, granted x → I x ∧ m x = b.memory x) :
    (∀ x, given x → I x) ∧ ∀ x, given x → m x = b.scene.start x :=
  ⟨fun x h => (same x (.inl h)).1, fun x h => (same x (.inl h)).2.trans (memory_same h)⟩

/-- The example has all that a version-zero program needs, if the engine holds the amount of
the spent output. -/
theorem witness_needs (l : b.scene.Fits) (body : ctx.tx.body = b.scene.body)
    (amount : b.amount = ctx.amount.toBitVec) :
    WitnessNeeds (b.job ctx fee 0x2000) (library arena) signing silent ctx 0x1000 32 inner 0x1000
      24000 where
  program := {
    segwit := fun I m h => by
      obtain ⟨sub, same⟩ := scene_same h
      have cache : readLE m (spot 0 + 96) 8 = Scene.cache := engine_word (k := 12) h
        (by decide) (.inl (by decide))
      exact {
        tools := (hash_tools l).now sub same
        amount := by
          refine (congrArg UInt64.ofBitVec
            (engine_word (k := 52) h (by decide) (.inr rfl))).trans ?_
          change UInt64.ofBitVec b.amount = _
          rw [amount]
        present := by
          change readLE m (spot 0 + 96) 8 ≠ 0
          rw [cache]
          decide
        hashes := by
          change CachedHashes _ _ (readLE m (spot 0 + 96) 8) _
          rw [cache, body]
          exact (cached_hashes l).now (fun x s => ⟨s.1, sub x s.2⟩) fun x s => same x s.2
        cached := fun m room => GoBump.strict_cached usable.1 (by
          have : 0 < SegwitHash.cost arena.strict 32 := by decide
          exact this.trans_le room) }
    serves := fun I m h => by
      obtain ⟨sub, same⟩ := scene_same h
      exact (witness_services l).now (fun x s => ⟨given_readable s, sub x s⟩) same
    price := by
      change OpCheckSig.witnessCost arena.strict signing silent 32 + arena.strict.charge 1 ≤ inner
      decide }
  code := verify_code l fee 0x2000
  pay I m h := by
    obtain ⟨sub, same⟩ := scene_same h
    exact (pay_tools l).carry sub same
  cached m room := GoBump.strict_cached usable.1 (by
    have : 0 < WitnessKeyHash.payCost arena.strict := by decide
    exact this.trans_le room)
  stack := by change 0x1000 + 528 ≤ 0x2000; decide
  copy n le := by
    change arena.strict.charge (24 * n) ≤ 24000
    rw [charge_eq]
    omega

end BtcLean.Impl.ISA.RV64.Model
