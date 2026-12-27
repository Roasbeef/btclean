import BtcLean.Impl.ISA.RV64.KeyPathTurn
import BtcLean.Impl.ISA.Spend.BodyMoved

/-!
  # The engine's copy of the transaction in a Taproot key spend on RV64

  NewEngine copies the eight header words of the transaction into the engine.
  The records and the scripts stay where they are.

  Checked claims:
  * The arguments of the key spend keep their meaning if the header of the
    transaction moves.
-/

namespace BtcLean.Impl.ISA.RV64.WitnessKeyPath

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.ScriptHash (Inner)
open BtcLean.Impl.ISA.RV64.Taproot (KeySpend spendArgs)
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Spend.TxRead (SameHeader count entry)
open BtcLean.Impl.ISA.Taproot (Given)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (SpendContext)

variable {p : Permissions} {lib : Library} {H : GoHeap} {e fee : Nat} {I : Word → Prop}
  {m : Memory} {r r' : Nat → Word} {copy : Word}
  {ctx : SpendContext} {witness : List (List UInt8)} {key sig : List UInt8} {most i : Nat}

private theorem slices {base : Word} (same : SameHeader m base copy) :
    (count m (copy + 8) = count m (base + 8) ∧ ∀ j, entry m (copy + 8) j = entry m (base + 8) j) ∧
      count m (copy + 32) = count m (base + 32) ∧
        ∀ j, entry m (copy + 32) j = entry m (base + 32) j := by
  have h1 : readLE m (copy + 8) 8 = readLE m (base + 8) 8 := same 1
  have h2 : readLE m (copy + 8 + 8) 8 = readLE m (base + 8 + 8) 8 := by
    rw [BitVec.add_assoc, BitVec.add_assoc]
    exact same 2
  have h4 : readLE m (copy + 32) 8 = readLE m (base + 32) 8 := same 4
  have h5 : readLE m (copy + 32 + 8) 8 = readLE m (base + 32 + 8) 8 := by
    rw [BitVec.add_assoc, BitVec.add_assoc]
    exact same 5
  simp only [count, entry, h1, h2, h4, h5, implies_true, and_self]

/-- The arguments of the signature hash with a moved header. -/
theorem given_copied {v : Taproot.Args} {kind : UInt8} {outs : List TxOut}
    (h : Given p I m v kind i outs most) (same : SameHeader m v.tx copy)
    (header : Span (fun x => p.readable x ∧ I x) copy 64) (lined : copy.toNat % 8 = 0) :
    Given p I m { v with tx := copy } kind i outs most := by
  obtain ⟨⟨ins, -⟩, outs', rows⟩ := slices same
  exact {
    tx := same.spans h.tx header
    lined := same.aligned h.lined lined
    index := ⟨h.index.1, by rw [ins]; exact h.index.2⟩
    type := h.type
    spent := by rw [ins]; exact h.spent
    every := fun no => by rw [same.body]; exact h.every no
    outputs := fun a b => by rw [same.body]; exact h.outputs a b
    prev := h.prev
    single := fun one => by rw [outs', rows]; exact h.single one
    most := h.most }

/-- The arguments of the key spend with a moved header. -/
theorem spend_copied (h : KeySpend p lib H e fee I m r ctx witness key sig most)
    (same : SameHeader m (r 16) copy) (header : Span (fun x => p.readable x ∧ I x) copy 64)
    (lined : copy.toNat % 8 = 0) (moved : r' 16 = copy)
    (regs : ∀ k ∈ [10, 11, 12, 13, 14, 15, 17, 8, 9, 19, 20], r' k = r k) :
    KeySpend p lib H e fee I m r' ctx witness key sig most := by
  obtain ⟨⟨ins, row⟩, -⟩ := slices same
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at regs
  obtain ⟨r10, r11, r12, r13, r14, r15, r17, r8, r9, r19, r20⟩ := regs
  exact {
    keyAt := by rw [r10, r11, r12]; exact h.keyAt
    sigAt := by rw [r13, r14, r15]; exact h.sigAt
    short := h.short
    full := by rw [r10]; exact h.full
    cache := by rw [r20]; exact h.cache
    tx := by rw [moved]; exact same.spans h.tx header
    lined := by rw [moved]; exact same.aligned h.lined lined
    index := by rw [r17, moved, ins]; exact h.index
    body := by rw [moved, same.body]; exact h.body
    witnessAt := by rw [moved, row]; exact h.witnessAt
    annex := h.annex
    given := fun kind body parsed => by
      have := given_copied (h.given kind body parsed) same header lined
      simpa only [spendArgs, moved, r17, r8, r9, r19] using this }

end BtcLean.Impl.ISA.RV64.WitnessKeyPath
