import BtcLean.Impl.ISA.X86.WitnessHashSelect

/-!
  # The three local hashes of x86-64 SignatureHash

  The routine holds the three BIP143 hashes in neighboring local slots
  until it writes them to the main context.

  Checked claims:
  * Copying a hash into one slot keeps the other two.
-/

namespace BtcLean.Impl.ISA.X86.Eval.WitnessHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Script.Sighash
open BtcLean.Serialize
open ShaReply (argument)

set_option maxRecDepth 65536

variable {p : Permissions} {sp fs : Word} {m heap : Memory} {a b c : List UInt8}

/-- The three local hashes. -/
structure Slots (m : Memory) (sp : Word) (a b c : List UInt8) : Prop where
  /-- The outpoint hash. -/
  prevouts : argument m (sp + 176#64) 32#64 = a
  /-- The sequence hash. -/
  sequences : argument m (sp + 208#64) 32#64 = b
  /-- The output hash. -/
  outputs : argument m (sp + 240#64) 32#64 = c

/-- Copying into the first slot. -/
theorem Slots.first (h : Slots m sp a b c) (src : Word) :
    Slots (fetch m (sp + 176#64) src) sp (argument m src 32#64) b c :=
  ⟨put32_copy, (hash_other _ sp 176#64 208#64 _ _ _ _ (by decide)).trans h.sequences,
    (hash_other _ sp 176#64 240#64 _ _ _ _ (by decide)).trans h.outputs⟩

/-- Copying into the second slot. -/
theorem Slots.second (h : Slots m sp a b c) (src : Word) :
    Slots (fetch m (sp + 208#64) src) sp a (argument m src 32#64) c :=
  ⟨(hash_other _ sp 208#64 176#64 _ _ _ _ (by decide)).trans h.prevouts, put32_copy,
    (hash_other _ sp 208#64 240#64 _ _ _ _ (by decide)).trans h.outputs⟩

/-- Copying into the third slot. -/
theorem Slots.third (h : Slots m sp a b c) (src : Word) :
    Slots (fetch m (sp + 240#64) src) sp a b (argument m src 32#64) :=
  ⟨(hash_other _ sp 240#64 176#64 _ _ _ _ (by decide)).trans h.prevouts,
    (hash_other _ sp 240#64 208#64 _ _ _ _ (by decide)).trans h.sequences, put32_copy⟩

end BtcLean.Impl.ISA.X86.Eval.WitnessHash
