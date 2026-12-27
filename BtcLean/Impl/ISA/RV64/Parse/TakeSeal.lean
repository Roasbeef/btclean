import BtcLean.Impl.ISA.RV64.Parse.ComputeTxid
import BtcLean.Impl.ISA.RV64.Parse.ComputeWtxid
import BtcLean.Impl.ISA.RV64.Parse.HasWitness
import BtcLean.Impl.ISA.RV64.Parse.Sealed

/-!
  # The object of a transaction during its construction in Core on RV64

  The constructor calls its three helpers when a growing part of the object is
  finished.

  Checked claims:
  * `leads_flagTx`: the check for witness data, under sealed permissions.
  * `leads_txidTx`, `leads_wtxidTx`: the two hashes, under sealed permissions.
  * `verdict_form`: the check tells the form of the transaction.
-/

namespace BtcLean.Impl.ISA.RV64.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Serialize
open Chain Wide

variable {p : Permissions} {set parts : Word → Prop} {lib : Library} {cell a : Word}
  {m heap : Memory} {r : Nat → Word} {tx : Tx} {al n k : Nat} {q : Word × Nat}

/-- A range outside the sealed bytes is still owned. -/
theorem owned_seal (h : Owned p.readable p.writable al q) (gap : ∀ y, Hits q y → ¬set y) :
    Owned (shut p set).readable (shut p set).writable al q :=
  ⟨h.toShown, h.write.1, fun i lt => ⟨h.write.2 i lt, gap _ (hits_offset lt)⟩⟩

/-- The bytes of the long parts and the first `n` bytes of the object. -/
def Done (parts : Word → Prop) (a : Word) (n : Nat) (y : Word) : Prop := parts y ∨ Hits (a, n) y

/-- The check tells the form of the transaction. -/
theorem verdict_form : verdict ((witnessStacks tx).map List.isEmpty) =
    if tx.isSegWit then 1#64 else 0#64 := by
  cases tx with
  | legacy => simp [verdict, witnessStacks, Tx.inputWitness, Tx.isSegWit]
  | empty => simp [verdict, witnessStacks, Tx.inputWitness, Tx.isSegWit]
  | segwit version ins outs time some =>
    rw [witnessStacks_segwit, verdict, ite_eq_right, Tx.isSegWit, ite_eq_left rfl]
    intro all
    obtain ⟨x, mem, full⟩ := some
    have := List.all_eq_true.mp all _ (List.mem_map_of_mem (List.mem_map_of_mem
      (List.mem_map_of_mem mem)))
    simp only [id, List.isEmpty_iff, List.map_eq_nil_iff] at this
    exact full this

/-- The witness stacks answer the questions of the check. -/
theorem probes_of {piles : List (List (List UInt8))}
    (h : Rows p (StackAt p) 104 (a + 80#64) piles m) :
    Rows p (Probe p) 104 a (piles.map List.isEmpty) m := by
  induction piles generalizing a with
  | nil => trivial
  | cons x xs ih =>
    refine ⟨Probe.of h.1, ih ?_⟩
    have := h.2
    rwa [BitVec.add_assoc, BitVec.add_comm 80#64, ← BitVec.add_assoc] at this

/-- The check for witness data. -/
theorem leads_flagTx (env : HashEnv p lib cell m) (link : (r 1).toNat % 2 = 0)
    (stack : Owned p.readable p.writable 16 (r 2 - 32#64, 32))
    (raw : RawAt (shut p (Done parts (r 10) 56)) (r 10) tx m)
    (gap : ∀ y, Hits (r 2 - 32#64, 32) y → ¬Done parts (r 10) 56 y) :
    Leads p lib ⟨coreRV64HasWitnessBase, r, m⟩
      (Sought r m (if tx.isSegWit then 1#64 else 0#64)) := by
  obtain ⟨object, ⟨header, c, first, second, room, _⟩, witness, _⟩ := raw
  rw [← verdict_form]
  refine Leads.unseal (set := Done parts (r 10) 56) env.cover env.host.bytes ?_
  have size : ((witnessStacks tx).map List.isEmpty).length = tx.body.inputs.val.length := by
    rw [List.length_map, witnessStacks, List.length_map, List.length_range]
  refine leads_hasWitness (env.seal _) link (owned_seal stack gap) header first
    (by rw [size]; exact second) ?_ (by rw [size]; exact room)
  rw [first] at witness
  exact probes_of witness

/-- The hash without witness data. -/
theorem leads_txidTx (env : HashEnv p lib cell m) (link : (r 1).toNat % 2 = 0)
    (stack : Owned p.readable p.writable 16 (r 2 - 4528#64, 4528))
    (body : BodyAt (shut p set) (r 11) tx m) (dst : Owned p.readable p.writable 1 (r 10, 32))
    (gap : Apart (r 2 - 4528#64, 4528) (r 10, 32))
    (short : (Codec.encode tx.body).length < 2 ^ 32)
    (one : ∀ y, Hits (r 2 - 4528#64, 4528) y → ¬set y) (two : ∀ y, Hits (r 10, 32) y → ¬set y) :
    Leads p lib ⟨coreRV64ComputeTxidBase, r, m⟩
      (Returned ⟨coreRV64ComputeTxidBase, r, m⟩ [(r 10, 32), (r 2 - 4528#64, 4528)] fun q heap =>
        q 10 = r 10 ∧ Spells (r 10) tx.txid.bytes heap) :=
  Leads.unseal env.cover env.host.bytes (leads_computeTxid (env.seal _) link
    (owned_seal stack one) body (owned_seal dst two) gap short)

/-- The hash with witness data. -/
theorem leads_wtxidTx (env : HashEnv p lib cell m) (link : (r 1).toNat % 2 = 0)
    (stack : Owned p.readable p.writable 16 (r 2 - 4528#64, 4528))
    (body : BodyAt (shut p set) (r 11) tx m) (dst : Owned p.readable p.writable 1 (r 10, 32))
    (gap : Apart (r 2 - 4528#64, 4528) (r 10, 32))
    (known : BytesAt (shut p set) (r 11 + 57#64) tx.txid.bytes m)
    (short : (Codec.encode tx).length < 2 ^ 32)
    (one : ∀ y, Hits (r 2 - 4528#64, 4528) y → ¬set y) (two : ∀ y, Hits (r 10, 32) y → ¬set y) :
    Leads p lib ⟨coreRV64ComputeWtxidBase, r, m⟩
      (Returned ⟨coreRV64ComputeWtxidBase, r, m⟩ [(r 10, 32), (r 2 - 4528#64, 4528)] fun q heap =>
        q 10 = r 10 ∧ Spells (r 10) tx.wtxid.bytes heap) :=
  Leads.unseal env.cover env.host.bytes (leads_computeWtxid (env.seal _) link
    (owned_seal stack one) body (owned_seal dst two) gap known short)

end BtcLean.Impl.ISA.RV64.Parse
