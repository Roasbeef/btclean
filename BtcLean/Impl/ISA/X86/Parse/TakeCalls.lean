import BtcLean.Impl.ISA.RV64.Parse.TakeSeal
import BtcLean.Impl.ISA.X86.Parse.ComputeHash
import BtcLean.Impl.ISA.X86.Parse.HasWitness
import BtcLean.Impl.ISA.X86.Parse.Sealed

/-!
  # The calls of the constructor of a transaction in Core on x86-64

  The constructor calls its three helpers when a growing part of the object is
  finished. Each of them runs under permissions that keep this part fixed.

  Checked claims:
  * `leads_flagTx`: the check for witness data, under sealed permissions.
  * `leads_txidTx`, `leads_wtxidTx`: the two hashes, under sealed permissions.
-/

namespace BtcLean.Impl.ISA.X86.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Parse (BodyAt RawAt Done shut owned_seal probes_of verdict_form)
open BtcLean.Impl.ISA.RV64.Chain (Spells witnessStacks)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Serialize
open Chain Wide

variable {p : Permissions} {set parts : Word → Prop} {lib : Library} {fs v : Word} {m : Memory}
  {r : Nat → Word} {f : Flags} {tx : Tx}

/-- A range outside the sealed bytes is still owned. -/
private theorem owned_shut {al : Nat} {q : Word × Nat} (h : Owned (reads p) (writes p) al q)
    (gap : ∀ y, Hits q y → ¬set y) :
    Owned (reads (shut p set)) (writes (shut p set)) al q := by
  have sealed := owned_seal (p := user p) h gap
  rw [← user_shut] at sealed
  exact sealed

/-- The check for witness data. -/
theorem leads_flagTx (env : HashEnv p lib fs v m) (link : Canonical (readLE m (r 4) 8))
    (df : Forward r) (stack : Owned (reads p) (writes p) 16 (r 4 - 24#64, 32))
    (raw : RawAt (shut (user p) (Done parts (r 7) 56)) (r 7) tx m)
    (gap : ∀ y, Hits (r 4 - 24#64, 32) y → ¬Done parts (r 7) 56 y) :
    Leads p lib ⟨coreAMD64HasWitnessBase, r, f, m, fs⟩
      (Returned saved ⟨coreAMD64HasWitnessBase, r, f, m, fs⟩ [(r 4 - 24#64, 24)]
        fun q _ => (q 0).truncate 8 = if tx.isSegWit then 1#8 else 0#8) := by
  rw [← user_shut] at raw
  obtain ⟨object, ⟨header, c, first, second, room, _⟩, witness, _⟩ := raw
  have size : ((witnessStacks tx).map List.isEmpty).length = tx.body.inputs.val.length := by
    rw [List.length_map, witnessStacks, List.length_map, List.length_range]
  have verdicts : (RV64.Parse.verdict ((witnessStacks tx).map List.isEmpty)).truncate 8 =
      if tx.isSegWit then 1#8 else 0#8 := by
    rw [verdict_form]
    split <;> rfl
  rw [← verdicts]
  refine Leads.unseal (set := Done parts (r 7) 56) ?_
  refine leads_hasWitness (env.seal _) link df (owned_shut stack gap) header first
    (by rw [size]; exact second) ?_ (by rw [size]; exact room)
  rw [first] at witness
  exact probes_of witness

/-- The hash without witness data. -/
theorem leads_txidTx (env : HashEnv p lib fs v m) (link : Canonical (readLE m (r 4) 8))
    (df : Forward r) (stack : Owned (reads p) (writes p) 16 (r 4 - 4520#64, 4528))
    (body : BodyAt (shut (user p) set) (r 6) tx m) (dst : Owned (reads p) (writes p) 1 (r 7, 32))
    (gap : Apart (r 4 - 4520#64, 4528) (r 7, 32))
    (short : (Codec.encode tx.body).length < 2 ^ 32)
    (one : ∀ y, Hits (r 4 - 4520#64, 4528) y → ¬set y) (two : ∀ y, Hits (r 7, 32) y → ¬set y) :
    Leads p lib ⟨coreAMD64ComputeTxidBase, r, f, m, fs⟩
      (Returned saved ⟨coreAMD64ComputeTxidBase, r, f, m, fs⟩
        [(r 4 - 4520#64, 4520), (r 7, 32)]
        fun q heap => q 0 = r 7 ∧ Spells (r 7) tx.txid.bytes heap) := by
  rw [← user_shut] at body
  exact Leads.unseal (leads_computeTxid (env.seal _) (env.seal _).code link df
    (owned_shut stack one) (owned_shut dst two) gap body short)

/-- The hash with witness data. -/
theorem leads_wtxidTx (env : HashEnv p lib fs v m) (link : Canonical (readLE m (r 4) 8))
    (df : Forward r) (stack : Owned (reads p) (writes p) 16 (r 4 - 4520#64, 4528))
    (body : BodyAt (shut (user p) set) (r 6) tx m) (dst : Owned (reads p) (writes p) 1 (r 7, 32))
    (gap : Apart (r 4 - 4520#64, 4528) (r 7, 32))
    (short : (Codec.encode tx).length < 2 ^ 32)
    (one : ∀ y, Hits (r 4 - 4520#64, 4528) y → ¬set y) (two : ∀ y, Hits (r 7, 32) y → ¬set y) :
    Leads p lib ⟨coreAMD64ComputeWtxidRestBase, r, f, m, fs⟩
      (Returned saved ⟨coreAMD64ComputeWtxidRestBase, r, f, m, fs⟩
        [(r 4 - 4520#64, 4520), (r 7, 32)]
        fun q heap => q 0 = r 7 ∧ Spells (r 7) tx.wtxid.bytes heap) := by
  rw [← user_shut] at body
  exact Leads.unseal (leads_computeWtxidRest (env.seal _) (env.seal _).code link df
    (owned_shut stack one) (owned_shut dst two) gap body short)

end BtcLean.Impl.ISA.X86.Parse
