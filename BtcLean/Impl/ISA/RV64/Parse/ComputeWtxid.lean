import BtcLean.Impl.ISA.RV64.Parse.HashTx
import BtcLean.Impl.ISA.RV64.Chain.ByteLibrary

/-!
  # The witness transaction id in Core on RV64

  Checked claims:
  * `leads_computeWtxid`: `CTransaction::ComputeWitnessHash` stores the witness
    transaction id.
-/

namespace BtcLean.Impl.ISA.RV64.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Serialize
open Core.Sha (Buffered)
open Chain Wide

variable {p : Permissions} {lib : Library} {cell : Word} {m : Memory} {r : Nat → Word} {tx : Tx}

/-- The places of a call of the hasher. -/
local macro "site" : tactic => `(tactic| (constructor <;> rv_side))

/-- A change apart from the hasher. -/
local macro "away" : tactic => `(tactic| (simp only [↓readPut]; region))

/-- Bytes in a range that the program only reads stay. -/
theorem _root_.BtcLean.Impl.ISA.RV64.Chain.Given.spells {a : Word} {al n : Nat}
    {bytes : List UInt8} {heap : Memory} (h : Given p al (a, n)) (keep : Frozen p m heap)
    (length : bytes.length ≤ n) (same : Spells a bytes m) : Spells a bytes heap :=
  fun i lt => (h.byte keep (by omega)).trans (same i lt)

/-- Without witness data the two hashes agree. -/
theorem wtxid_plain (form : tx.isSegWit = false) : tx.wtxid = tx.txid := by
  cases tx with
  | legacy => rfl
  | empty => rfl
  | segwit => cases form

set_option maxRecDepth 65536 in
/-- `CTransaction::ComputeWitnessHash` stores the witness id of the transaction A1 at A0. -/
theorem leads_computeWtxid (env : HashEnv p lib cell m) (link : (r 1).toNat % 2 = 0)
    (stack : Owned p.readable p.writable 16 (r 2 - 4528#64, 4528))
    (body : BodyAt p (r 11) tx m) (dst : Owned p.readable p.writable 1 (r 10, 32))
    (gap : Apart (r 2 - 4528#64, 4528) (r 10, 32))
    (first : Given p 1 (r 11 + 57#64, 32)) (same : Spells (r 11 + 57#64) tx.txid.bytes m)
    (short : (Codec.encode tx).length < 2 ^ 32) :
    Leads p lib ⟨coreRV64ComputeWtxidBase, r, m⟩
      (Returned ⟨coreRV64ComputeWtxidBase, r, m⟩ [(r 10, 32), (r 2 - 4528#64, 4528)] fun q heap =>
        q 10 = r 10 ∧ Spells (r 10) tx.wtxid.bytes heap) := by
  have cover := env.cover
  have hasher := env.hasher
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes, null⟩ := env.host
  have ⟨shown, fixed⟩ := body.object
  have code' := env.code .computeWtxid
  cases form : tx.isSegWit with
  | false =>
    have segwit : readLE m (r 11 + 56#64) 1 = 0#64 := by
      rw [body.segwit, form, ite_eq_right Bool.false_ne_true]
    have ⟨from_, _⟩ := first
    rv_run code'
    rv_run code'
    have same := first.spells (by assumption) tx.txid.length_val.le same
    rv_call leads_copy (n := 32) (al := 1) (be := 1) bytes with q heap changes ⟨q10, copied⟩
    have code' := env.code .computeWtxid
    rv_run code'
    rv_run code'
    rv_return
    refine ⟨by rv_fact, ?_⟩
    rw [wtxid_plain form]
    exact same.copied copied tx.txid.length_val.le
  | true =>
  have segwit : readLE m (r 11 + 56#64) 1 = 1#64 := by
    rw [body.segwit, form, ite_eq_left rfl]
  rv_run code'
  rv_run code'
  rv_call leads_hasher cover hasher (site := by site) with q heap changes prior
  have code' := env.code .computeWtxid
  rv_run code'
  rv_call leads_hashTx (allow := true) (tx := tx) (h := r 2 + 18446744073709551456#64) env
    (sink := ⟨by rv_side, by rv_side, by rv_side, by rv_fact, by rv_side, by rv_side, by rv_side,
      by rv_side⟩)
    (fresh := buffered_across prior (rs := [(r 2 - 208#64, 16)]) (by region) (by region))
    (all := ite_eq_left rfl) (short := by exact short) with q heap changes prior
  have code' := env.code .computeWtxid
  rv_run code'
  rv_call leads_hasherFinalize cover hasher (site := by site) (al := 8)
    (prior := buffered_across prior (rs := [(r 2 - 192#64, 32)]) (by region) (by away))
    with q heap changes digest
  have code' := env.code .computeWtxid
  rv_run code'
  rv_call leads_hasherReset cover hasher (site := by site) with q heap changes prior
  obtain ⟨prior, same⟩ := prior
  have digest := spells_across digest changes (Sha256.sha256_length _) (by region)
  have code' := env.code .computeWtxid
  rv_run code'
  rv_call leads_hasherWrite cover hasher (site := by site) (al := 8)
    (prior := by simp only [↓readPut]; exact prior) (text := by simp only [↓readPut]; exact digest)
    (length := Sha256.sha256_length _) (small := by decide) with q heap changes prior
  obtain ⟨prior, same⟩ := prior
  have code' := env.code .computeWtxid
  rv_run code'
  rv_call leads_hasherFinalize cover hasher (site := by site) (al := 8)
    (prior := by simp only [↓readPut]; exact prior) with q heap changes digest
  have code' := env.code .computeWtxid
  rv_run code'
  rv_call leads_copy (n := 32) (al := 8) (be := 1) bytes with q heap changes ⟨q10, copied⟩
  have code' := env.code .computeWtxid
  rv_run code'
  rv_run code'
  rv_return
  exact ⟨trivial, digest.copied copied (Sha256.sha256_length _).le⟩

end BtcLean.Impl.ISA.RV64.Parse
