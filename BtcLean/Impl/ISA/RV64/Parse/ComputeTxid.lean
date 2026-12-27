import BtcLean.Impl.ISA.RV64.Parse.HashTx

/-!
  # The transaction id in Core on RV64

  Checked claims:
  * `leads_computeTxid`: `CTransaction::ComputeHash` stores the transaction id.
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

set_option maxRecDepth 65536 in
/-- `CTransaction::ComputeHash` stores the id of the transaction A1 at A0. -/
theorem leads_computeTxid (env : HashEnv p lib cell m) (link : (r 1).toNat % 2 = 0)
    (stack : Owned p.readable p.writable 16 (r 2 - 4528#64, 4528))
    (body : BodyAt p (r 11) tx m) (dst : Owned p.readable p.writable 1 (r 10, 32))
    (gap : Apart (r 2 - 4528#64, 4528) (r 10, 32))
    (short : (Codec.encode tx.body).length < 2 ^ 32) :
    Leads p lib ⟨coreRV64ComputeTxidBase, r, m⟩
      (Returned ⟨coreRV64ComputeTxidBase, r, m⟩ [(r 10, 32), (r 2 - 4528#64, 4528)] fun q heap =>
        q 10 = r 10 ∧ Spells (r 10) tx.txid.bytes heap) := by
  have cover := env.cover
  have hasher := env.hasher
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes, null⟩ := env.host
  have code' := env.code .computeTxid
  rv_run code'
  rv_call leads_hasher cover hasher (site := by site) with q heap changes prior
  have code' := env.code .computeTxid
  rv_run code'
  rv_call leads_hashTx (allow := false) (tx := tx) (h := r 2 + 18446744073709551456#64) env
    (sink := ⟨by rv_side, by rv_side, by rv_side, by rv_fact, by rv_side, by rv_side, by rv_side,
      by rv_side⟩)
    (fresh := buffered_across prior (rs := [(r 2 - 208#64, 16)]) (by region) (by region))
    (all := ite_eq_right Bool.false_ne_true) (short := by exact short) with q heap changes prior
  have code' := env.code .computeTxid
  rv_run code'
  rv_call leads_hasherFinalize cover hasher (site := by site) (al := 8)
    (prior := buffered_across prior (rs := [(r 2 - 192#64, 32)]) (by region) (by away))
    with q heap changes digest
  have code' := env.code .computeTxid
  rv_run code'
  rv_call leads_hasherReset cover hasher (site := by site) with q heap changes prior
  obtain ⟨prior, same⟩ := prior
  have digest := spells_across digest changes (Sha256.sha256_length _) (by region)
  have code' := env.code .computeTxid
  rv_run code'
  rv_call leads_hasherWrite cover hasher (site := by site) (al := 8)
    (prior := by simp only [↓readPut]; exact prior) (text := by simp only [↓readPut]; exact digest)
    (length := Sha256.sha256_length _) (small := by decide) with q heap changes prior
  obtain ⟨prior, same⟩ := prior
  have code' := env.code .computeTxid
  rv_run code'
  rv_call leads_hasherFinalize cover hasher (site := by site) (al := 8)
    (prior := by simp only [↓readPut]; exact prior) with q heap changes digest
  have code' := env.code .computeTxid
  rv_run code'
  rv_call leads_copy (n := 32) (al := 8) (be := 1) bytes with q heap changes ⟨q10, copied⟩
  have code' := env.code .computeTxid
  rv_run code'
  rv_run code'
  rv_return
  exact ⟨trivial, digest.copied copied (Sha256.sha256_length _).le⟩

end BtcLean.Impl.ISA.RV64.Parse
