import BtcLean.Impl.ISA.RV64.Chain.CheckWitness.Nonce
import BtcLean.Impl.ISA.RV64.Chain.Hasher

/-!
  # The hash of the commitment in CheckWitnessMalleation of Core on RV64

  Checked claims:
  * `hashed`: the code stores the double hash of the witness root and the item at the place of
    the root.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.CheckWitness

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Core.Sha (Buffered)
open Wide

variable {p : Permissions} {lib : Library} {m mid heap : Memory}
  {r u : Nat → Word} {cell e : Word} {tx : Tx} {R : Hash256} {v : Bytes 32}

/-- The places of a call of the hasher. -/
local macro "site" : tactic => `(tactic| (constructor <;> rv_side))

/-- The message is short. -/
local macro "fits" : tactic => `(tactic|
  (simp only [List.length_append, List.length_nil, Hash256.length_val]; decide))

/-- A change apart from the hasher. -/
local macro "away" : tactic => `(tactic| (simp only [↓readPut]; region))

set_option maxRecDepth 65536 in
/-- The two hashes. -/
theorem hashed (host : Host p lib cell mid) (code : Linked p CoreBlockRV64.image mid)
    (hasher : Linked p hasherImage mid) (cover : lib.Covers (CoreSha.library p))
    (stack : Owned p.readable p.writable 16 (r 2 - 16688#64, 16688))
    (root : Spells (r 2 - 304#64) R.bytes mid) (item : Item p tx e v mid)
    (u2 : u 2 = r 2 - 304#64) (u19 : u 19 = e) (u22 : u 22 = r 2 - 304#64) :
    Leads p lib ⟨coreRV64CheckWitnessMalleationBase + 502#64, u, mid⟩
      (Reached (coreRV64CheckWitnessMalleationBase + 628#64) fun q heap =>
        Changes [(r 2 - 4400#64, 4328)] mid heap ∧ Frozen p mid heap ∧
          Spells (r 2 - 304#64) (witnessCommitment R v).bytes heap ∧
          Keeps (2 :: 8 :: 9 :: 18 :: 20 :: 22 :: untouched) q u) := by
  obtain ⟨_, shown, fixed, s, first, ⟨⟨shown', fixed'⟩, f, first', last', text⟩⟩ := item
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes, null⟩ := host
  have code' := code .checkWitnessMalleation
  have later : Later p mid mid := .refl
  rv_run code'
  refine leads_pause (known := fun fin => (Changes [(r 2 - 208#64, 104)] mid fin ∧
    Spells (r 2 - 304#64) R.bytes fin) ∧ Linked p CoreBlockRV64.image fin ∧
    Linked p hasherImage fin ∧ Later p mid fin ∧ BytesAt p f v.val fin)
    ⟨?_, by assumption, by assumption, by assumption, by assumption⟩ ?_
  · exact ⟨by region, spells_across (rs := [(r 2 - 208#64, 104)]) root (by region) R.length_val
      (by region)⟩
  clear code hasher later code' text root
  rintro fin ⟨⟨stores, root⟩, code, hasher, later, text⟩
  have source : Shown p.readable 1 (f, 32) := by
    have := text.given.shown
    rwa [v.length_val] at this
  have sourceFixed : Fixed p.writable (f, 32) := by
    have := text.given.fixed
    rwa [v.length_val] at this
  rv_call leads_hasher cover hasher (site := by site) with q heap changes prior
  have code' := code .checkWitnessMalleation
  have root := spells_across root changes R.length_val (by region)
  rw [show r 2 - 304#64 = r 2 + 18446744073709551312#64 by bv_omega] at root
  rv_run code'
  rv_call leads_hasherWrite cover hasher (site := by site) (al := 8) (prior := prior)
    (text := by simp only [↓readPut]; exact root) (length := R.length_val)
    (small := by decide) with q heap changes prior
  obtain ⟨prior, -⟩ := prior
  have code' := code .checkWitnessMalleation
  rv_run code'
  rw [add_sub_cancel_word, v.length_val]
  rv_call leads_hasherWrite cover hasher (site := by site) (al := 1) (prior := prior)
    (text := by simp only [↓readPut]; exact text.same) (length := v.length_val)
    (small := by fits) with q heap changes prior
  obtain ⟨prior, -⟩ := prior
  have code' := code .checkWitnessMalleation
  rv_run code'
  rv_call leads_hasherFinalize cover hasher (site := by site) (al := 8) (prior := prior)
    with q heap changes digest
  have code' := code .checkWitnessMalleation
  rv_run code'
  rv_call leads_hasherReset cover hasher (site := by site) with q heap changes prior
  obtain ⟨prior, same⟩ := prior
  have digest := spells_across digest changes (Sha256.sha256_length _) (by region)
  have code' := code .checkWitnessMalleation
  rv_run code'
  rv_call leads_hasherWrite cover hasher (site := by site) (al := 8)
    (prior := by simp only [↓readPut]; exact prior)
    (text := by simp only [↓readPut]; exact digest) (length := Sha256.sha256_length _)
    (small := by decide) with q heap changes prior
  obtain ⟨prior, same⟩ := prior
  have code' := code .checkWitnessMalleation
  rv_run code'
  rv_call leads_hasherFinalize cover hasher (site := by site) (al := 8)
    (prior := by simp only [↓readPut]; exact prior) with q heap changes digest
  have message : (witnessCommitment R v).bytes =
      Sha256.sha256 ([] ++ Sha256.sha256 ([] ++ R.bytes ++ v.val)) := by
    simp only [List.nil_append]
    rfl
  refine .done ⟨rfl, ?_, by assumption, ?_, ?_⟩
  · dsimp only
    region
  · rw [message, show r 2 - 304#64 = r 2 + 18446744073709551312#64 by bv_omega]
    exact digest
  · dsimp only
    rv_keeps

end BtcLean.Impl.ISA.RV64.Chain.CheckWitness
