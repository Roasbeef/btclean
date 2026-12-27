import BtcLean.Impl.ISA.RV64.Chain.CheckWitness.Nonce
import BtcLean.Impl.ISA.X86.Chain.CheckWitness.Frame
import BtcLean.Impl.ISA.X86.Chain.Hasher
import BtcLean.Impl.ISA.X86.Chain.Objects

/-!
  # The hash of the commitment in CheckWitnessMalleation of Core on x86-64

  Checked claims:
  * `hashed`: the code stores the double hash of the witness root and the item at the place of
    the root.
-/

namespace BtcLean.Impl.ISA.X86.Chain.CheckWitness

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.RV64.Chain (BytesAt Later Spells add_sub_cancel_word buffered_across
  spells_across)
open BtcLean.Impl.ISA.RV64.Chain.CheckWitness (Item)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Core.Sha (Buffered)
open Wide

variable {p : Permissions} {lib : Library} {mid : Memory} {r u : Nat → Word} {fs e : Word}
  {tx : Tx} {R : Hash256} {v : Bytes 32} {g : Flags}

/-- The places of a call of the hasher. -/
local macro "site" : tactic => `(tactic| (constructor <;> x_side))

/-- The message is short. -/
local macro "fits" : tactic => `(tactic|
  (simp only [List.length_append, List.length_nil, Hash256.length_val]; decide))

/-- A change apart from the hasher. -/
local macro "away" : tactic => `(tactic| (simp only [↓readPut]; region))

/-- What the store before a call changed. -/
local macro "moved" : tactic => `(tactic| ((try simp only [↓readPut]) <;> region))

set_option maxRecDepth 65536 in
/-- The two hashes. -/
theorem hashed (host : Host p lib fs) (code : Linked p CoreBlockAMD64.image mid)
    (hasher : Linked p hasherImage mid) (cover : lib.Covers (CoreSha.library p))
    (stack : Owned (reads p) (writes p) 16 (r 4 - 16728#64, 16728)) (df : Forward u)
    (root : Spells (r 4 - 312#64) R.bytes mid) (item : Item (user p) tx e v mid)
    (u4 : u 4 = r 4 - 328#64) (u13 : u 13 = e) (u14 : u 14 = r 4 - 216#64)
    (u15 : u 15 = r 4 - 312#64) :
    Leads p lib ⟨coreAMD64CheckWitnessMalleationBase + 637#64, u, g, mid, fs⟩
      (Reached (coreAMD64CheckWitnessMalleationBase + 752#64) fs fun q heap =>
        Changes [(r 4 - 4432#64, 4360)] mid heap ∧ Frozen (user p) mid heap ∧
          Spells (r 4 - 312#64) (witnessCommitment R v).bytes heap ∧
          Keeps [3, 5, 12] q u ∧ q 4 = r 4 - 328#64 ∧
          Forward q) := by
  obtain ⟨_, shown, fixed, s, first, ⟨⟨shown', fixed'⟩, f, first', last', text⟩⟩ := item
  change Shown (reads p) 8 _ at shown
  change Fixed (writes p) _ at fixed
  change Shown (reads p) 8 _ at shown'
  change Fixed (writes p) _ at fixed'
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  have code' := code .checkWitnessMalleation
  have later : Later (user p) mid mid := .refl
  x_run code'
  x_clear heap changes zeros
  have root := spells_across (rs := [(r 4 - 216#64, 104)]) root (heap := heap) (by region)
    R.length_val (by region)
  clear zeros
  have source : Shown (reads p) 1 (f, 32) := by
    have := text.given.shown
    rwa [v.length_val] at this
  have sourceFixed : Fixed (writes p) (f, 32) := by
    have := text.given.fixed
    rwa [v.length_val] at this
  have code' := code .checkWitnessMalleation
  x_run code'
  x_call leads_hasher cover hasher (site := by site) with q heap changes prior
  have root := spells_across root (rs := [(r 4 - 4432#64, 4104), (r 4 - 216#64, 104)])
    (heap := heap) (by region) R.length_val (by region)
  rw [show r 4 - 312#64 = r 4 + 18446744073709551304#64 by bv_omega] at root
  have code' := code .checkWitnessMalleation
  x_run code'
  x_call leads_hasherWrite cover hasher (site := by site) (al := 8)
    (prior := buffered_across prior (rs := [(r 4 - 336#64, 8)]) (by moved) (by away))
    (text := by
      simp only [↓readPut]
      exact spells_across root (rs := [(r 4 - 336#64, 8)]) (by moved) R.length_val (by region))
    (length := R.length_val) (small := by decide) with q heap changes prior
  obtain ⟨prior, -⟩ := prior
  have code' := code .checkWitnessMalleation
  x_run code'
  rw [add_sub_cancel_word, v.length_val]
  x_call leads_hasherWrite cover hasher (site := by site) (al := 1)
    (prior := buffered_across prior (rs := [(r 4 - 336#64, 8)]) (by moved) (by away))
    (text := by simp only [↓readPut]; exact text.same) (length := v.length_val)
    (small := by fits) with q heap changes prior
  obtain ⟨prior, -⟩ := prior
  have code' := code .checkWitnessMalleation
  x_run code'
  x_call leads_hasherFinalize cover hasher (site := by site) (al := 8)
    (prior := buffered_across prior (rs := [(r 4 - 336#64, 8)]) (by moved) (by away))
    with q heap changes digest
  have code' := code .checkWitnessMalleation
  x_run code'
  x_call leads_hasherReset cover hasher (site := by site) with q heap changes prior
  obtain ⟨prior, same⟩ := prior
  have digest := spells_across digest
    (rs := [(r 4 - 4432#64, 4104), (r 4 - 216#64, 104)]) (heap := heap) (by region)
    (Sha256.sha256_length _) (by region)
  have code' := code .checkWitnessMalleation
  x_run code'
  x_call leads_hasherWrite cover hasher (site := by site) (al := 8)
    (prior := by
      simp only [↓readPut]
      exact buffered_across prior (rs := [(r 4 - 336#64, 8)]) (by moved) (by region))
    (text := by
      simp only [↓readPut]
      exact spells_across digest (rs := [(r 4 - 336#64, 8)]) (by moved)
        (Sha256.sha256_length _) (by region))
    (length := Sha256.sha256_length _) (small := by decide) with q heap changes prior
  obtain ⟨prior, same⟩ := prior
  have code' := code .checkWitnessMalleation
  x_run code'
  x_call leads_hasherFinalize cover hasher (site := by site) (al := 8)
    (prior := by
      simp only [↓readPut]
      exact buffered_across prior (rs := [(r 4 - 336#64, 8)]) (by moved) (by region))
    with q heap changes digest
  have message : (witnessCommitment R v).bytes =
      Sha256.sha256 ([] ++ Sha256.sha256 ([] ++ R.bytes ++ v.val)) := by
    simp only [List.nil_append]
    rfl
  refine reached ⟨by region, by assumption, ?_, by x_keeps, by x_fact, by x_fact⟩
  rw [message, show r 4 - 312#64 = r 4 + 18446744073709551304#64 by bv_omega]
  exact digest

end BtcLean.Impl.ISA.X86.Chain.CheckWitness
