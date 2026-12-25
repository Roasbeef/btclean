import BtcLean.Impl.ISA.RV64.SchnorrHashEntry
import BtcLean.Impl.ISA.RV64.SchnorrHashOne
import BtcLean.Impl.ISA.RV64.SchnorrHashReply
import BtcLean.Impl.ISA.RV64.SchnorrHashReturn

/-!
  # Both ways out of RV64 SignatureHashSchnorr

  The body ends at the assignment of false or at the guard check. Its
  writes leave the saved registers and the guard intact, so the epilogue
  returns to the caller.

  Checked claims:
  * Either exit returns with the reply that the caller expects.
-/

namespace BtcLean.Impl.ISA.RV64.SchnorrHash

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE DisjointRead)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script.Sighash (ScriptPathExtension)
open BtcLean.Serialize
open Core.Bip341
open Hasher
open StackBlock (spots spots_block clearSpot)
open ShaReply (argument)
open Eval.WitnessHash (below)
open CoreSha (library saved)

set_option maxRecDepth 65536

variable {p : Permissions} {sp cell dst exec tx row cache_ coin data : Word} {s t : State}
  {i : Nat} {body : TxBody} {input : TxIn} {outs : List TxOut} {out : TxOut} {kind : UInt8}
  {annex : Option (List UInt8)} {ext : Option ScriptPathExtension} {hash : Option Hash256}
  {m : Memory} {rs : List (Word × Nat)} {g : Nat → Word}

/-- The ranges of the frame that change after the prologue. -/
def touched : List (Word × Nat) := (0#64, 16) :: (88#64, 32) :: changing

/-- All ranges that change after the prologue. -/
def total (dst exec sp : Word) : List (Word × Nat) := (dst, 32) :: cache exec ++ spots sp touched

/-- The memory after the prologue. -/
abbrev started (sp cell : Word) (s : State) : Memory :=
  framed s.mem sp (readLE s.mem cell 8) s.regs

private theorem sound : Within routine touched := by decide

private theorem slots_within : Within routine (slots table own) := by decide

private theorem slots_apart : ∀ q ∈ slots table own, ∀ r ∈ touched,
    ∀ j : Fin q.2, r.2 ≤ (q.1 + BitVec.ofNat 64 j.val - r.1).toNat := by decide

/-- Writes in the frame are among all writes. -/
theorem local_total {os : List (Word × Nat)} (sub : ∀ q ∈ os, q ∈ touched) :
    ∀ r ∈ spots sp os, r ∈ total dst exec sp := by
  intro r mem
  obtain ⟨q, own, rfl⟩ := List.mem_map.mp mem
  exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_map.mpr ⟨q, sub q own, rfl⟩))

variable (r : Request p sp cell s dst exec tx row cache_ coin data i body input outs out kind
  annex ext)

include r

/-- All changed ranges are writable. -/
theorem Request.writable : ∀ q ∈ total dst exec sp, Span p.writable q.1 q.2 := by
  intro q mem
  rcases List.mem_cons.mp mem with rfl | mem
  · exact r.write
  rcases List.mem_append.mp mem with mem | mem
  · exact cache_own r.env r.cacheWrite q (List.mem_append_left _ mem)
  · obtain ⟨o, inside, rfl⟩ := List.mem_map.mp mem
    exact r.env.store o.1 o.2 (sound o inside)

/-- The guard is outside all changed ranges. -/
theorem Request.guard_clear : Clear (total dst exec sp) cell 8 := by
  intro q mem
  rcases List.mem_cons.mp mem with rfl | mem
  · exact r.apart.1
  rcases List.mem_append.mp mem with mem | mem
  · simp only [cache, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact r.cacheApart.1
    · exact r.cacheApart.2
  · exact r.guard.2.clear sound q mem

/-- The saved registers and the guard are outside all changed ranges. -/
theorem Request.slots_clear :
    ∀ q ∈ slots table own, Clear (total dst exec sp) (sp + q.1) q.2 := by
  intro q item z mem
  have inside : (sp + q.1, q.2) ∈ spots sp (slots table own) :=
    List.mem_map.mpr ⟨q, item, rfl⟩
  rcases List.mem_cons.mp mem with rfl | mem
  · exact (r.dest.2.clear slots_within _ inside).flip
  rcases List.mem_append.mp mem with mem | mem
  · simp only [cache, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact ((r.given.area.field 88 32 (by decide)).2.clear slots_within _ inside).flip
    · exact ((r.given.area.field 120 1 (by decide)).2.clear slots_within _ inside).flip
  · exact clearSpot sp q.1 q.2 (slots_apart q item) z mem

/-- The routine returns from either exit. -/
theorem Request.close (reject : Bool)
    (h : Point routine sp m rs g (if reject then 132#64 else 134#64) t)
    (change : Changes (total dst exec sp) (started sp cell s) t.mem) (global : g 23 = cell)
    (fixed : g 3 = s.regs 3 ∧ g 4 = s.regs 4)
    (result : (if reject then 0 else g 27) = if hash.isSome then 1 else 0)
    (stored : ∀ x, hash = some x → argument t.mem dst 32#64 = x.bytes)
    (given : ExecData p.readable routine.zone sp t.mem exec i body annex ext) :
    Served p (library p) (Reply p sp s dst exec i body annex ext hash) t := by
  have done := framed_changes s.mem sp (readLE s.mem cell 8) s.regs
  have in0 : Within routine [(0#64, 448)] := by decide
  have held := (framed_kept s.mem sp (readLE s.mem cell 8) s.regs).after change r.slots_clear
  have env := (r.env.within done in0).after change r.writable
  have guard := (change.read r.guard_clear).trans (r.guard.keep done in0)
  obtain ⟨u, path, e1, e2, e3, e4, e5⟩ :=
    finish reject h env held global ⟨r.round, r.guard.1⟩ guard r.link fixed
  refine .code path (.done ⟨e1, e3.trans r.top.symm, e5, e4.trans result, ?_, ?_, ?_⟩)
  · rw [e2]
    exact stored
  · rw [e2]
    exact given
  · rw [e2]
    have first := spots_block (z := routine.zone) (rs := []) (os := [(0#64, 448)]) done in0
    exact (first.mono (by simp)).trans
      (spots_block (z := routine.zone) (rs := (dst, 32) :: cache exec) change sound)

end BtcLean.Impl.ISA.RV64.SchnorrHash
