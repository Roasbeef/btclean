import BtcLean.Impl.ISA.X86.SchnorrHashOne
import BtcLean.Impl.ISA.X86.SchnorrHashReply
import BtcLean.Impl.ISA.X86.SchnorrHashReturn

/-!
  # Both exits of x86-64 SignatureHashSchnorr

  Every write after the prologue lies in a few ranges of the frame, the
  result buffer and the output cache. The saved registers, the guard and
  the return link lie outside them.

  Checked claims:
  * Each exit gives the reply of the routine.
-/

namespace BtcLean.Impl.ISA.X86.SchnorrHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Hasher (slots)
open BtcLean.Script.Sighash (ScriptPathExtension)
open BtcLean.Serialize
open Core.Bip341
open Hasher
open StackBlock (spots spots_block clearSpot)
open ShaReply (argument)
open CoreSha (library)

set_option maxRecDepth 65536

variable {p : Permissions} {sp dst exec tx row cache_ coin data : Word} {s t : State}
  {i : Nat} {body : TxBody} {input : TxIn} {outs : List TxOut} {out : TxOut} {kind : UInt8}
  {annex : Option (List UInt8)} {ext : Option ScriptPathExtension} {hash : Option Hash256}
  {m : Memory} {rs : List (Word × Nat)} {g : Nat → Word}

/-- The ranges of the frame that change after the prologue. -/
def touched : List (Word × Nat) := (112#64, 32) :: changing

/-- All ranges that change after the prologue. -/
def total (dst exec sp : Word) : List (Word × Nat) := (dst, 32) :: cache exec ++ spots sp touched

/-- The memory after the prologue. -/
abbrev started (sp : Word) (s : State) : Memory :=
  framed s.mem sp (readLE s.mem (s.fsBase + 40#64) 8) s.regs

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

variable (r : Request p sp s dst exec tx row cache_ coin data i body input outs out kind
  annex ext)

include r

/-- All changed ranges are writable. -/
theorem Request.writable : ∀ q ∈ total dst exec sp, UserSpan p.writable q.1 q.2 := by
  intro q mem
  rcases List.mem_cons.mp mem with rfl | mem
  · exact r.write
  rcases List.mem_append.mp mem with mem | mem
  · exact cache_own r.env r.cacheWrite q (List.mem_append_left _ mem)
  · obtain ⟨o, inside, rfl⟩ := List.mem_map.mp mem
    exact r.env.store o.1 o.2 (sound o inside)

/-- The guard is outside all changed ranges. -/
theorem Request.guard_clear : Clear (total dst exec sp) (s.fsBase + 40#64) 8 := by
  intro q mem
  rcases List.mem_cons.mp mem with rfl | mem
  · exact r.apart.1
  rcases List.mem_append.mp mem with mem | mem
  · simp only [cache, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact r.hashApart.1
    · exact r.flagApart.1
  · exact r.guard.2.clear sound q mem

/-- The return link is outside all changed ranges. -/
theorem Request.link_clear : Clear (total dst exec sp) (sp + 424#64) 8 := by
  intro q mem
  rcases List.mem_cons.mp mem with rfl | mem
  · exact r.apart.2.1
  rcases List.mem_append.mp mem with mem | mem
  · simp only [cache, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact r.hashApart.2
    · exact r.flagApart.2
  · exact clearSpot sp 424#64 8 (by decide) q mem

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
    (h : Point routine sp s.fsBase m rs g (if reject then 172#64 else 175#64) t)
    (change : Changes (total dst exec sp) (started sp s) t.mem)
    (result : (if reject then 0 else resize false (g 15)) = if hash.isSome then 1 else 0)
    (stored : ∀ x, hash = some x → argument t.mem dst 32#64 = x.bytes)
    (given : ExecData (user p) routine.zone sp t.mem exec i body annex ext) :
    Served p (library p) (Reply p sp s dst exec i body annex ext hash) t := by
  have done := framed_changes s.mem sp (readLE s.mem (s.fsBase + 40#64) 8) s.regs
  have in0 : Within routine [(0#64, 424)] := by decide
  have held := (framed_kept s.mem sp (readLE s.mem (s.fsBase + 40#64) 8) s.regs).after change
    r.slots_clear
  have env := (r.env.within done in0).after change r.writable
  have guard := (change.read r.guard_clear).trans (r.guard.keep done in0)
  have link := (change.read r.link_clear).trans
    (done.read (clearSpot sp 424#64 8 (by decide)))
  have stack : UserSpan p.readable sp 432 := by simpa using r.stack.field 0 432 (by decide)
  obtain ⟨u, path, e1, e2, e3, e4, e5, e6, e7⟩ :=
    finish reject h env held stack r.guard.1 guard link r.link
  refine .code path (.done ⟨?_, ?_, e7, e3, e5, e6.trans result, ?_, ?_, ?_⟩)
  · rw [r.top]
    exact e1
  · rw [r.top, BitVec.add_assoc]
    exact e4
  · rw [e2]
    exact stored
  · rw [e2]
    exact given
  · rw [e2]
    have first := spots_block (z := routine.zone) (rs := []) (os := [(0#64, 424)]) done in0
    exact (first.mono (by simp)).trans
      (spots_block (z := routine.zone) (rs := (dst, 32) :: cache exec) change sound)

end BtcLean.Impl.ISA.X86.SchnorrHash
