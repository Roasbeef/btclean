import BtcLean.Impl.ISA.Core.CacheTableSeat
import BtcLean.Impl.ISA.RV64.CacheLookup
import BtcLean.Impl.ISA.RV64.CacheStore
import BtcLean.Impl.ISA.RV64.CacheVerifySchnorrMain

/-!
  # The caching Schnorr verifier with the code of the cache on RV64

  Here the lookup and the storing of an entry are the linked functions
  `SignatureCache::Get` and `SignatureCache::Set`.

  Checked claims:
  * The function returns true for an entry of the table and calls the base
    class otherwise.
  * It returns the verdict of the base class. A checker that stores new entries
    adds the entry of a valid signature first.
  * All entries of the table still meet their condition.
-/

namespace BtcLean.Impl.ISA.RV64.CacheVerifySchnorr

open BtcLean.Impl.Btcd.RiscV (Word State readLE DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (SignatureCache)
open CacheTables (Serves World)
open CacheVerify (block Stack)
open Core (CacheImports CacheTable)
open CoreSpend (Calling CallSite)
open ShaReply (argument)
open StackBlock (Within Nested spots)

set_option maxRecDepth 65536

variable {p : Permissions} {lib : Library} {sp cell guard this data pub hash : Word}
  {s v w : State} {T : CacheTable} {I : CacheImports} {cache : SignatureCache}
  {digest key sig entry : List UInt8} {P : List UInt8 → Prop} {z b : Word × Nat}
  {post : State → Prop} {ok : Bool}

/-- From its entry the function returns true for an entry of the table and calls
the base class otherwise. -/
theorem searched (srv : Serves lib p T I)
    (r : Request p sp cell s T.seat cache this data pub hash digest key sig)
    (world : World p block sp T I cell guard s.mem) (sound : T.Sound P s.mem)
    (hit : P (cache.schnorrEntry digest key sig) → ∀ v,
      CallSite (sp + 112#64) s.regs (s.regs 1) v → v.regs 10 = 1 →
        Changes (spots sp [block] ++ T.moving) s.mem v.mem → T.Sound P v.mem → Served p lib post v)
    (miss : ∀ v, Missed p sp cell s T.seat (cache.schnorrEntry digest key sig)
      this data (word sig.length) pub hash v → T.Sound P v.mem → Served p lib post v) : Served p
        lib post s := by
  refine ask srv.sha r fun t q => ?_
  have whole : Within block [block] := by decide
  have slots {os : List (Word × Nat)} (fit : Within block os) :
      Clear (spots sp os ++ T.quiet) T.slots (32 * T.size) := fun x mem =>
    (List.mem_append.mp mem).elim ((world.own T.slotRange (by simp)).2.2.clear fit x)
      (world.layout.quietSlots x)
  have sound1 : T.Sound P t.mem := sound.after world.layout q.mem fun x mem =>
    slots whole x (List.mem_append_left _ mem)
  have world1 := world.within q.mem whole
  have inner := world1.nested (d := 18446744073709551440#64) (y := CacheLookup.routine.zone)
    (by decide) (by decide)
  have shape : sp + 18446744073709551440#64 + 176#64 = sp := by
    rw [BitVec.add_assoc]; exact BitVec.add_zero sp
  obtain ⟨pc, g, m⟩ := t
  have a0 : g 10 = T.place := q.placeArg
  have a1 : g 11 = sp + 24#64 := q.entryArg
  have link : g 1 = here + 84#64 := q.call.link
  have stored := q.stored
  obtain rfl : pc = CacheLookup.here := q.call.pc
  dsimp only at sound1 world1 inner stored
  refine CacheLookup.get srv inner (q.call.top.trans shape.symm) a0
    (by rw [link]; decide) ?_ ?_ fun u b found closed => ?_
  · rw [a1]
    refine ⟨Stack.part r.stack.read _ _ (by decide), ?_⟩
    unfold StackBlock.Away
    rw [BitVec.add_assoc]
    exact DisjointRead.atOffsets sp (by decide)
  · rw [a1]
    intro x mem
    have := r.held.idleSlot 24#64 32 (by decide) x
    simp only [CacheTable.quiet, List.mem_cons, List.not_mem_nil, or_false] at mem
    exact this (by rcases mem with rfl | rfl <;> simp [CacheTable.moving])
  obtain ⟨site, result, delta⟩ := closed
  rw [shape, link] at site
  have keep : Changes (spots sp [(block.1, 4576)] ++ T.quiet) m u.mem := by
    refine delta.parts fun x mem => ?_
    rcases List.mem_append.mp mem with mem | mem
    · obtain rfl : x = (sp + 18446744073709551440#64 + CacheLookup.routine.zone.1,
          CacheLookup.routine.zone.2) := List.mem_singleton.mp mem
      refine ⟨(sp + block.1, 4576), by simp [spots], ?_⟩
      rw [BitVec.add_assoc]
      exact .offsets (by decide)
    · exact ⟨x, List.mem_append_right _ mem, .refl⟩
  have sound2 : T.Sound P u.mem := sound1.after world.layout keep (slots (by decide))
  obtain ⟨one, two⟩ := q.told r ⟨site.pc, site.top, fun j mem =>
    (site.kept j mem).trans (q.call.kept j mem)⟩ (keep.mono fun x mem => by
      rcases List.mem_append.mp mem with mem | mem
      · exact List.mem_append_left _ mem
      · refine List.mem_append_right _ ?_
        simp only [CacheTable.quiet, List.mem_cons, List.not_mem_nil, or_false] at mem
        rcases mem with rfl | rfl <;> simp [CacheTable.moving])
  rcases found with rfl | ⟨rfl, has⟩
  · obtain ⟨v, path, same, missed⟩ := two result
    exact .code path (miss v missed (same ▸ sound2))
  · obtain ⟨v, path, site, bit, same, mem⟩ := one result
    rw [a1, stored] at has
    exact .code path (hit (has.sound sound1) v site bit mem (same ▸ sound2))

/-- After the base class the function returns the verdict. A checker that
stores new entries passes the entry of a valid signature to
`SignatureCache::Set` first. The base class changed the range `b` below the
frame, where the cache has its stack too. -/
theorem Missed.finished (srv : Serves lib p T I)
    (miss : Missed p sp cell s T.seat entry this data (word sig.length) pub hash v)
    (r : Request p sp cell s T.seat cache this data pub hash digest key sig)
    (world : World p z sp T I cell guard s.mem) (sound : T.Sound P v.mem)
    (site : CallSite sp (live s.regs sp cell) (here + 134#64) w)
    (bit : w.regs 10 = if ok then 1 else 0) (delta : Changes (spots sp [b]) v.mem w.mem)
    (cover : Within z [block, b]) (room : Within b [(18446744073709547040#64, 4576)])
    (frame : Apart (sp + b.1, b.2) (sp, 112)) (object : Apart (sp + b.1, b.2) (this + 40#64, 16))
    (add : ok = true → P entry)
    (next : ∀ u, CallSite (sp + 112#64) s.regs (s.regs 1) u → u.regs 10 = (if ok then 1 else 0) →
      Changes (spots sp [b] ++ T.moving) v.mem u.mem → T.Sound P u.mem → Served p lib post u) :
    Served p lib post w := by
  have inB : Within z [b] := fun x mem => cover x (List.mem_cons_of_mem _ mem)
  have own : Span p.writable (sp + b.1) b.2 :=
    CacheTables.part world.write b.1 b.2 (cover b (by simp))
  have guardAway : Apart (sp + b.1, b.2) (cell, 8) :=
    .of_reads (world.guardCell.area.2.clear inB (sp + b.1, b.2) (by simp [spots]))
  have slots : Clear (spots sp [b]) T.slots (32 * T.size) :=
    (world.own T.slotRange (by simp)).2.2.clear inB
  have sound1 : T.Sound P w.mem := sound.after world.layout delta slots
  by_cases store : ok = true ∧ readLE s.mem (this + 40#64) 1 ≠ 0
  swap
  · obtain ⟨u, path, back, mem, bit'⟩ := miss.back r site bit
      (fun yes => not_not.mp fun no => store ⟨yes, no⟩) (q := (sp + b.1, b.2))
      (by simpa [spots] using delta) own frame guardAway object
    exact .code path (next u back bit' (mem ▸ delta.mono fun _ mem => List.mem_append_left _ mem)
      (mem ▸ sound1))
  obtain ⟨rfl, store⟩ := store
  obtain ⟨x, path, call, a0, a1, stored⟩ := miss.save r site bit store (q := (sp + b.1, b.2))
    (by simpa [spots] using delta) own frame guardAway object
  refine .code path ?_
  have world1 : World p z sp T I cell guard w.mem :=
    (world.after miss.mem fun x mem => cover x (by
      rw [List.mem_singleton.mp mem]; simp)).within delta inB
  have deep : (18446744073709547040#64 - z.1).toNat + 4576 ≤ z.2 := by
    have one := cover b (by simp)
    have two := room (18446744073709547040#64, 4576) (by simp)
    have eq : 18446744073709547040#64 - z.1 =
        (18446744073709547040#64 - b.1) + (b.1 - z.1) := by
      bv_omega
    rw [eq, BitVec.toNat_add]
    dsimp only at one two
    omega
  have inner := world1.nested (d := 18446744073709551520#64) (y := CacheStore.frame.zone) deep
    (by decide)
  have shape : sp + 18446744073709551520#64 + 96#64 = sp := by
    rw [BitVec.add_assoc]; exact BitVec.add_zero sp
  obtain ⟨pc, g, m⟩ := x
  obtain rfl : pc = CacheStore.here := call.pc
  obtain rfl : m = w.mem := call.mem
  dsimp only at a0 a1
  refine CacheStore.store srv inner (call.top.trans shape.symm) a0 (by
    rw [show g 1 = here + 150#64 from call.link]; decide) ?_ ?_ sound1
    (by rw [a1, stored]; exact add rfl) fun y back keep sound2 => ?_
  · rw [a1]
    refine ⟨Stack.part r.stack.read _ _ (by decide), ?_⟩
    unfold StackBlock.Away
    rw [BitVec.add_assoc]
    exact DisjointRead.atOffsets sp (by decide)
  · rw [a1]
    exact fun x mem => r.held.idleSlot 24#64 32 (by decide) x (by
      rw [List.mem_singleton.mp mem]; simp [CacheTable.moving])
  rw [shape] at back
  have keep' : Changes (spots sp [b] ++ T.moving) w.mem y.mem := by
    refine keep.parts fun x mem => ?_
    rcases List.mem_append.mp mem with mem | mem
    · obtain rfl : x = (sp + 18446744073709551520#64 + CacheStore.frame.zone.1,
          CacheStore.frame.zone.2) := List.mem_singleton.mp mem
      refine ⟨(sp + b.1, b.2), by simp [spots], ?_⟩
      rw [BitVec.add_assoc]
      exact .offsets (room (18446744073709547040#64, 4576) (by simp))
    · exact ⟨x, List.mem_append_right _ mem, .refl⟩
  have total := (delta.mono fun _ mem => List.mem_append_left T.moving mem).trans keep'
  obtain ⟨u, more, out, mem, bit'⟩ := miss.saved r
    ⟨back.pc.trans call.link, back.top, fun j mem => (back.kept j mem).trans (call.kept j mem)⟩
    (q := (sp + b.1, b.2)) (by simpa [spots] using total) own frame guardAway object
  exact .code more (next u out bit' (mem ▸ total) (mem ▸ sound2))

end BtcLean.Impl.ISA.RV64.CacheVerifySchnorr
