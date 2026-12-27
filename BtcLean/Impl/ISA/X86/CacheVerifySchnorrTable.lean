import BtcLean.Impl.ISA.Core.CacheTableSeat
import BtcLean.Impl.ISA.X86.CacheLookup
import BtcLean.Impl.ISA.X86.CacheStore
import BtcLean.Impl.ISA.X86.CacheVerifySchnorrMain

/-!
  # The caching Schnorr verifier with the code of the cache on x86-64

  Here the lookup and the storing of an entry are the linked functions
  `SignatureCache::Get` and `SignatureCache::Set`.

  Checked claims:
  * The function returns true for an entry of the table and calls the base
    class otherwise.
  * It returns the verdict of the base class. A checker that stores new entries
    adds the entry of a valid signature first.
  * All entries of the table still meet their condition.
-/

namespace BtcLean.Impl.ISA.X86.CacheVerifySchnorr

open BtcLean.Impl.Btcd.RiscV (Word readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (SignatureCache)
open CacheTables (Serves World)
open CacheVerify (block owned)
open Core (CacheImports CacheTable)
open ShaReply (argument)
open StackBlock (Within Nested spots)

set_option maxRecDepth 65536

variable {p : Permissions} {lib : Library} {sp guard this data len pub hash : Word}
  {s v w : State} {T : CacheTable} {I : CacheImports} {cache : SignatureCache}
  {digest key sig entry : List UInt8} {P : List UInt8 → Prop} {z b : Word × Nat}
  {post : State → Prop} {ok : Bool}

/-- From its entry the function returns true for an entry of the table and calls
the base class otherwise. -/
theorem searched (srv : Serves lib p T)
    (r : Request p sp s T.seat cache this data pub hash digest key sig)
    (world : World p (owned 104) sp s.fsBase T I guard s.mem) (sound : T.Sound P s.mem)
    (hit : P (cache.schnorrEntry digest key sig) → ∀ v,
      CallSite (sp + 112#64) s.fsBase s.regs (readLE s.mem (sp + 104#64) 8) v →
        (v.regs 0).truncate 8 = 1#8 →
        Changes (spots sp [owned 104] ++ T.moving) s.mem v.mem → T.Sound P v.mem →
          Served p lib post v)
    (miss : ∀ v, Missed p sp s T.seat (cache.schnorrEntry digest key sig)
      this data (word sig.length) pub hash v → T.Sound P v.mem → Served p lib post v) :
    Served p lib post s := by
  refine ask srv.sha r fun t q => ?_
  have whole : Within (owned 104) [owned 104] := by decide
  have slots {os : List (Word × Nat)} (fit : Within (owned 104) os) :
      Clear (spots sp os ++ T.quiet) T.slots (32 * T.size) := fun x mem =>
    (List.mem_append.mp mem).elim ((world.own T.slotRange (by simp)).2.2.clear fit x)
      (world.layout.quietSlots x)
  have sound1 : T.Sound P t.mem := sound.after world.layout q.mem fun x mem =>
    slots whole x (List.mem_append_left _ mem)
  have world1 := world.within q.mem whole
  have inner := world1.nested (d := 18446744073709551520#64) (y := CacheLookup.frame.zone)
    (by decide) (by decide)
  have shape : sp + 18446744073709551520#64 + 96#64 = sp := by
    rw [BitVec.add_assoc]; exact BitVec.add_zero sp
  have shape8 : sp + 18446744073709551520#64 + 88#64 = sp - 8 := by
    rw [BitVec.add_assoc]; exact (Eval.WitnessHash.link_eq sp).symm
  have bare : sp + 0#64 = sp := BitVec.add_zero sp
  obtain ⟨heap, call⟩ := q.call
  have link := call.link
  have top := call.top
  obtain ⟨pc, g, f, m, fs⟩ := t
  have a7 : g 7 = T.place := q.placeArg
  have a6 : g 6 = sp := q.entryArg
  have stored := q.stored
  have df : (g dfSlot).getLsbD 0 = false := q.direction
  obtain rfl : fs = s.fsBase := call.tls
  obtain rfl : pc = CacheLookup.here := call.pc
  dsimp only at sound1 world1 inner stored link top
  rw [top] at link
  refine CacheLookup.get srv (back := here + 111#64) inner (top.trans shape8.symm) a7
    (by rw [shape8]; exact link) df (by decide) ?_ ?_ fun u b found closed => ?_
  · rw [a6]
    refine ⟨r.room.loadTop 32 (by decide), ?_⟩
    unfold StackBlock.Away
    have : DisjointRead (sp + (18446744073709551520#64 + CacheLookup.frame.zone.1))
      CacheLookup.frame.zone.2 (sp + 0#64) 32 := DisjointRead.atOffsets sp (by decide)
    rwa [bare, ← BitVec.add_assoc] at this
  · rw [a6]
    intro x mem
    have := r.held.idleSlot 0#64 32 (by decide) x
    rw [bare] at this
    simp only [CacheTable.quiet, List.mem_cons, List.not_mem_nil, or_false] at mem
    exact this (by rcases mem with rfl | rfl <;> simp [CacheTable.moving])
  obtain ⟨site, result, delta⟩ := closed
  rw [shape] at site
  have keep : Changes (spots sp [((owned 104).1, 4264)] ++ T.quiet) m u.mem := by
    refine delta.parts fun x mem => ?_
    rcases List.mem_append.mp mem with mem | mem
    · obtain rfl : x = (sp + 18446744073709551520#64 + CacheLookup.frame.zone.1,
          CacheLookup.frame.zone.2) := List.mem_singleton.mp mem
      refine ⟨(sp + (owned 104).1, 4264), by simp [spots], ?_⟩
      rw [BitVec.add_assoc]
      exact .offsets (by decide)
    · exact ⟨x, List.mem_append_right _ mem, .refl⟩
  have sound2 : T.Sound P u.mem := sound1.after world.layout keep (slots (by decide))
  obtain ⟨one, two⟩ := q.told r ⟨site.pc, site.top, fun j mem =>
    (site.kept j mem).trans (call.kept j mem), site.tls, site.direction⟩
    (keep.mono fun x mem => by
      rcases List.mem_append.mp mem with mem | mem
      · exact List.mem_append_left _ mem
      · refine List.mem_append_right _ ?_
        simp only [CacheTable.quiet, List.mem_cons, List.not_mem_nil, or_false] at mem
        rcases mem with rfl | rfl <;> simp [CacheTable.moving])
  rcases found with rfl | ⟨rfl, has⟩
  · obtain ⟨v, path, near, missed⟩ := two (by rw [result]; rfl)
    exact .code path (miss v missed (sound2.after world.layout near fun x mem =>
      slots (by decide) x (List.mem_append_left _ mem)))
  · obtain ⟨v, path, site, bit, same, mem⟩ := one (by rw [result]; rfl)
    rw [a6, stored] at has
    exact .code path (hit (has.sound sound1) v site bit mem (same ▸ sound2))

/-- After the base class the function returns the verdict. A checker that
stores new entries passes the entry of a valid signature to
`SignatureCache::Set` first. The base class changed the range `b` below the
frame, where the cache has its stack too. -/
theorem Missed.finished (srv : Serves lib p T)
    (miss : Missed p sp s T.seat entry this data len pub hash v)
    (r : Request p sp s T.seat cache this data pub hash digest key sig)
    (world : World p z sp s.fsBase T I guard s.mem) (sound : T.Sound P v.mem)
    (site : CallSite sp s.fsBase (live s.regs sp) (here + 180#64) w)
    (bit : (w.regs 0).truncate 8 = if ok then 1#8 else 0#8)
    (delta : Changes (spots sp [b]) v.mem w.mem)
    (cover : Within z [owned 104, b]) (room : Within b [(18446744073709547448#64, 4168)])
    (frame : Apart (sp + b.1, b.2) (sp, 112)) (object : Apart (sp + b.1, b.2) (this + 40#64, 16))
    (add : ok = true → P entry)
    (next : ∀ u, CallSite (sp + 112#64) s.fsBase s.regs (readLE s.mem (sp + 104#64) 8) u →
      (u.regs 0).truncate 8 = (if ok then 1#8 else 0#8) →
      Changes (spots sp [b] ++ T.moving) v.mem u.mem → T.Sound P u.mem → Served p lib post u) :
    Served p lib post w := by
  have inB : Within z [b] := fun x mem => cover x (List.mem_cons_of_mem _ mem)
  have own : UserSpan p.writable (sp + b.1) b.2 :=
    CacheTables.part world.write b.1 b.2 (cover b (by simp))
  have guardAway : Apart (sp + b.1, b.2) (s.fsBase + 40#64, 8) :=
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
  obtain ⟨x, path, call, df, a7, a6, stored⟩ := miss.save r site bit store
    (q := (sp + b.1, b.2)) (by simpa [spots] using delta) own frame guardAway object
  refine .code path ?_
  have deep (o : Word) (n : Nat) (fit : (o - 18446744073709547448#64).toNat + n ≤ 4168) :
      (o - b.1).toNat + n ≤ b.2 := by
    have two := room (18446744073709547448#64, 4168) (by simp)
    have eq : o - b.1 = (o - 18446744073709547448#64) + (18446744073709547448#64 - b.1) := by
      bv_omega
    rw [eq, BitVec.toNat_add]
    dsimp only at two
    omega
  have deeper (o : Word) (n : Nat) (fit : (o - 18446744073709547448#64).toNat + n ≤ 4168) :
      (o - z.1).toNat + n ≤ z.2 := by
    have one := cover b (by simp)
    have two := deep o n fit
    have eq : o - z.1 = (o - b.1) + (b.1 - z.1) := by bv_omega
    rw [eq, BitVec.toNat_add]
    omega
  have low8 : sp - 8 = sp + 18446744073709551608#64 := Eval.WitnessHash.link_eq sp
  have link : Changes (spots sp [(18446744073709551608#64, 8)]) w.mem x.mem := by
    rw [call.mem]; exact push _ _
  have linkB : Changes (spots sp [b]) w.mem x.mem := link.parts fun y mem => by
    obtain rfl : y = (sp + 18446744073709551608#64, 8) := by simpa [spots] using mem
    exact ⟨(sp + b.1, b.2), by simp [spots], .offsets (deep _ _ (by decide))⟩
  have sound2 : T.Sound P x.mem := sound1.after world.layout linkB slots
  have world1 : World p z sp s.fsBase T I guard x.mem :=
    ((world.after miss.mem fun x mem => cover x (by
      rw [List.mem_singleton.mp mem]; simp)).within delta inB).within linkB inB
  have inner := world1.nested (d := 18446744073709551552#64) (y := CacheStore.frame.zone)
    (deeper _ _ (by decide)) (by decide)
  have shape : sp + 18446744073709551552#64 + 64#64 = sp := by
    rw [BitVec.add_assoc]; exact BitVec.add_zero sp
  have shape8 : sp + 18446744073709551552#64 + 56#64 = sp - 8 := by
    rw [low8, BitVec.add_assoc]; rfl
  have bare : sp + 0#64 = sp := BitVec.add_zero sp
  have linked := call.link
  have top := call.top
  obtain ⟨pc, g, f, m, fs⟩ := x
  obtain rfl : pc = CacheStore.here := call.pc
  obtain rfl : fs = s.fsBase := call.tls
  dsimp only at a7 a6 stored inner linked top sound2 linkB
  rw [top] at linked
  refine CacheStore.store srv (back := here + 202#64) inner (top.trans shape8.symm) a7
    (by rw [shape8]; exact linked) df (by decide) ?_ ?_ ?_ sound2
    (by rw [a6, stored]; exact add rfl) fun y back keep sound3 => ?_
  · rw [a6]
    exact r.room.loadTop 32 (by decide)
  · rw [a6]
    unfold StackBlock.Away
    have : DisjointRead (sp + (18446744073709551552#64 + CacheStore.frame.zone.1))
      CacheStore.frame.zone.2 (sp + 0#64) 32 := DisjointRead.atOffsets sp (by decide)
    rwa [bare, ← BitVec.add_assoc] at this
  · rw [a6]
    have := r.held.idleSlot 0#64 32 (by decide)
    rw [bare] at this
    exact fun x mem => this x (by rw [List.mem_singleton.mp mem]; simp [CacheTable.moving])
  rw [shape] at back
  have keep' : Changes (spots sp [b] ++ T.moving) m y.mem := by
    refine keep.parts fun x mem => ?_
    rcases List.mem_append.mp mem with mem | mem
    · obtain rfl : x = (sp + 18446744073709551552#64 + CacheStore.frame.zone.1,
          CacheStore.frame.zone.2) := List.mem_singleton.mp mem
      refine ⟨(sp + b.1, b.2), by simp [spots], ?_⟩
      rw [BitVec.add_assoc]
      exact .offsets (deep _ _ (by decide))
    · exact ⟨x, List.mem_append_right _ mem, .refl⟩
  have total := ((delta.trans linkB).mono fun _ mem => List.mem_append_left T.moving mem).trans
    keep'
  obtain ⟨u, more, out, mem, bit'⟩ := miss.saved r
    ⟨back.pc, back.top, fun j mem => (back.kept j mem).trans (call.kept j mem), back.tls,
      back.direction⟩
    (q := (sp + b.1, b.2)) (by simpa [spots] using total) own frame guardAway object
  exact .code more (next u out bit' (mem ▸ total) (mem ▸ sound3))

end BtcLean.Impl.ISA.X86.CacheVerifySchnorr
