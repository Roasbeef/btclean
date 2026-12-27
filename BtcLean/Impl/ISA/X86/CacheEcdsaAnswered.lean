import BtcLean.Impl.ISA.X86.CacheRevealed
import BtcLean.Impl.ISA.X86.CacheVerifyEcdsaTable
import BtcLean.Impl.ISA.X86.EcdsaAnswer

/-!
  # The caching ECDSA verifier meets its contract on x86-64

  The verifier runs with the code of the signature cache. Its caller does not
  see the table. Each entry of the table meets a condition `P`. The entry of
  this signature meets it exactly if the signature is valid.

  Checked claims:
  * The verifier returns the verdict of the consensus rule, with and without
    the permission to store new entries.
  * The caller sees changes of the stack only.
  * The table still meets the condition.
-/

namespace BtcLean.Impl.ISA.X86.CacheVerifyEcdsa

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Script (SignatureCache)
open BtcLean.Secp256k1 (Point Ecdsa.verifyEncoded)
open CacheTables (Installed Serves World)
open CacheVerify (owned owned_part)
open CheckSig
open Core (CacheImports CacheTable)
open Core.SecpParse (Faithful)
open StackBlock (Within spots)

set_option maxRecDepth 65536

/-- The stack that the verifier needs, measured from its stack pointer. -/
abbrev whole : Word × Nat := (18446744073709494096#64, 57608)

variable {q p : Permissions} {H : Heap (Data q)} {lib low : Library} {S : Word × Nat}
  {base blank : Memory} {sp checker a : Word} {mine : List (Word × Nat)} {k : Nat}
  {key digest body : List UInt8} {s : State} {T : CacheTable} {I : CacheImports}
  {cache : SignatureCache} {P : List UInt8 → Prop} {encode : Point → Vector UInt8 64}
  {sig : Nat → Nat → Vector UInt8 64}

/-- The stack of the verifier lies below the frame of the checker. -/
theorem whole_part : Part (cacheSp sp + whole.1, whole.2) (belowCheck sp) := by
  rw [BitVec.add_assoc]
  exact below_part _ _ (by decide)

/-- From its entry to its return, the function gives the verdict of the
consensus rule if the entry of the signature meets the condition of the table
exactly for a valid signature. -/
theorem answered (srv : Serves low p T) (behind : Behind q T.regions blank lib low)
    (heap : lib.Covers (heapLibrary H)) (cover : lib.Covers (secpLibrary q encode sig))
    (faithful : Faithful encode sig) (h : Installed q p T I s.mem) (sound : T.Sound P s.mem)
    (c : EcdsaCall q H T.place cache S base sp checker a mine k key digest body
      (hidden T.regions blank s))
    (good : P (cache.ecdsaEntry digest key body) ↔
      Ecdsa.verifyEncoded false key body digest = true) :
    Served p low (fun u => EcdsaAnswer (Ecdsa.verifyEncoded false key body digest)
      (hidden T.regions blank s) (hidden T.regions blank u) ∧ Installed q p T I u.mem ∧
        T.Sound P u.mem) s := by
  obtain ⟨_, ses'⟩ := c.ses
  have ses : Session q H lib S base s.fsBase := { ses' with cover := heap }
  have d := c.operands
  have r := h.ecdsa c.request
  have belowS := belowCheck_inside d.frame
  have inS := (whole_part (sp := sp)).trans belowS
  have read : UserSpan q.readable (cacheSp sp + whole.1) whole.2 :=
    span_part (r := (cacheSp sp + whole.1, whole.2)) ses.read inS (by norm_num)
  have write : UserSpan q.writable (cacheSp sp + whole.1) whole.2 :=
    span_part (r := (cacheSp sp + whole.1, whole.2)) ses.write inS (by norm_num)
  have ownWrite : ∀ r ∈ [belowCheck sp], UserSpan q.writable r.1 r.2 := fun r mem =>
    List.mem_singleton.mp mem ▸ span_part (r := belowCheck sp) ses.write belowS (by norm_num)
  have shape : cacheSp sp + 96#64 = sp := by
    rw [BitVec.add_assoc]; exact BitVec.add_zero sp
  have shape8 : cacheSp sp + 88#64 = sp - 8 := by
    rw [linkSlot_eq, BitVec.add_assoc]; rfl
  have top : s.regs 4 = cacheSp sp + 88#64 := r.top
  have back8 : s.regs 4 + 8 = sp := by
    rw [top, shape8]; exact BitVec.sub_add_cancel sp 8
  have linked : readLE (hidden T.regions blank s).mem (cacheSp sp + 88#64) 8 =
      readLE s.mem (cacheSp sp + 88#64) 8 := h.load (c.request.room.load 88#64 8 (by decide))
  have world := h.world (z := whole) r.room.aligned r.texts.services read write
    ⟨ses.tls, (ses.away.mono inS).reads⟩
  have inner := world.nested (d := 0) (y := owned 88) (by decide) (by decide)
  rw [show cacheSp sp + 0 = cacheSp sp from BitVec.add_zero _] at inner
  -- What a caller sees at the return.
  have closed {ok : Bool} {u : State} (site : CallSite (cacheSp sp + 96#64) s.fsBase s.regs
        (readLE s.mem (cacheSp sp + 88#64) 8) u)
      (bit : (u.regs 0).truncate 8 = if ok then 1#8 else 0#8)
      (mem : Changes (spots (cacheSp sp) [whole] ++ T.moving) s.mem u.mem) :
      EcdsaAnswer ok (hidden T.regions blank s) (hidden T.regions blank u) ∧
        Installed q p T I u.mem := by
    have both := h.changes (blank := blank) (rs := [belowCheck sp]) (mem.parts fun q mem => by
      rcases List.mem_append.mp mem with mem | mem
      · obtain rfl : q = (cacheSp sp + whole.1, whole.2) := by simpa [spots] using mem
        exact ⟨_, List.mem_append_left _ (List.mem_singleton_self _), whole_part⟩
      · exact ⟨q, List.mem_append_right _ mem, .refl⟩) ownWrite
    have mem2 := both.2
    rw [← back8] at mem2
    refine ⟨⟨?_, bit, mem2⟩, both.1⟩
    change CallSite (s.regs 4 + 8) s.fsBase s.regs
      (readLE (hidden T.regions blank s).mem (s.regs 4) 8) _
    rw [back8, top, linked]
    rw [shape] at site
    exact ⟨site.pc, site.top, site.kept, site.tls, site.direction⟩
  have wide {o : Word × Nat} (fit : (o.1 - whole.1).toNat + o.2 ≤ whole.2) :
      ∀ x ∈ spots (cacheSp sp) [o] ++ T.moving,
        ∃ w ∈ spots (cacheSp sp) [whole] ++ T.moving, Part x w := fun x mem => by
    rcases List.mem_append.mp mem with mem | mem
    · obtain rfl : x = (cacheSp sp + o.1, o.2) := by simpa [spots] using mem
      exact ⟨(cacheSp sp + whole.1, whole.2), by simp [spots], .offsets fit⟩
    · exact ⟨x, List.mem_append_right _ mem, .refl⟩
  refine searched srv r inner sound (fun found v site bit mem sound => ?_) fun v miss sound => ?_
  · have done := closed (ok := true) site bit (mem.parts (wide (by decide)))
    rw [good.mp found]
    exact .done ⟨done.1, done.2, sound⟩
  -- The function of the generic class does not see the table.
  have ownBelow : H.Owned (hidden T.regions blank s).mem (belowCheck sp).1 (belowCheck sp).2 :=
    d.work.owned ⟨S, by simp, belowS⟩
  have keep : H.Quiet [belowCheck sp] (hidden T.regions blank s).mem
      (hidden T.regions blank v).mem := by
    refine Heap.Quiet.changes ?_ fun r mem => List.mem_singleton.mp mem ▸ ownBelow
    refine (h.changes (rs := [belowCheck sp]) (miss.mem.parts fun q mem => ?_) ownWrite).2
    rcases List.mem_append.mp mem with mem | mem
    · obtain rfl : q = (cacheSp sp + (owned 88).1, (owned 88).2) := by simpa [spots] using mem
      exact ⟨_, List.mem_append_left _ (List.mem_singleton_self _),
        .trans (.head (by decide)) cacheBlock_part⟩
    · exact ⟨q, List.mem_append_right _ mem, .refl⟩
  obtain ⟨heap2, call⟩ := miss.call
  have hiddenCall := call.hidden (rs := T.regions) (blank := blank) (by
    rw [linkSlot_eq]
    exact h.clear (c.request.room.load 18446744073709551608#64 8 (by decide)))
  have run := d.based (post := fun w => CallSite (cacheSp sp) s.fsBase
      (live s.regs (cacheSp sp)) (here + 161#64) w ∧
      (w.regs 0).truncate 8 =
        (if Ecdsa.verifyEncoded false key body digest then (1 : BitVec 8) else 0) ∧
        Changes (spots (cacheSp sp) [underCache]) (hidden T.regions blank v).mem w.mem)
    (v := hidden T.regions blank v) (g := live s.regs (cacheSp sp)) ses c.held cover faithful
    c.code keep hiddenCall miss.direction miss.vecArg miss.keyArg miss.hashArg
    fun w site bit delta => .done ⟨site, bit, delta⟩
  refine (run.unhide h.blind h.within behind).bind fun w back => ?_
  obtain ⟨⟨site, bit, seen⟩, fixed⟩ := back
  have delta := (fixed.same h.blind).changes seen
  have under : Part (cacheSp sp + underCache.1, underCache.2) S := underCache_part.trans belowS
  refine miss.finished srv r world sound ⟨site.pc, site.top, site.kept, site.tls, site.direction⟩
    bit delta (by decide) (by decide) ?_ ?_ good.mpr fun u back bit mem sound => ?_
  · have := Apart.behind (a := cacheSp sp + underCache.1) (n := 96) (k := 57520) 57520#64
      (by decide) (by decide)
    rw [BitVec.add_assoc] at this
    simpa using this.symm
  · exact c.object.mono under
  · have total : Changes (spots (cacheSp sp) [whole] ++ T.moving) s.mem u.mem :=
      (miss.mem.parts (wide (by decide))).trans (mem.parts (wide (by decide)))
    have done := closed back bit total
    exact .done ⟨done.1, done.2, sound⟩

end BtcLean.Impl.ISA.X86.CacheVerifyEcdsa
