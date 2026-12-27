import BtcLean.Impl.ISA.RV64.CacheRevealed
import BtcLean.Impl.ISA.RV64.CacheVerifyEcdsaTable
import BtcLean.Impl.ISA.RV64.EcdsaAnswer

/-!
  # The caching ECDSA verifier meets its contract on RV64

  The verifier runs with the code of the signature cache. Its caller does not
  see the table. Each entry of the table meets a condition `P`. The entry of
  this signature meets it exactly if the signature is valid.

  Checked claims:
  * The verifier returns the verdict of the consensus rule, with and without
    the permission to store new entries.
  * The caller sees changes of the stack only.
  * The table still meets the condition.
-/

namespace BtcLean.Impl.ISA.RV64.CacheVerifyEcdsa

open BtcLean.Impl.Btcd.RiscV (Word Memory State)
open BtcLean.Script (SignatureCache)
open BtcLean.Secp256k1 (Point Ecdsa.verifyEncoded)
open CacheTables (Installed Serves World)
open CacheVerify (block)
open Core (CacheImports CacheTable)
open Core.SecpParse (Faithful)
open CoreSpend
open StackBlock (Within spots)

set_option maxRecDepth 65536

/-- The stack that the verifier needs, measured from its stack pointer. -/
abbrev whole : Word × Nat := (18446744073709501248#64, 50480)

variable {q p : Permissions} {H : Heap (Data q)} {lib low : Library} {S : Word × Nat}
  {base blank : Memory} {cell sp checker a : Word} {mine : List (Word × Nat)} {k : Nat}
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
theorem answered (srv : Serves low p T I) (behind : Behind q T.regions blank lib low)
    (heap : lib.Covers (heapLibrary H)) (cover : lib.Covers (secpLibrary q encode sig))
    (faithful : Faithful encode sig) (h : Installed q p T I s.mem) (sound : T.Sound P s.mem)
    (c : EcdsaCall q H T.place cache S base cell sp checker a mine k key digest body
      (hidden T.regions blank s))
    (good : P (cache.ecdsaEntry digest key body) ↔
      Ecdsa.verifyEncoded false key body digest = true) :
    Served p low (fun u => EcdsaAnswer (Ecdsa.verifyEncoded false key body digest)
      (hidden T.regions blank s) (hidden T.regions blank u) ∧ Installed q p T I u.mem ∧
        T.Sound P u.mem) s := by
  obtain ⟨_, ses'⟩ := c.ses
  have ses : Session q H lib S base cell := { ses' with cover := heap }
  have d := c.operands
  have r := h.ecdsa c.request
  have belowS := belowCheck_inside d.frame
  have inS := (whole_part (sp := sp)).trans belowS
  have stack := ses.stack inS
  have shape : cacheSp sp + 112#64 = sp := by
    rw [BitVec.add_assoc]; exact BitVec.add_zero sp
  have top : s.regs 2 = sp := r.top.trans shape
  have world := h.world r.stack.aligned r.texts.services stack.1 stack.2
    ⟨ses.slotRead.2, (ses.slotAway.mono inS).reads⟩ r.gotEntry
    ⟨ses.tls.2, (ses.away.mono inS).reads⟩ r.round
  have inner := world.nested (d := 0) (y := block) (by decide) (by decide)
  rw [show cacheSp sp + 0 = cacheSp sp from BitVec.add_zero _] at inner
  -- What a caller sees at the return.
  have closed {ok : Bool} {u : State} (site : CallSite (cacheSp sp + 112#64) s.regs (s.regs 1) u)
      (bit : u.regs 10 = if ok then 1 else 0)
      (mem : Changes (spots (cacheSp sp) [whole] ++ T.moving) s.mem u.mem) :
      EcdsaAnswer ok (hidden T.regions blank s) (hidden T.regions blank u) ∧
        Installed q p T I u.mem := by
    have both := h.changes (blank := blank) (rs := [belowCheck sp]) (mem.parts fun q mem => by
      rcases List.mem_append.mp mem with mem | mem
      · obtain rfl : q = (cacheSp sp + whole.1, whole.2) := by simpa [spots] using mem
        exact ⟨_, List.mem_append_left _ (List.mem_singleton_self _), whole_part⟩
      · exact ⟨q, List.mem_append_right _ mem, .refl⟩) fun r mem =>
          List.mem_singleton.mp mem ▸ (ses.stack belowS).2
    refine ⟨⟨?_, bit, ?_⟩, both.1⟩
    · rw [shape] at site
      exact ⟨site.pc, site.top.trans top.symm, site.kept⟩
    · rw [show (hidden T.regions blank s).regs 2 = sp from top]
      exact both.2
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
    refine (h.changes (rs := [belowCheck sp]) (miss.mem.parts fun q mem => ?_) fun r mem =>
      List.mem_singleton.mp mem ▸ (ses.stack belowS).2).2
    rcases List.mem_append.mp mem with mem | mem
    · obtain rfl : q = (cacheSp sp + block.1, block.2) := by simpa [spots] using mem
      exact ⟨_, List.mem_append_left _ (List.mem_singleton_self _), cacheBlock_part⟩
    · exact ⟨q, List.mem_append_right _ mem, .refl⟩
  have run := d.based (post := fun w => CallSite (cacheSp sp) (live s.regs (cacheSp sp) cell)
      (here + 132#64) w ∧ w.regs 10 = (if Ecdsa.verifyEncoded false key body digest then 1 else 0) ∧
        Changes (spots (cacheSp sp) [underCache]) (hidden T.regions blank v).mem w.mem)
    (v := hidden T.regions blank v) (g := live s.regs (cacheSp sp) cell) ses c.held cover faithful
    c.code keep ⟨miss.call.pc, rfl, miss.call.link, miss.call.top, miss.call.kept⟩ miss.vecArg
    miss.keyArg miss.hashArg fun w site bit delta => .done ⟨site, bit, delta⟩
  refine (run.unhide h.blind h.within behind).bind fun w back => ?_
  obtain ⟨⟨site, bit, seen⟩, fixed⟩ := back
  have delta := (fixed.same h.blind).changes seen
  have under : Part (cacheSp sp + underCache.1, underCache.2) S := underCache_part.trans belowS
  refine miss.finished srv r world sound ⟨site.pc, site.top, site.kept⟩ bit delta (by decide)
    (by decide) ?_ ?_ good.mpr fun u back bit mem sound => ?_
  · have := Apart.behind (a := cacheSp sp + underCache.1) (n := 112) (k := 50368) 50368#64
      (by decide) (by decide)
    rw [BitVec.add_assoc] at this
    simpa using this.symm
  · exact c.object.mono under
  · have total : Changes (spots (cacheSp sp) [whole] ++ T.moving) s.mem u.mem :=
      (miss.mem.parts (wide (by decide))).trans (mem.parts (wide (by decide)))
    have done := closed back bit total
    exact .done ⟨done.1, done.2, sound⟩

end BtcLean.Impl.ISA.RV64.CacheVerifyEcdsa
