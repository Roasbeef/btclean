import BtcLean.Impl.ISA.RV64.CacheRevealed
import BtcLean.Impl.ISA.RV64.CacheVerifySchnorrTable
import BtcLean.Impl.ISA.RV64.SchnorrAnswer

/-!
  # The caching Schnorr verifier meets its contract on RV64

  The verifier runs with the code of the signature cache. Its caller does not
  see the table. Each entry of the table meets a condition `P`. The entry of
  this signature meets it exactly if the signature is valid.

  Checked claims:
  * The verifier returns the BIP340 verdict, with and without the permission to
    store new entries.
  * The caller sees changes of the stack only.
  * The table still meets the condition.
-/

namespace BtcLean.Impl.ISA.RV64.CacheVerifySchnorr

open BtcLean.Impl.Btcd.RiscV (Word Memory State)
open BtcLean.Script (SignatureCache)
open BtcLean.Secp256k1 (Schnorr.verify)
open CacheTables (Installed Serves World)
open CacheVerify (block)
open Core (CacheImports CacheTable)
open Core.SecpParse (Faithful)
open CoreSpend (CallSite)
open StackBlock (Within spots)

variable {q p : Permissions} {lib low : Library} {blank : Memory}
  {sp cell this data pub hash : Word} {digest key sig : List UInt8} {s : State} {T : CacheTable}
  {I : CacheImports} {cache : SignatureCache} {P : List UInt8 → Prop}
  {encode : Secp256k1.Point → Vector UInt8 64} {pair : Nat → Nat → Vector UInt8 64}

/-- From its entry to its return, the function gives the BIP340 verdict if the
entry of the signature meets the condition of the table exactly for a valid
signature. -/
theorem answered (srv : Serves low p T I) (behind : Behind q T.regions blank lib low)
    (cover : lib.Covers (XOnly.library q encode)) (rep : Faithful encode pair)
    (h : Installed q p T I s.mem) (sound : T.Sound P s.mem)
    (c : Request q sp cell (hidden T.regions blank s) (.salts T.place) cache this data pub hash
      digest key sig)
    (b : Below q sp cell (hidden T.regions blank s).mem [] this data pub hash)
    (size : sig.length = 64)
    (good : P (cache.schnorrEntry digest key sig) ↔ Schnorr.verify key digest sig = true) :
    Served p low (fun u => Answer sp (hidden T.regions blank s) [] (Schnorr.verify key digest sig)
      (hidden T.regions blank u) ∧ Installed q p T I u.mem ∧ T.Sound P u.mem) s := by
  have r := h.schnorr c
  have world := h.world r.stack.aligned r.texts.services b.read b.write b.globals.got r.gotEntry
    b.globals.guard r.round
  have inner := world.nested (d := 0) (y := block) (by decide) (by decide)
  rw [show sp + 0 = sp from BitVec.add_zero sp] at inner
  -- What a caller sees at the return.
  have closed {ok : Bool} {u : State} (site : CallSite (sp + 112#64) s.regs (s.regs 1) u)
      (bit : u.regs 10 = if ok then 1 else 0)
      (mem : Changes (spots sp [deep] ++ T.moving) s.mem u.mem) :
      Answer sp (hidden T.regions blank s) [] ok (hidden T.regions blank u) ∧
        Installed q p T I u.mem := by
    have both := h.changes (blank := blank) mem fun q mem => by
      obtain rfl : q = (sp + deep.1, deep.2) := by simpa [spots] using mem
      exact b.write
    exact ⟨⟨⟨site.pc, site.top, site.kept⟩, bit, both.2⟩, both.1⟩
  have wide {o : Word × Nat} (fit : (o.1 - deep.1).toNat + o.2 ≤ deep.2) :
      ∀ x ∈ spots sp [o] ++ T.moving, ∃ w ∈ spots sp [deep] ++ T.moving, Part x w := fun x mem => by
    rcases List.mem_append.mp mem with mem | mem
    · obtain rfl : x = (sp + o.1, o.2) := by simpa [spots] using mem
      exact ⟨(sp + deep.1, deep.2), by simp [spots], .offsets fit⟩
    · exact ⟨x, List.mem_append_right _ mem, .refl⟩
  refine searched srv r inner sound (fun found v site bit mem sound => ?_) fun v miss sound => ?_
  · have done := closed (ok := true) site bit (mem.parts (wide (by decide)))
    rw [good.mp found]
    exact .done ⟨done.1, done.2, sound⟩
  -- The function of the base class does not see the table.
  have keep : Changes (spots sp [block]) (hidden T.regions blank s).mem
      (hidden T.regions blank v).mem := (h.changes miss.mem (c.stack.own (by decide))).2
  have run := c.based (post := fun w => CallSite sp (live s.regs sp cell) (here + 134#64) w ∧
      w.regs 10 = (if Schnorr.verify key digest sig then 1 else 0) ∧
        Changes (spots sp [under]) (hidden T.regions blank v).mem w.mem)
    (v := hidden T.regions blank v) (g := live s.regs sp cell) cover rep b size
    ⟨miss.call.pc, rfl, miss.call.link, miss.call.top, miss.call.kept⟩ miss.sigArg miss.lenArg
    miss.keyArg miss.hashArg (by simpa using keep) fun w site bit delta => .done ⟨site, bit, delta⟩
  refine (run.unhide h.blind h.within behind).bind fun w back => ?_
  obtain ⟨⟨site, bit, seen⟩, fixed⟩ := back
  have delta := (fixed.same h.blind).changes seen
  refine miss.finished srv r world sound ⟨site.pc, site.top, site.kept⟩ bit delta (by decide)
    (by decide) under_frame (under_away b.object.2) good.mpr fun u back bit mem sound => ?_
  have done := closed back bit ((miss.mem.parts (wide (by decide))).trans
    (mem.parts (wide (by decide))))
  exact .done ⟨done.1, done.2, sound⟩

end BtcLean.Impl.ISA.RV64.CacheVerifySchnorr
