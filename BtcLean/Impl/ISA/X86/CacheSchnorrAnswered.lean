import BtcLean.Impl.ISA.X86.CacheRevealed
import BtcLean.Impl.ISA.X86.CacheVerifySchnorrTable
import BtcLean.Impl.ISA.X86.SchnorrAnswer

/-!
  # The caching Schnorr verifier meets its contract on x86-64

  The verifier runs with the code of the signature cache. Its caller does not
  see the table. Each entry of the table meets a condition `P`. The entry of
  this signature meets it exactly if the signature is valid.

  Checked claims:
  * The verifier returns the BIP340 verdict, with and without the permission to
    store new entries.
  * The caller sees changes of the stack only.
  * The table still meets the condition.
-/

namespace BtcLean.Impl.ISA.X86.CacheVerifySchnorr

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Script (SignatureCache)
open BtcLean.Secp256k1 (Schnorr.verify)
open CacheTables (Installed Serves World)
open CacheVerify (owned)
open Core (CacheImports CacheTable)
open Core.SecpParse (Faithful)
open StackBlock (Within spots)

set_option maxRecDepth 65536

/-- The stack that the verifier needs, measured from its stack pointer. -/
abbrev whole : Word × Nat := (deep.1, 49376)

variable {q p : Permissions} {lib low : Library} {blank : Memory}
  {sp this data pub hash : Word} {digest key sig : List UInt8} {s : State} {T : CacheTable}
  {I : CacheImports} {cache : SignatureCache} {P : List UInt8 → Prop}
  {encode : Secp256k1.Point → Vector UInt8 64} {pair : Nat → Nat → Vector UInt8 64}

/-- From its entry to its return, the function gives the BIP340 verdict if the
entry of the signature meets the condition of the table exactly for a valid
signature. -/
theorem answered (srv : Serves low p T) (behind : Behind q T.regions blank lib low)
    (cover : lib.Covers (XOnly.library q encode)) (rep : Faithful encode pair)
    (h : Installed q p T I s.mem) (sound : T.Sound P s.mem)
    (c : Request q sp (hidden T.regions blank s) (.salts T.place) cache this data pub hash
      digest key sig)
    (b : Below q sp s.fsBase (hidden T.regions blank s).mem [] this data pub hash)
    (size : sig.length = 64)
    (good : P (cache.schnorrEntry digest key sig) ↔ Schnorr.verify key digest sig = true) :
    Served p low (fun u => Answer sp (hidden T.regions blank s) [] (Schnorr.verify key digest sig)
      (hidden T.regions blank u) ∧ Installed q p T I u.mem ∧ T.Sound P u.mem) s := by
  have r := h.schnorr c
  have read : UserSpan q.readable (sp + whole.1) whole.2 := b.room.load _ _ (by decide)
  have write : UserSpan q.writable (sp + whole.1) whole.2 := b.room.store _ _ (by decide)
  have world := h.world (z := whole) (fs := s.fsBase) r.room.aligned r.texts.services read write
    ⟨b.globals.guard.1, b.globals.guard.2.clear (os := [whole]) (by decide)
      (sp + whole.1, whole.2) (by simp [spots])⟩
  have inner := world.nested (d := 0) (y := owned 104) (by decide) (by decide)
  rw [show sp + 0 = sp from BitVec.add_zero sp] at inner
  have linked : readLE (hidden T.regions blank s).mem (sp + 104#64) 8 =
      readLE s.mem (sp + 104#64) 8 := h.load (c.room.load 104#64 8 (by decide))
  -- What a caller sees at the return.
  have closed {ok : Bool} {u : State} (site : CallSite (sp + 112#64) s.fsBase s.regs
        (readLE s.mem (sp + 104#64) 8) u)
      (bit : (u.regs 0).truncate 8 = if ok then 1#8 else 0#8)
      (mem : Changes (spots sp [whole] ++ T.moving) s.mem u.mem) :
      Answer sp (hidden T.regions blank s) [] ok (hidden T.regions blank u) ∧
        Installed q p T I u.mem := by
    have both := h.changes (blank := blank) mem fun q mem => by
      obtain rfl : q = (sp + whole.1, whole.2) := by simpa [spots] using mem
      exact write
    refine ⟨⟨?_, bit, both.2.parts fun q mem => ?_⟩, both.1⟩
    · rw [linked]
      exact ⟨site.pc, site.top, site.kept, site.tls, site.direction⟩
    · obtain rfl : q = (sp + whole.1, whole.2) := by simpa [spots] using mem
      exact ⟨(sp + deep.1, deep.2), by simp [spots], .head (by decide)⟩
  have wide {o : Word × Nat} (fit : (o.1 - whole.1).toNat + o.2 ≤ whole.2) :
      ∀ x ∈ spots sp [o] ++ T.moving, ∃ w ∈ spots sp [whole] ++ T.moving, Part x w :=
    fun x mem => by
    rcases List.mem_append.mp mem with mem | mem
    · obtain rfl : x = (sp + o.1, o.2) := by simpa [spots] using mem
      exact ⟨(sp + whole.1, whole.2), by simp [spots], .offsets fit⟩
    · exact ⟨x, List.mem_append_right _ mem, .refl⟩
  refine searched srv r inner sound (fun found v site bit mem sound => ?_) fun v miss sound => ?_
  · have done := closed (ok := true) site bit (mem.parts (wide (by decide)))
    rw [good.mp found]
    exact .done ⟨done.1, done.2, sound⟩
  -- The function of the base class does not see the table.
  have keep : Changes (spots sp [owned 104]) (hidden T.regions blank s).mem
      (hidden T.regions blank v).mem :=
    (h.changes miss.mem (CacheVerify.own c.room (by decide))).2
  obtain ⟨heap, call⟩ := miss.call
  have hiddenCall := call.hidden (rs := T.regions) (blank := blank) (by
    rw [Eval.WitnessHash.link_eq]
    exact h.clear (c.room.load 18446744073709551608#64 8 (by decide)))
  have run := c.based (post := fun w => CallSite sp s.fsBase (live s.regs sp) (here + 180#64) w ∧
      (w.regs 0).truncate 8 = (if Schnorr.verify key digest sig then 1#8 else 0#8) ∧
        Changes (spots sp [under]) (hidden T.regions blank v).mem w.mem)
    (v := hidden T.regions blank v) (g := live s.regs sp) cover rep b size
    hiddenCall miss.direction miss.sigArg miss.lenArg miss.keyArg miss.hashArg
    (by simpa using keep) fun w site bit delta => .done ⟨site, bit, delta⟩
  refine (run.unhide h.blind h.within behind).bind fun w back => ?_
  obtain ⟨⟨site, bit, seen⟩, fixed⟩ := back
  have delta := (fixed.same h.blind).changes seen
  refine miss.finished srv r world sound ⟨site.pc, site.top, site.kept, site.tls, site.direction⟩
    bit delta (by decide) (by decide) under_frame (under_away b.object.2) good.mpr
    fun u back bit mem sound => ?_
  have done := closed back bit ((miss.mem.parts (wide (by decide))).trans
    (mem.parts (wide (by decide))))
  exact .done ⟨done.1, done.2, sound⟩

end BtcLean.Impl.ISA.X86.CacheVerifySchnorr
