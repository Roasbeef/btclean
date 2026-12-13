import BtcLean.Impl.ISA.Core.Storage

/-!
  # Nested stack frames in Core's signature counter

  The counter keeps the opcode at SP+12 and iterator at SP+16.
  The reader owns the stack below SP. On x86-64 that includes the
  call's return slot. SP+24 and higher belong to the saved caller.

  Checked claims:
  * An isolated read avoids the reader frame and both output fields.
  * Each reader call preserves the code images, header and suffix
    outside the combined writable area.
  * An updated suffix inherits the original disjointness bound.
-/

namespace BtcLean.Impl.ISA.Core.Count

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Script

/-- The region below the saved guard contains the reader's stack
and both output references, with the specified depth below SP. -/
abbrev Outside (sp : Word) (depth : Nat) (p : Word) (n : Nat) : Prop :=
  DisjointRead (sp - word depth) (depth + 24) p n

/-- Only reads inside the combined writable region may change in the loop. -/
abbrev Changes (sp : Word) (depth : Nat) (m out : Memory) : Prop :=
  Framed m out (sp - word depth) (depth + 24)

/-- A reader invocation uses the same writable fields on every iteration. -/
def outputs (sp : Word) (depth : Nat) : Area := ⟨sp - word depth, sp + 16, sp + 12⟩

/-- The linked symbols and the end pointer are available at every iteration.
Their backing bytes and the guard avoid all writes in the loop. -/
structure Site (sp : Word) (depth : Nat) (m : Memory)
    (base : Word) (code : Array (BitVec 8)) (target : Word) (reader : Array (BitVec 8))
    (obj stop guard : Word) : Prop where
  /-- The counter image is linked at the caller. -/
  counter : Text.Mapped base code m
  /-- The token reader is linked at the call target. -/
  callee : Text.Mapped target reader m
  /-- The header describes a fixed end pointer. -/
  last : EndAt m obj stop
  /-- Counter bytes avoid the combined frame. -/
  text : Outside sp depth base code.size
  /-- Reader bytes avoid the combined frame. -/
  helper : Outside sp depth target reader.size
  /-- The object avoids the combined frame. -/
  header : Outside sp depth obj 32
  /-- The guard avoids the combined frame. -/
  canary : Outside sp depth guard 8

variable {sp p q stop obj guard base target : Word} {depth size n : Nat}
  {m mid out : Memory} {code reader : Array (BitVec 8)}
  {bytes rest : List UInt8}

/-- Two traces with the same writable region compose. -/
theorem join (a : Changes sp depth m mid) (b : Changes sp depth mid out) :
    Changes sp depth m out :=
  fun addr width away => (b addr width away).trans (a addr width away)

/-- Both images and the header survive a call whose writes stay below the guard. -/
theorem Site.after (h : Site sp depth m base code target reader obj stop guard)
    (frame : Changes sp depth m out) : Site sp depth out base code target reader obj stop guard :=
  ⟨frame.mapped h.text h.counter, frame.mapped h.helper h.callee, h.last.after frame h.header,
    h.text, h.helper, h.header, h.canary⟩

private theorem offset (sp : Word) (depth i : Nat) :
    sp - word depth + word (depth + i) = sp + word i := by
  rw [word, word, word, BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_add_cancel]

/-- Every read above or outside the loop's writes is also disjoint from
the callee's stack and both output fields. -/
theorem clear (h : Outside sp depth p n) (fits : size ≤ depth) :
    (outputs sp depth).Clear size p n := by
  have it := h.storeField (depth + 16) 8 (by omega)
  have dst := h.storeField (depth + 12) 4 (by omega)
  rw [offset] at it dst
  exact ⟨fun i hi => le_trans (by omega) (h i hi), it, dst⟩

/-- The caller can frame the whole call using the reader's preservation theorem. -/
theorem changes (keep : (outputs sp depth).Preserved size m out) (fits : size ≤ depth) :
    Changes sp depth m out := fun a k h => keep a k (clear h fits)

private theorem separate (sp : Word) (off width : Nat) (fits : size ≤ depth + off)
    (small : depth + off + width ≤ 2 ^ 64) :
    DisjointRead (sp - word depth) size (sp + word off) width := by
  rw [← offset sp depth off]
  intro i h
  rw [BitVec.add_assoc, BitVec.add_comm (sp - word depth), BitVec.add_sub_cancel,
    word, ← BitVec.ofNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

/-- A slot at or above the guard is outside the loop's writable region. -/
theorem above (sp : Word) (depth off width : Nat) (hi : 24 ≤ off)
    (fits : depth + off + width ≤ 2 ^ 64) :
    Outside sp depth (sp + word off) width :=
  separate sp off width (by omega) fits

/-- The loop's invariant supplies a disjoint frame and both arguments
for a call to the pinned reader at the current cursor. -/
theorem Site.entry (site : Site sp depth m base code target reader obj stop guard)
    (fits : size ≤ depth) (view : ScriptRange m p stop bytes)
    (data : Outside sp depth p bytes.length) (pos : readLE m (sp + 16) 8 = p) :
    (outputs sp depth).Entry size target reader m p stop bytes := by
  have limit : depth + 24 < 2 ^ 64 := lt_of_le_of_lt (site.canary 0 (by decide)) (BitVec.isLt _)
  exact ⟨separate sp 16 8 (depth := depth) (by omega) (by omega),
    separate sp 12 4 (depth := depth) (by omega) (by omega),
    DisjointRead.atOffsets sp (dst := 16) (src := 12) (by decide),
    clear site.helper fits, site.callee, clear data fits, view, pos⟩

/-- A suffix pointing to the same end remains outside the writable region. -/
theorem suffix (h : Outside sp depth p bytes.length) (view : ScriptRange m p stop bytes)
    (tail : ScriptRange out q stop rest) (short : rest.length ≤ bytes.length) :
    Outside sp depth q rest.length := by
  have eq : p + word (bytes.length - rest.length) = q := by
    apply BitVec.eq_of_toNat_eq
    have a := view.span
    have b := tail.span
    have c := stop.isLt
    rw [BitVec.toNat_add, word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
    omega
  rw [← eq]
  exact h.field _ _ (by omega)

end BtcLean.Impl.ISA.Core.Count
