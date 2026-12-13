import BtcLean.Impl.ISA.Core.CounterFrame

/-!
  # Entry memory of Core's signature counter

  The caller supplies a prevector and two linked symbols. Its stack
  reservation includes both the counter frame and the maximum depth
  below that frame while the token reader runs.

  Checked claims:
  * Initializing the stack establishes the loop site and preserves the
    represented input, including both forms of the prevector.
  * Initial stores and every loop iteration together preserve reads
    outside the complete stack reservation.
-/

namespace BtcLean.Impl.ISA.Core.Count

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Scan (Framed)

/-- A range lies outside the caller and reader frames together. -/
abbrev External (sp : Word) (depth size : Nat) (p : Word) (n : Nat) : Prop :=
  DisjointRead (sp - word depth) (depth + size) p n

/-- The original script, code and guard lie outside the reserved stack.
The reference and the byte pointer can coincide for inline storage. -/
structure Context (sp : Word) (depth size : Nat) (m : Memory)
    (base : Word) (code : Array (BitVec 8)) (target : Word) (reader : Array (BitVec 8))
    (obj data stop guard : Word) (bytes : List UInt8) : Prop where
  /-- The counter image starts at its relocated address. -/
  counter : Text.Mapped base code m
  /-- The reader image starts at the counter's call target. -/
  callee : Text.Mapped target reader m
  /-- The header points to the supplied bytes. -/
  storage : Storage m obj data bytes.length
  /-- The input bytes occupy a nonwrapping range. -/
  view : ScriptRange m data stop bytes
  /-- The caller does not overwrite either function. -/
  text : External sp depth size base code.size
  /-- The callee also retains its mapped code throughout the call. -/
  helper : External sp depth size target reader.size
  /-- The object remains outside both frames. -/
  header : External sp depth size obj 32
  /-- All script bytes lie outside both frames. -/
  script : External sp depth size data bytes.length
  /-- The live guard is separate from the stack copy. -/
  canary : External sp depth size guard 8

variable {sp p data stop obj guard base target : Word} {depth size n : Nat}
  {m mid out : Memory} {code reader : Array (BitVec 8)} {bytes : List UInt8}

/-- A read external to the entire reservation also avoids the counter frame. -/
theorem upper (safe : External sp depth size p n) : DisjointRead sp size p n := by
  have h := safe.storeField depth size (le_refl _)
  rwa [word, BitVec.sub_add_cancel] at h

/-- Any external read lies outside the loop's writable area. -/
theorem lower (safe : External sp depth size p n) (room : 24 ≤ size) : Outside sp depth p n :=
  fun i hi => le_trans (Nat.add_le_add_left room depth) (safe i hi)

/-- The stack initialization establishes both linked images and the
script and header invariants for the loop. -/
theorem Context.ready
    (ctx : Context sp depth size m base code target reader obj data stop guard bytes)
    (room : 24 ≤ size) (frame : Framed m mid sp size) :
    Site sp depth mid base code target reader obj stop guard ∧
    ScriptRange mid data stop bytes ∧ Outside sp depth data bytes.length := by
  have header := ctx.storage.after frame (upper ctx.header)
  have view := ctx.view.after (out := mid) (fun _ => frame.byte (upper ctx.script))
  exact ⟨⟨frame.mapped (upper ctx.text) ctx.counter, frame.mapped (upper ctx.helper) ctx.callee,
    header.endAt view, lower ctx.text room, lower ctx.helper room, lower ctx.header room,
    lower ctx.canary room⟩, view, lower ctx.script room⟩

/-- The whole function preserves every read outside the two frames. -/
theorem combined (room : 24 ≤ size) (frame : Framed m mid sp size)
    (writes : Changes sp depth mid out) :
    Framed m out (sp - word depth) (depth + size) :=
  fun a k h => (writes a k (lower h room)).trans (frame a k (upper h))

/-- The loop leaves the guard copy and all higher saved words intact. -/
theorem savedWord (writes : Changes sp depth mid out) {off : Word}
    (hi : 24 ≤ off.toNat) (fits : depth + off.toNat + 8 ≤ 2 ^ 64) :
    readLE out (sp + off) 8 = readLE mid (sp + off) 8 := by
  have safe := above sp depth off.toNat 8 hi fits
  rw [show word off.toNat = off by simp [word]] at safe
  exact writes _ _ safe

end BtcLean.Impl.ISA.Core.Count
