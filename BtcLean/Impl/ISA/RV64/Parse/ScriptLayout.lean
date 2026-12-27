import BtcLean.Impl.ISA.RV64.Parse.Made

/-!
  # Script objects that a reader has built on RV64

  Checked claims:
  * `made_short`: up to 28 bytes are in the object.
  * `made_long`: more bytes are in a block of the allocator.
-/

namespace BtcLean.Impl.ISA.RV64.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Core (Storage)
open CoreSpend (Data)
open Chain Wide

/-- A script object of 32 bytes. -/
def scriptLayout : RowLayout (List UInt8) where
  holds := ScriptAt
  step := 32
  live _ := True
  mono := Tighter.script

variable {p : Permissions} {H : Heap (Data p)} {far : Word → Prop} {a d : Word}
  {bytes : List UInt8} {m : Memory}

/-- A short script is in its object. -/
theorem made_short (few : bytes.length ≤ 28)
    (size : readLE m (a + 28#64) 4 = BitVec.ofNat 64 bytes.length) (text : Spells a bytes m) :
    Made H scriptLayout far a bytes m := by
  refine ⟨trivial, fun _ => False, fun _ no => no.elim, fun b out shown moved _ => ?_⟩
  have shown : Shown p.readable 8 (b, 32) := shown
  have top : b.toNat + 32 ≤ 2 ^ 64 := shown.read.1
  have size' := (moved.field 28 4 (by decide) fun _ _ _ => trivial).trans size
  have text' :=
    moved.spells (bytes := bytes) 0 (by simp [scriptLayout]; omega) (fun _ _ _ => trivial)
    (by simpa [word] using text)
  refine ⟨shut_given shown fun _ => .inr, by omega, b, .inl ⟨size', few, rfl⟩, ?_, by omega,
    by simpa [word] using text'⟩
  refine shut_given
    ⟨Nat.mod_one _, by have := shown.read.field 0 bytes.length (by omega); simpa using this⟩
      fun x hit => .inr ?_
  exact lt_of_lt_of_le hit (by simp [scriptLayout]; omega)

/-- A long script is in its own block. -/
theorem made_long (small : bytes.length < 2 ^ 31) (ptr : readLE m a 8 = d)
    (size : readLE m (a + 28#64) 4 = BitVec.ofNat 64 (bytes.length + 29))
    (text : Spells d bytes m) (shown : Shown p.readable 1 (d, bytes.length))
    (fits : d.toNat + bytes.length < 2 ^ 64) (own : H.Owned m d bytes.length)
    (new : ∀ x, Hits (d, bytes.length) x → ¬far x) : Made H scriptLayout far a bytes m := by
  refine ⟨trivial, Hits (d, bytes.length), fun x hit =>
    ⟨own.hit (r := (d, bytes.length)) hit, new x hit⟩,
    fun b out record moved keep => ?_⟩
  have size' := (moved.field 28 4 (by decide) fun _ _ _ => trivial).trans size
  have ptr' := moved.field 0 8 (by decide) fun _ _ _ => trivial
  simp only [word, BitVec.add_zero] at ptr'
  exact ⟨shut_given record fun _ => .inr, small, d, .inr ⟨size', ptr'.trans ptr⟩,
    shut_given shown fun _ => .inl, fits, fun i lt =>
      (keep _ (hits_offset lt)).trans (text i lt)⟩

end BtcLean.Impl.ISA.RV64.Parse
