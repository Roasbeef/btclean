import BtcLean.Impl.ISA.RV64.VerifyKeyHashLaxWidth

/-!
  # Reading either RV64 INTEGER length

  Checked claims:
  * The checked branches agree with the independent length reader and payload test.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.Lax

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open Tokenizer (word)
open BtcLean.Secp256k1
open Core.SequencePool (signatureBuffer)

set_option maxRecDepth 2048

variable {r q : Nat → Word} {m : Memory} {s t : State}
  {n i k : Nat} {xs ys : List UInt8} {tag : UInt8}

open Core.SecpParse (shortContent splitLaxDigits)
variable {upper : Bool} {old : Nat → Word}

/-- A complete extended length loses exactly its leading zero digits,
then uses the remainder of that field with the original suffix. -/
theorem trim (image : Linked m) (start : Trimming upper r old m n i k s)
    (data : Input m n i xs) (fit : k ≤ xs.length) :
    let ds := (xs.take k).dropWhile (· == 0)
    CheckedArrives permissions s (Sized upper r old m n
      (if ds.length < 4 then some (natOfBytes ds, xs.drop k) else none)) := by
  obtain ⟨ds, p, eq, head, drop⟩ := splitLaxDigits (xs.take k)
  have len : k = p + ds.length := by
    have h := congrArg List.length eq
    simpa [shortContent, Nat.min_eq_left fit] using h
  have split : Input m n i (shortContent ds p ++ xs.drop k) := by
    rw [← eq, List.take_append_drop]
    exact data
  rw [len] at start
  obtain ⟨t, path, next⟩ := Trimming.strip image start split
  have live := split.drop (k := p) (by simp [shortContent])
  replace live : Input m n (i + p) (ds ++ xs.drop k) := by
    simpa [shortContent, List.append_assoc] using live
  obtain ⟨u, steps, result⟩ := significant image next live head
  dsimp only
  rw [drop]
  exact ⟨u, path.trans steps, result⟩

/-- From a loaded length byte the machine checks the same field width
and payload bound as the independent lax INTEGER reader. -/
theorem Loaded.read (h : Loaded upper r old m n i tag s) (image : Linked m)
    (data : Input m n (i + 2) xs) :
    CheckedArrives permissions s (Sized upper r old m n
      (Der.readIntegerLength (tag :: xs))) := by
  obtain ⟨pc, live, pos, byte, count, mem⟩ := h
  rw [Der.readIntegerLength]
  by_cases small : tag.toNat < 128
  · rw [ite_eq_left small] at pc ⊢
    exact Measured.check ⟨pc, live, mem, pos, count⟩ image (by omega) data
  rw [ite_eq_right small] at pc ⊢
  obtain ⟨u, run, post⟩ := available image live pos data byte (by omega)
  rw [← pc, ← mem] at run
  dsimp only
  by_cases fit : tag.toNat - 128 ≤ xs.length
  · rw [ite_eq_left fit] at post ⊢
    obtain ⟨t, more, ready⟩ := trim image post data fit
    exact ⟨t, run.trans more, ready⟩
  rw [ite_eq_right fit] at post ⊢
  exact ⟨u, run, post⟩

/-- The checked cursor handles an exhausted length field explicitly,
then validates the exact length and payload for every available tag. -/
theorem Positioned.read (h : Positioned upper r old m n i s) (image : Linked m)
    (data : Input m n (i + 1) xs) :
    CheckedArrives permissions s (Sized upper r old m n (Der.readIntegerLength xs)) := by
  obtain ⟨pc, live, pos, mem⟩ := h
  change CheckedArrives permissions ⟨s.pc, s.regs, s.mem⟩ _
  rw [pc, mem]
  cases xs with
  | nil => exact noLength image live pos data
  | cons b rest =>
    obtain ⟨t, path, measured⟩ := load image live pos data
    obtain ⟨u, more, ready⟩ := measured.read image data.next
    exact ⟨u, path.trans more, ready⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.Lax
