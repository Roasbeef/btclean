import BtcLean.Impl.ISA.RV64.VerifyKeyHashLaxInteger
import BtcLean.Impl.ISA.Core.SecpLaxInteger

/-!
  # The RV64 lax DER headers

  Checked claims:
  * The two checked INTEGER reads expose the original payloads or a measured failure.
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

/-- Reading the two encoded fields does not inspect trailing bytes. -/
def payloads (xs : List UInt8) : Option (List UInt8 × List UInt8) := do
  let suffix ← contents xs
  let (left, rest) ← Der.readInteger suffix
  let (right, _) ← Der.readInteger rest
  return (left, right)

/-- On success x15 and x22 retain the two starts and x12 and x23 the
respective lengths, with both payloads in the original measured source. -/
def Pair (r : Nat → Word) (m : Memory) (n : Nat)
    (result : Option (List UInt8 × List UInt8)) (s : State) : Prop :=
  match result with
  | none => Failed r m s
  | some (a, b) => s.pc = coreRV64ParseDerLaxBase + 294 ∧ PairHeld r s.regs ∧ s.mem = m ∧
    ∃ i j after trailing, s.regs 15 = word i ∧ s.regs 12 = word a.length ∧
      s.regs 22 = word j ∧ s.regs 23 = word b.length ∧
      Input m n i (a ++ after) ∧ Input m n j (b ++ trailing)

/-- From the initializer return, both checked reads agree with the
independent field parser on every available suffix. -/
theorem pair (image : Linked m) (held : PairHeld r q) (total : q 8 = word n)
    (data : Input m n 0 xs) :
    CheckedArrives permissions ⟨coreRV64ParseDerLaxBase + 82, q, m⟩
      (Pair r m n (payloads xs)) := by
  obtain ⟨s, pre, first⟩ := sequence image held total data
  unfold payloads
  cases h : contents xs with
  | none =>
    rw [h] at first
    exact ⟨s, pre, first⟩
  | some suffix =>
    rw [h, Sequence] at first
    obtain ⟨pc, live, mem, pos, off, suffixAt⟩ := first
    obtain ⟨t, low, read⟩ := integer (upper := false) image live off suffixAt
    rw [show tagSite false = s.pc from pc.symm, ← mem] at low
    rw [Option.bind_eq_bind, Option.bind_some]
    cases l : Der.readInteger suffix with
    | none =>
      rw [l] at read
      exact ⟨t, pre.trans low, read⟩
    | some a =>
      obtain ⟨left, rest⟩ := a
      rw [l, Read] at read
      obtain ⟨i, lower, hold, same, zero, atLeft, len, start, count, next⟩ := read
      have high : Live true r t.regs n t.regs := ⟨hold, count, zero, rfl, rfl⟩
      have tail := lower.drop (k := left.length) (by simp)
      rw [List.drop_left] at tail
      obtain ⟨u, upper, result⟩ := integer image high next tail
      rw [← start, ← same] at upper
      rw [Option.bind_eq_bind, Option.bind_some]
      dsimp only
      cases b : Der.readInteger rest with
      | none =>
        rw [b] at result
        exact ⟨u, pre.trans (low.trans upper), result⟩
      | some z =>
        obtain ⟨right, trailing⟩ := z
        rw [b, Read] at result
        obtain ⟨j, last, saved, kept, _, atRight, size, done, src, bytes⟩ := result
        exact ⟨u, pre.trans (low.trans upper), done, saved, kept, i, j, rest, trailing,
          src.trans atLeft, bytes.trans len, atRight, size, lower, last⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.Lax
