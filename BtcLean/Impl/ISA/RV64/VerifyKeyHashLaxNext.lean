import BtcLean.Impl.ISA.RV64.VerifyKeyHashLaxStaged

/-!
  # The RV64 upper scalar scan after a lower decision

  Checked claims:
  * Every nonempty upper source supplies its actual width and retained lower marker.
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

open Core.SecpParse (shortContent LaxFields compactField keptDigits Faithful)
open BtcLean.Impl.ISA.TokenizerImages
open Short (Args EmptySlot)
open Strict (Route Transfer)
variable
  {ptr address array : Word} {hash signature key left right : List UInt8} {digest : Hash256}
  {encode : Point → Vector UInt8 64} {a b c d e f g v w z : State} {pad skip : Nat}

/-- A nonempty second payload is scanned at its original address.
Every fitting decision keeps the actual lower width marker. -/
theorem Upper.scan (first : Upper left right pad skip a c d)
    (image : Linked d.mem) (pos : skip + right.length ≠ 0) (head : right.head? ≠ some 0) :
    CheckedArrives permissions d (fun z =>
      PairHeld a.regs z.regs ∧ z.mem = d.mem ∧
        if right.length ≤ 32 then z.pc = coreRV64MemcpyPLTBase ∧
          Args true (d.regs 9 + d.regs 22 + word skip) right.length z.regs ∧
          z.regs 8 = (if left.length ≤ 32 then 0 else 1)
        else z.pc = coreRV64ParseDerLaxBase + 350) := by
  obtain ⟨src, count⟩ := first.second
  obtain ⟨t, path, pc, held, flag, indexEq, size, mem⟩ :=
    mark (lo := left.length) image first.held count src.limit
  rw [← first.pc] at path
  rw [ite_eq_right pos] at pc
  have atByte : Cursor true a.regs t.regs t.regs (d.regs 9 + d.regs 22)
      (skip + right.length) := by
    refine ⟨held, ?_, size, rfl⟩
    change t.regs 9 + t.regs 22 = _
    rw [held.2.1, indexEq, first.held.2.1]
  obtain ⟨u, run, live, same, branch⟩ := src.select image atByte head
  have location : scalarSite true (skip + right.length) = t.pc := by
    rw [scalarSite, ite_eq_left rfl, ite_eq_right pos, pc]
  rw [location, ← mem] at run
  refine ⟨u, path.trans run, live, same, ?_⟩
  by_cases fit : right.length ≤ 32
  · rw [ite_eq_left fit] at branch ⊢
    exact ⟨branch.1, branch.2.1, Eq.trans branch.2.2 flag⟩
  rw [ite_eq_right fit] at branch ⊢
  exact branch.1

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.Lax
