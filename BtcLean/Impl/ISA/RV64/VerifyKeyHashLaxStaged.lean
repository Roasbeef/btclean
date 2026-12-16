import BtcLean.Impl.ISA.RV64.VerifyKeyHashLaxMark

/-!
  # The RV64 compact slots after the second field

  Checked claims:
  * A missing upper payload leaves its initialized slot untouched without issuing a copy.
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

/-- Nonempty upper payloads take the checked copy or overflow route.
A zero-width upper payload bypasses both scans and retains the empty slot. -/
structure Staged (left right : List UInt8) (skip : Nat) (a d e : State) : Prop where
  /-- The upper field uses a measured source when a copy occurs. -/
  path : if skip + right.length = 0 then CheckedTrace permissions d e
    else Route true (d.regs 9 + d.regs 22 + word skip) right.length d e
  /-- The context, signature and compact input pointers are intact. -/
  held : PairHeld a.regs e.regs
  /-- The complete saved frame remains available. -/
  saved : DerSaved a.regs e.mem
  /-- Writes stay in the parser's local frame and result object. -/
  frame : DerWrites a.mem e.mem
  /-- A fitting pair reaches the corresponding ordinary request block.
  Any overflow selects the common clearing path. -/
  ready : if left.length ≤ 32 ∧ right.length ≤ 32 then
      e.pc = coreRV64ParseDerLaxBase + (if skip + right.length = 0 then 614 else 550) ∧
      e.regs 8 = 0 ∧
      Core.ScriptRange e.mem derInput (derInput + 64) (compactField left ++ compactField right)
    else e.pc = coreRV64ParseDerLaxBase + 350

/-- A zero-width upper field leaves the original zero slot untouched,
or selects clearing if the earlier scalar was already too wide. -/
theorem Upper.empty (first : Upper left right pad skip a c d)
    (image : Linked d.mem) (empty : skip + right.length = 0) :
    ∃ e, Staged left right skip a d e := by
  obtain ⟨src, count⟩ := first.second
  obtain ⟨e, path, pc, held, flag, _, _, mem⟩ :=
    mark (lo := left.length) image first.held count src.limit
  rw [← first.pc] at path
  rw [ite_eq_left empty] at pc
  refine ⟨e, ?_, held, mem.symm ▸ first.saved, mem.symm ▸ first.frame, ?_⟩
  · rw [ite_eq_left empty]
    exact path
  by_cases fit : left.length ≤ 32
  · have zero : right = [] := List.length_eq_zero_iff.mp (by omega)
    have small : right.length ≤ 32 := by omega
    rw [ite_eq_left fit] at pc flag
    rw [ite_eq_left (And.intro fit small), ite_eq_left empty, mem, zero]
    exact ⟨pc, flag, Strict.joinFields (first.first fit) (Strict.emptyRange first.zero) fit
      (by decide)⟩
  rw [ite_eq_right fit] at pc
  rw [ite_eq_right (fun h => fit h.1)]
  exact pc

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.Lax
