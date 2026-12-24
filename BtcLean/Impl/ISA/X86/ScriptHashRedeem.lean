import BtcLean.Impl.ISA.X86.ScriptHashThird

/-!
  # The rule for a script hash on x86-64

  Checked claims:
  * Once the locking script is known to be a script hash, VerifyScript
    returns the verdict and the status of the reference rule.
-/

namespace BtcLean.Impl.ISA.X86.ScriptHash

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Spend (SimpleScript)
open BtcLean.Impl.ISA.X86.CheckSig hiding Linked
open BtcLean.Impl.ISA.X86.Interpreter
open BtcLean.Script (SpendContext)
open BtcLean.Secp256k1 (Point)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start : Memory} {fs out out' table tx cache : Word} {R : VerifyCall}
  {mine : List (Word × Nat)} {k cap cap' tokens : Nat} {rows init : List StackRow}
  {row : StackRow} {u : State} {post : State → Prop} {ctx : SpendContext}
  {flags : Script.Flags} {encode : Point → Vector UInt8 64} {pair : Nat → Nat → Vector UInt8 64}

/-- From the push-only test to the return. -/
theorem runHash (services : Services p H lib S base encode pair)
    (cover : lib.Covers (pushLibrary p)) (fixed : VerifyFixed p H lib S base start fs R)
    (spend : VerifySpend p H S base R table tx cache ctx flags)
    (h : VerifyStage H S base start R mine (k + 23 * tokens + 1) u.mem (testCells R) out cap rows
      out' cap' (init ++ [row]) []) (site : RunSite fs R (verifyEntry + 2104) u)
    (nonempty : row.bytes ≠ []) (simple : SimpleScript tokens row.bytes)
    (few : init.length + tokens ≤ 682)
    (none : flags.witness = true → Script.witnessProgram? row.bytes = none)
    (next : ∀ v, VerifyDone p H S base start fs R mine k
        (spendValue (hashRule flags ctx R.items R.sigCode row.bytes (stackItems init)))
        (spendStatus (hashRule flags ctx R.items R.sigCode row.bytes (stackItems init))) v →
      Served p lib post v) : Served p lib post u := by
  unfold hashRule at next
  refine afterPush fixed cover h site (by simp) (fun no v done => ?_) fun yes v site r14 r6 h => ?_
  · rw [no] at next
    exact next v { done with work := (Nat.add_assoc k _ 1 ▸ done.work).fewer }
  rw [yes] at next
  have top : out' + word (24 * (init ++ [row]).length) =
      out' + word (24 * init.length) + 24#64 := by
    rw [List.length_append, List.length_singleton, Nat.mul_add, ← Counts.add, BitVec.add_assoc]
  refine placeScript fixed h site r14 (r6.trans top) fun v dst fill h => ?_
  obtain ⟨-, -, -, small, read, bytes⟩ := h.element fixed (i := init.length) (by simp)
  have elem := h.stack.rows init.length (by simp)
  simp only [List.getElem_concat_length] at small read bytes elem
  refine holdScript fixed h fill small read bytes (fun some => ?_) fun v site r14 r6 h held => ?_
  · obtain ⟨b, mem, part⟩ := elem.inside some
    exact ⟨b, row_block (by simp) mem, part⟩
  refine popElement fixed h held site r6 fun v site r14' h held => ?_
  exact runRedeem services fixed spend h held site (r14'.trans r14) nonempty simple few none next

end BtcLean.Impl.ISA.X86.ScriptHash
