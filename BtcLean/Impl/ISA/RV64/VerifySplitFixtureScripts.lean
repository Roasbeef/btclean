import BtcLean.Impl.ISA.RV64.VerifySplitFixtureMemory

/-!
  # The two RV64 prevector arguments across the script boundary

  The locking object begins just beyond the installed page.
  Each raw script occupies a different range, both outside the
  helper frames and the optional status store.

  Checked claims:
  * The original locking prevector and reader remain available.
  * The unlocking prevector selects its own external bytes.
  * The interpreter can read every supplied scriptSig byte.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open Core.SplitScript (src install apart)
open Verify
open VerifyWitness (sp low fill away)
open VerifySequencePool (permissions respond)
open VerifySequenceFixture (regs live kept outside readable access)
open Tokenizer (word)

set_option maxRecDepth 32768

variable {sig pk : List UInt8}

/-- The whole external part of the unlocking page is readable,
live and disjoint from the verifier's reusable scratch area. -/
theorem sigRangeInPage (bound : sig.length ≤ 3840) :
    DisjointRead low 144 src sig.length ∧
      Span permissions.readable src sig.length ∧ Span live src sig.length := by
  have start : src.toNat = 0x2100 := rfl
  exact ⟨away ⟨by decide, by omega, .inr (le_trans (by omega : src.toNat + sig.length ≤ 0x3000)
    (by decide))⟩, readable (by omega), kept (by omega)⟩

/-- Every supplied unlocking byte is readable and retained outside
the helper frame, including for the longest single push encoding. -/
theorem sigRange (bound : sig.length ≤ 525) :
    DisjointRead low 144 src sig.length ∧
      Span permissions.readable src sig.length ∧ Span live src sig.length := by
  have start : src.toNat = 0x2100 := rfl
  exact ⟨away ⟨by decide, by omega, .inr (le_trans (by omega : src.toNat + sig.length ≤ 0x3000)
    (by decide))⟩, readable (by omega), kept (by omega)⟩

variable (small : pk.length ≤ 10000)
include small

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The original locking prevector still describes the external
locking bytes after replacing the scriptSig page. -/
theorem locking : Locking permissions (memory sig pk) coreRV64EvalScriptBase sp (regs 15)
    0x6028 (regs 11) 0x10000 (0x10000 + word pk.length) pk := by
  have h := VerifySequenceFixture.locking small
  have same := Core.SplitScript.frame (VerifySequenceFixture.memory pk) sig
  have loc : (0x10000 : Word).toNat = 0x10000 := rfl
  have safe : DisjointRead 0x2000 4096 0x10000 pk.length := apart (by omega)
  exact { h with
    storage := h.storage.after same (apart (by decide))
    view := h.view.after fun _ i => same.byte safe i
    reader := { h.reader with
      code := same.mapped (apart (by decide +kernel)) h.reader.code
      cell := ⟨h.reader.cell.1, (same _ _ (apart (by decide))).trans h.reader.cell.2.1,
        h.reader.cell.2.2⟩ } }

omit small in
private theorem unlockingFrom (storage : Core.Storage (memory sig pk) 0x2000 src sig.length)
    (view : Core.ScriptRange (memory sig pk) src (src + word sig.length) sig)
    (bound : sig.length ≤ 3840)
    (h : Locking permissions (memory sig pk) coreRV64EvalScriptBase sp (regs 15)
      0x6028 (regs 11) 0x10000 (0x10000 + word pk.length) pk) :
    Locking permissions (memory sig pk) coreRV64EvalScriptBase sp (regs 15)
      0x6028 (regs 10) src (src + word sig.length) sig := by
  have loc : src.toNat = 0x2100 := rfl
  have clear : (Eval.slots (child sp)).Clear 112 src sig.length := by
    have t : (child sp).toNat = 0x7660 := by decide
    unfold Eval.slots
    exact ⟨away (by dsimp; omega), away (by dsimp; omega), away (by dsimp; omega)⟩
  exact ⟨storage, view, access (by decide), access (by decide),
    outside (by decide), outside (by omega),
    { h.reader with script := clear, byte := access (by decide) }, h.text⟩

/-- Every unlocking script that fits on its page has the represented
external bytes and a linked reader for the first interpreter call. -/
theorem unlockingInPage (bound : sig.length ≤ 3840) :
    Locking permissions (memory sig pk) coreRV64EvalScriptBase sp (regs 15)
      0x6028 (regs 10) src (src + word sig.length) sig := by
  obtain ⟨storage, view⟩ := Core.SplitScript.scriptsInPage (VerifySequenceFixture.memory pk) bound
  exact unlockingFrom storage view bound (locking small)

/-- The first interpreter receives the distinct unlocking object
and script range, using the same linked token reader. -/
theorem unlocking (bound : sig.length ≤ 525) :
    Locking permissions (memory sig pk) coreRV64EvalScriptBase sp (regs 15)
      0x6028 (regs 10) src (src + word sig.length) sig := by
  obtain ⟨storage, view⟩ := Core.SplitScript.scripts (VerifySequenceFixture.memory pk) bound
  exact unlockingFrom storage view (bound.trans (by decide)) (locking small)

end BtcLean.Impl.ISA.RV64.VerifySplitFixture
