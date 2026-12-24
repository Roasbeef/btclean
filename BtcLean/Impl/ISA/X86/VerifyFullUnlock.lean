import BtcLean.Impl.ISA.Core.FullUnlockEntry
import BtcLean.Impl.ISA.X86.VerifyTruncatedPublic

/-!
  # The full external scriptSig at the x86-64 Core entry

  Overlay the argument header and the selected script after loading
  the ordinary caller with an empty unlocking script. The read-only
  allocation is above the interpreter stack and below the linked text.

  Checked claims:
  * The verifier, canary, witness guard and caller link are unchanged.
  * The first interpreter call sees the full original script and its
    checked token reader for every length through 10,000 bytes.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.Full

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open RV64.EngineWitness (separate)
open Core.FullUnlock (src install keep span)
open SpendImages EvalImages
open Tokenizer (word)
open VerifyWitness (sp)

set_option maxRecDepth 65536

variable [supplied : Core.CallerMemory (BitVec 64)] {sig pk : List UInt8}

/-- The fresh header and buffer installed over the selected caller. -/
def memory (sig pk : List UInt8) : Memory :=
  install (Split.memory [] pk) sig

variable (short : sig.length ≤ 10000) (small : pk.length ≤ 10000)

include short in
private theorem guarded {a : Word} (safe : RV64.Span Core.FullUnlock.outside a 1)
    (guard : Guard permissions (Split.memory [] pk) sp (registers 9) a) :
    Guard permissions (memory sig pk) sp (registers 9) a := by
  refine ⟨guard.1, guard.2.1, ?_⟩
  rw [memory, (keep _ short).read safe]
  exact guard.2.2

include short small

/-- The interpreter text, initialized guards and caller canary survive
installation of the full unlocking buffer. -/
theorem context : Context permissions (memory sig pk) 0 sp 0x6000 (registers 9) 0xc0ffee := by
  have h := Split.context (sig := []) small
  have same := keep (Split.memory [] pk) short
  exact { h with
    text := same.mapped (span (by decide +kernel)) h.text
    value := (same.read (span (by decide))).trans h.value
    interp := same.mapped (span (by decide +kernel)) h.interp
    zero := guarded short (span (by decide)) h.zero
    one := guarded short (span (by decide)) h.one
    no := guarded short (span (by decide)) h.no
    yes := guarded short (span (by decide)) h.yes }

/-- The witness guard and original caller link remain intact. -/
theorem original :
    WitnessReady permissions (memory sig pk) 0 sp ∧
    Link permissions (memory sig pk) sp (registers 9) 0x5000 := by
  have same := keep (Split.memory [] pk) short
  obtain ⟨init, ret⟩ := Split.original (sig := []) small
  refine ⟨⟨init.1, ?_, init.2.2⟩,
    ⟨ret.1, ret.2.1, (same.read (span (by decide))).trans ret.2.2.1, ret.2.2.2⟩⟩
  rw [memory, same.read (span (by decide))]
  exact init.2.1

/-- The first script argument supplies the original bytes and a
reader whose frame and status stores cannot overlap the allocation. -/
theorem unlocking :
    Locking permissions (memory sig pk) coreAMD64EvalScriptBase sp
      (registers 9) 0x6000 (registers 7) src (src + word sig.length) sig := by
  have same := keep (Split.memory [] pk) short
  obtain ⟨storage, view⟩ := Core.FullUnlock.scripts (Split.memory [] pk) short
  have h := (Split.locking (sig := []) small).reader
  have loc : src.toNat = 0x14000 := rfl
  have ends : src.toNat + sig.length ≤ 0x16710 := by omega
  have clear : (Eval.slots sp).Clear 96 src sig.length := by
    refine ⟨?_, ?_, ?_⟩ <;> exact separate (by decide) (by omega)
      (.inr (Nat.le_trans ends (by decide)))
  refine ⟨storage, view, readable (by decide), readable (by decide),
    ⟨separate (by decide) (by decide) (by decide),
      fun _ => separate (by decide) (by decide) (by decide)⟩,
    ⟨?_, fun _ => ?_⟩, { h with
      script := clear
      byte := readable (by decide)
      code := same.mapped (span (by decide +kernel)) h.code }⟩
  · exact separate (by decide) (by omega) (.inr (Nat.le_trans ends (by decide)))
  · exact separate (by decide) (by omega) (.inl (by decide))

end BtcLean.Impl.ISA.X86.Verify.SequencePool.Full
