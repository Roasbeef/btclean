import BtcLean.Impl.ISA.X86.VerifyInitialStack
import BtcLean.Impl.ISA.X86.VerifyZeroKeyUnlock
import BtcLean.Impl.ISA.X86.VerifyUnlockFlagBackupEither

/-!
  # The signature and empty key at the actual P2SH branch

  A null payload remains an occupied stack item. The caller still
  tests the saved P2SH bit and sees the full 48-byte array.

  Checked claims:
  * Returning from the first interpreter gives the original arguments and full array.
  * The two slot buffers remain beneath the next allocation index.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Span)
open VerifyWitness (sp)

set_option maxRecDepth 65536

variable {s t u v w first entry middle signed result : State}
  {flags : Script.Flags} {signature : List UInt8} {m : Memory}
  {array ptr address slot pc link : Word} {ok : Bool}

open VerifyWitness (low)
open Core.SplitScript (src)
open BtcLean.Impl.ISA.SpendImages
open Core.SequencePool (headers payload reader Earlier)
open Core.StackItems (Backed Contents withItems)
open Eval.Payload.Initial (WithZeroKey zeroKeyItems Published)
variable {sig pk hash : List UInt8} {left right token : Script.Token} {empty : Bool}

/-- The verified pair, saved flags, active allocator and incoming
witness argument before testing the P2SH bit. -/
structure ZeroKeyStack (flags : Script.Flags) (signature : List UInt8) (m : Memory)
    (t : State) : Prop where
  /-- The first interpreter returned to the original verifier link. -/
  pc : t.pc = coreAMD64VerifyScriptBase + 324
  /-- The result is the successful scriptSig evaluation. -/
  ok : t.regs 0 = 1
  /-- RSP and RBP identify the original verifier frame. -/
  regs : t.regs 4 = sp + 1856 ∧ t.regs 5 = sp + 2624
  /-- The original flags, witness, scripts and caller saves survive. -/
  args : Unlocked live coreAMD64VerifyScriptBase sp low 0x6000 0xc0ffee
    (flagRegisters flags) m t
  /-- The backup header has no allocation yet. -/
  backup : Core.Output.Header t.mem (sp + 2016) 0 0 0
  /-- Both live operands fit exactly in the active allocation. -/
  main : ItemStack permissions live t.mem sp (headers 2) 2 (zeroKeyItems signature)
  /-- The intervening allocations occupy only the earlier pool. -/
  earlier : Earlier live (zeroKeyItems signature)
  /-- The service counter accounts for both occupied slots. -/
  supply : Supply t.mem 2
  /-- All required external code and data are still present. -/
  frame : LockFrame permissions live low sp (registers 9) m t.mem

/-- The checked first call yields the original arguments and the exact
stack with the empty key in the second occupied slot. -/
theorem ZeroKeyUnlocked.stack (h : ZeroKeyUnlocked m empty flags sig pk token t)
    (small : pk.length ≤ 10000) :
    ZeroKeyStack flags token.data (flagMemory m empty sig pk) t := by
  have size : token.data.length ≤ 520 := h.seq.elim fun _ seq => seq.choose_spec.choose_spec.2.2.1
  let supplied : Core.CallerMemory (BitVec 64) := ⟨Core.SequenceWitness.install m empty⟩
  have ctx := Split.context (sig := sig) small
  have res := flagMemory.resources m empty flags sig small
  obtain ⟨s, back, z, path, start, _, _, _, _, pc, tls, abi, yes, header, fit,
    stored, effects, mapped⟩ := h.path
  obtain ⟨unlocked, top, bp, backup⟩ :=
    start.afterEffects tls abi effects ctx.status res.copy.depth res.frame
  rw [start.1.2.2.2.2.2.1] at header
  exact ⟨pc, yes, ⟨top, bp⟩, unlocked, backup,
    ⟨List.cons_ne_nil _ _, fit, header, stored⟩, lower.emptyTop size, h.supply,
      unlocked.2.2.2.2.2.2,
      fun image ex span => mapped (Eval.preserve path image ex) ex span⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
