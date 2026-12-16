import BtcLean.Impl.ISA.X86.VerifyUnlockFailureCleanup

/-!
  # The x86-64 Core verifier returns EQUALVERIFY failure

  The locking interpreter has returned false with a null third
  payload. The linked verifier keeps error 11 across the caller
  spills, releases the signature, key and four-slot array, and
  returns to the original link.

  Checked claims:
  * The checked teardown of the failed interpreter state reaches
    the public RET with the false result and the same status.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Core.StackItems (Items withRegion withItems prior)
open Core.SequencePool (reader payload headers)
open StackCopy (DataAllocation)
open BtcLean.Impl.ISA.TokenizerImages
open VerifyWitness (sp low)

set_option maxRecDepth 65536

variable {sig pk hash tail signature key : List UInt8} {tokens : List Script.Token}
  {m : Memory} {items : Items} {old stop ptr address : Word} {count : Nat} {v : State}

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Span)
variable {array fresh : Word} {last ctor back call done ripemd fin result ended : State}
  {scratch heap : Memory} {r : Nat → Word} {a : Word} {n : Nat}

variable {checked next start entry w u out req alloc : State} {yes : Bool}

variable {t endAt : State}

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The null third header survives the interpreter's failed
return. VerifyScript skips its payload release and returns zero
after freeing both older payloads and the four-slot array. -/
theorem EqualFailure.finish
    (h : EqualFailure array ptr address signature key t endAt)
    (test : BooleanResult hash signature key array ptr address v u t)
    (handler : EqualAt hash array items next entry v)
    (size : hash.length = 20) (wrong : Hash160.hash160 key ≠ hash) :
    ThroughStack permissions live respond coreAMD64VerifyScriptBase sp array 4
      [(ptr, signature), (address, key)] endAt
      (Decided registers live endAt.mem sp 0x6000 0x5000 11 false) := by
  obtain ⟨_, ⟨s, start, restore⟩, pc, tls, no, effect, _⟩ := h
  obtain ⟨source, _⟩ := handler.loaded size test.reads
  obtain ⟨header, empty⟩ := test.emptyTop wrong
  have frame := test.caller.failed
  have original := source.failed
  have pair := failedStack test.pair (by simp)
  have reported := alreadyFailed t.mem
  rw [← effect] at header empty frame original pair reported
  obtain ⟨env, part, executable⟩ := original.cleanup frame size
  have target := header
  rw [show sp + 1984#64 = s.regs 7 from start.2.2.2.2.2.1.symm] at target
  obtain ⟨_, k, path, site, thread, leave, route⟩ :=
    routeFailure start pc tls restore no target reported env.code.1 env.code.2.1
      part executable env.access env.write frame.2.1
  have limit := header.2.2
  rw [BitVec.add_assoc] at limit
  have status : Status permissions sp (registers 9) :=
    fun _ => ⟨writable (by decide) (by decide), separate (by decide) (by decide) (by decide)⟩
  exact returnPairNull env status (fun _ => held (by decide)) (held (by decide))
    limit pair (by decide) empty path site thread leave route
    (stackReleases (array := array) (count := 4) [(ptr, signature), (address, key)] k)

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
