import BtcLean.Impl.ISA.RV64.VerifyKeyHashPushReach

/-!
  # The live helper frame after both storage paths

  The returned object occupies one of two regions. Neither region
  includes the live canary that the next callee will read.

  Checked claims:
  * The helper recovers its active arguments and the canary remains intact.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access imageIndex executable)
open VerifyWitness (away)
open Tokenizer (word)
open Scan (Framed)

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m heap : Memory} {n width : Nat}
  {ptr address array : Word} {script hash signature key : List UInt8}
  {s t u v w x y z b : State}

open Core.SequencePool (signatureBuffer)

variable {data : Word} {out : State}

variable [room : StackRoom (BitVec 64)]

omit room in
/-- Restoring the callee-saved registers restores the interpreter
arguments held across the two script helper calls. -/
theorem CheckLive.restored {bits : Word}
    (live : CheckLive array r bits) (abi : GetOp.Restored r q) :
    CheckLive array q bits := by
  obtain ⟨_, top, _, _, a, b, c, d, e, f, g, h, _⟩ := abi
  simpa only [CheckLive, top, a, b, c, d, e, f, g, h] using live

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- Neither an inline write nor the growth call and its subsequent
payload loop change the live guard at the caller's next call. -/
theorem ScriptPush.guard {ctx : LoopFrame}
    (h : ScriptPush script signature key ptr address array data t b out ctx)
    (bound : signature.length ≤ 520) : readLE out.mem 0x6028 8 = 0xc0ffee := by
  obtain ⟨z, y, u, v, entered, _, head, branch, cases⟩ := h.path
  have old := head.guard entered
  rcases cases with ⟨short, _, path⟩ | ⟨long, _, _, w, back, growth, ready, written⟩
  · rw [path.frame short _ _ (away (by decide)), branch.mem, old]
  obtain ⟨_, a, _, mem, _, grown⟩ := growth
  have small := (Spend.signatureCapacity_bounds ((Spend.signatureGrowth bound).mpr long)
    (Spend.signatureTotal bound)).2.1
  have room := bufferRoom long bound
  have reads := grown.reads (by omega)
  rw [mem, branch.mem] at reads
  have shifted : GrowthReads _ u.mem back.mem := ready.mem.symm ▸ reads
  exact (shifted.written written room.le _ _ (away (by decide)) (away (by decide))
    (bufferGap small (by decide))).trans old

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
