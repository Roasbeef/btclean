import BtcLean.Impl.ISA.RV64.RecordFields

/-!
  # The return of RV64 ParseBaseSigVerifier

  The routine returns all fields of the verifier or the error of the parser.

  Checked claims:
  * The arguments pass through a call that keeps the registers.
-/

namespace BtcLean.Impl.ISA.RV64.SigParse

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.Spend (Parsed)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64.Digest (Service)
open BtcLean.Impl.ISA.RV64.Execute

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {V : Service} {a : StackArea}
  {thread vm : Word} {flags : Script.Flags} {q : Args} {cur : Cursor}
  {sig key script : List UInt8} {method : UInt8} {m heap out : Memory}
  {spent more k d n off width : Nat} {s t : State} {answer : Parsed} {tag value : Word}

/-- The state after the return. -/
structure Collected (p : Permissions) (H : GoHeap) (a : StackArea) (thread vm : Word) (q : Args)
    (cur : Cursor) (keyLen sigLen size : Nat) (method : UInt8) (answer : Parsed) (spent : Nat)
    (m : Memory) (t : State) : Prop where
  /-- Execution is at the return link. -/
  pc : t.pc = btcdRV64NewBaseSigVerifierBase + 132
  /-- The caller's stack pointer is restored. -/
  stack : t.regs 2 = a.sp + 176
  /-- The goroutine register is unchanged. -/
  thread : t.regs 27 = thread
  /-- The fields after success. -/
  fields : answer = .ready → Fields vm q cur keyLen sigLen size method t.regs
  /-- The error value. -/
  issue : Issue p H answer (t.regs 22) (t.regs 23) m t.mem
  /-- Only the stack area changed, and at most the cost was taken from the
  heap. -/
  step : a.Step H spent m t.mem
  /-- The caller's own link is unchanged. -/
  link : readLE t.mem (a.sp + 176) 8 = readLE m (a.sp + 176) 8

/-- The arguments pass through a call that keeps the registers. -/
theorem Passed.through {keyLen sigLen : Nat} {r l : Nat → Word}
    (passed : Passed q thread vm keyLen sigLen r) (args : VerifierArgs r l) :
    Passed q thread vm keyLen sigLen l := by
  obtain ⟨g, vm0, k0, k1, k2, s0, s1, s2⟩ := args
  exact ⟨g.trans passed.goroutine, vm0.trans passed.engine,
    ⟨k0.trans passed.keyAt.1, k1.trans passed.keyAt.2.1, k2.trans passed.keyAt.2.2⟩,
    ⟨s0.trans passed.sigAt.1, s1.trans passed.sigAt.2.1, s2.trans passed.sigAt.2.2⟩⟩

end BtcLean.Impl.ISA.RV64.SigParse
