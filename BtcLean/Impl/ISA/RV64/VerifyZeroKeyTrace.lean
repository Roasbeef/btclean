import BtcLean.Impl.ISA.RV64.VerifyZeroKeyRejectWitness

/-!
  # RV64 empty-key paths under one explicit service

  The existing path predicates record individual request arguments,
  caller memory and ABI effects. This additional projection records
  the complete sequence of states and a single allocator for every
  reached library call, including those before the digest.

  Checked claims:
  * Adjacent intervals share the full machine state.
  * Every library response comes from the same explicit function.
  * Hash methods and comparison retain their independent contracts.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifyWitness (fill)
open KeyHash (EmptyWriting EmptyFinalizing EmptyRipemdWriting EmptyRipemdFinalizing
  afterWrite afterFinalize ripemdWritten ripemdFinalized)

set_option maxRecDepth 65536

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- A signature push that does not fit inline uses one malloc, one header
copy and one free. Each is measured at its own link. -/
def SignatureSite (s : State) : Prop :=
  (s.pc = 0x5500 ∧ s.regs 1 = coreRV64PrevectorChangeBase + 112) ∨
  (s.pc = 0x5700 ∧ s.regs 1 = coreRV64PrevectorChangeBase + 134) ∨
  (s.pc = 0x5600 ∧ s.regs 1 = coreRV64EvalCheckSigBase + 604)

/-- An interval executes checked instructions or takes one external
response at its measured entry. All allocations, copies, fills and
releases use the same function. -/
inductive ZeroKeyStep : State → State → Prop where
  /-- The interpreter or verifier runs a checked instruction sequence. -/
  | block {s t : State} (run : CheckedTrace permissions s t) : ZeroKeyStep s t
  /-- The common service responds at one of four measured entries. -/
  | pool {s t : State}
      (site : s.pc = coreRV64OperatorNewBase ∨ s.pc = coreRV64SizedDeleteBase ∨
        s.pc = fill ∨ s.pc = 0x5300)
      (reply : zeroKeyReply s = some t) : ZeroKeyStep s t
  /-- The same service answers the three requests of an external push. -/
  | signature {s t : State} (site : SignatureSite s)
      (reply : zeroKeyReply s = some t) : ZeroKeyStep s t
  /-- The first method receives the null key at length zero. -/
  | shaWrite {sig hash xs : List UInt8} {x t : State}
      (request : EmptyWriting sig hash xs [] (firstPtr xs) 0 (SequencePool.headers 4) 0 x (Eq t))
      (one : Memory) : ZeroKeyStep x (afterWrite one x)
  /-- SHA-256 finalization uses the established receiver. -/
  | shaFinish {sig hash xs : List UInt8} {x z t : State} {one : Memory}
      (request : EmptyFinalizing sig hash xs [] (firstPtr xs) 0 (SequencePool.headers 4) 0
        one x z (Eq t)) (two : Memory) : ZeroKeyStep z (afterFinalize two z)
  /-- The second object consumes the SHA-256 output. -/
  | ripemdWrite {sig hash xs : List UInt8} {x z v w u t : State} {one two : Memory}
      (request : EmptyRipemdWriting sig hash xs [] (firstPtr xs) 0 (SequencePool.headers 4) 0
        one two x z v w u (Eq t)) (three : Memory) : ZeroKeyStep u (ripemdWritten three u)
  /-- The last method writes the digest to the guest allocation. -/
  | ripemdFinish {sig hash xs : List UInt8} {x z v w u y t : State} {one two three : Memory}
      (request : EmptyRipemdFinalizing sig hash xs [] (firstPtr xs) 0 (SequencePool.headers 4) 0
        one two three x z v w u y (Eq t)) (four : Memory) : ZeroKeyStep y (ripemdFinalized four y)
  /-- The resolved comparison receives exactly twenty bytes per operand. -/
  | compare {s t : State} (request : Memcmp.Request permissions 0x5200 20 s)
      (reply : Memcmp.Reply 20 s t) : ZeroKeyStep s t

/-- A finite sequence of checked intervals and measured responses. -/
def ZeroKeyTrace : State → State → Prop := Relation.TransGen ZeroKeyStep

variable {s t u : State}

/-- Consecutive intervals share the same registers, memory and PC. -/
theorem ZeroKeyTrace.trans (a : ZeroKeyTrace s t) (b : ZeroKeyTrace t u) : ZeroKeyTrace s u :=
  Relation.TransGen.trans a b

/-- Any checked instruction interval can occur in the same trace. -/
theorem ZeroKeyTrace.block (run : CheckedTrace permissions s t) : ZeroKeyTrace s t :=
  .single (.block run)

/-- Each external step is an interval in its own right. -/
theorem ZeroKeyTrace.service (step : ZeroKeyStep s t) : ZeroKeyTrace s t :=
  .single step

/-- A measured allocator response occupies one trace interval. -/
theorem ZeroKeyTrace.pool
    (site : s.pc = coreRV64OperatorNewBase ∨ s.pc = coreRV64SizedDeleteBase ∨
      s.pc = fill ∨ s.pc = 0x5300)
    (reply : zeroKeyReply s = some t) : ZeroKeyTrace s t :=
  .service (.pool site reply)

/-- A request for the external push occupies one trace interval. -/
theorem ZeroKeyTrace.signature (site : SignatureSite s)
    (reply : zeroKeyReply s = some t) : ZeroKeyTrace s t :=
  .service (.signature site reply)

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
