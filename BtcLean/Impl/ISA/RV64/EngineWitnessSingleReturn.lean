import BtcLean.Impl.ISA.RV64.EngineWitnessSingleBytes

/-!
  # Missing-output SINGLE returns to the RV64 base verifier

  Checked claims:
  * The received slice is the fresh 32-byte object after the one-byte store.
  * The constant, caller link and earlier live data follow from the same run.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Script

set_option maxRecDepth 32768

variable {i : Nat} {sig h bytes : List UInt8} {signature key : Script.Token}
  {body : TxBody} {input : TxIn} {method : UInt8} {m heap : Memory}
  {j s t u v : State} {offset : Word}

variable {a b c : State} {scratch : Memory}

/-- A checked return after the typed allocation, including the actual
registers and digest slice at the base verifier's continuation. -/
structure SingleReturned (u b c : State) : Prop where
  /-- The linked epilogue returns to this exact state. -/
  trace : Returns permissions b (· = c)
  /-- The caller resumes at the first instruction following its digest call. -/
  pc : c.pc = btcdRV64BaseSigVerifierVerifyBase + 76
  /-- The caller's stack and goroutine are restored. -/
  caller : c.regs 2 = removalSP ∧ c.regs 27 = 0x6000
  /-- Only the first result byte was written after the allocation. -/
  mem : c.mem = storeLE 1 b.mem singlePtr 1
  /-- The three return registers describe the allocated array. -/
  slice : c.regs 10 = singlePtr ∧ c.regs 11 = 32 ∧ c.regs 12 = 32
  /-- All 32 bytes are the exceptional digest. -/
  digest : ShaReply.argument c.mem (c.regs 10) (c.regs 11) = Sighash.one.bytes
  /-- The earlier immutable inputs survive the whole call. -/
  kept : Core.Heap.Preserved live old 296 u.mem c.mem
  /-- The enclosing caller's link and earlier objects stay live. -/
  upper : SigningUpper u.mem c.mem

/-- Every permitted allocation reply gives the same checked digest
slice through the linked epilogue and actual saved return address. -/
theorem SingleGrant.returned (grant : SingleGrant scratch a b) (ask : SingleRequest v a)
    (cut : SigningCut u v 84) (entry : LegacyHashAt m body i h bytes method j t u) :
    ∃ c, SingleReturned u b c := by
  have kept : Core.Heap.Preserved live old 296 u.mem b.mem := by
    have mem := grant.kept
    rw [ask.mem] at mem
    exact cut.kept.trans mem
  have code := entry.code.after kept
  have top := grant.caller.2.1.trans ask.call.2.2.1
  have pc := grant.caller.1.trans ask.call.2.1
  have thread := grant.caller.2.2.1.trans ask.call.2.2.2.1
  have saved : readLE b.mem (b.regs 2) 8 = btcdRV64BaseSigVerifierVerifyBase + 76 := by
    rw [top, grant.caller.2.2.2.read (bufferCaller (by decide) (by decide) (by decide)),
      ask.saved]
  obtain ⟨last, c, path, decoded, ret, target, mem, sp, g, ptr, len, cap⟩ :=
    signingReturn (r := b.regs) code.1 code.2.1
      (by rw [grant.ptr]; exact separate (by decide) (by decide +kernel) (by decide +kernel))
      (by rw [grant.ptr]; exact ⟨by decide, grant.fresh.2.1.field 0 1 (by decide)⟩)
      (by rw [top]; exact ⟨by decide, readable (by decide)⟩)
      (by rw [grant.ptr, top]; exact separate (by decide) (by decide) (by decide)) saved
  rw [← pc] at path
  rw [grant.ptr] at mem ptr
  rw [top] at sp
  refine ⟨c, ⟨last, c, path, decoded, ret, rfl⟩, target,
    ⟨sp.trans (by decide), g.trans thread⟩, mem, ⟨ptr, len, cap⟩,
    by rw [mem, ptr, len]; exact grant.digest, by rw [mem]; exact kept.trans singleKeeps, ?_⟩
  intro x n lo hi gap
  rw [mem, DisjointRead.read_store (separate (by decide) (hi.trans (by decide)) (.inr hi)),
    grant.caller.2.2.2.read (bufferCaller (by decide) (le_trans (by decide) lo) hi),
    ask.mem, cut.upper _ _ lo hi gap]

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
