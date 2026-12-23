import BtcLean.Impl.ISA.RV64.VerifyZeroKeyShaFinish

/-!
  # Calling RIPEMD-160 after the empty SHA-256 message

  Checked claims:
  * The constructor and Write receive the full SHA-256 digest.
  * All three stack entries remain available at the call.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

set_option maxRecDepth 65536

section

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open Verify (child)
open VerifyWitness (sp away)
open VerifySequencePool (permissions)
open VerifySequenceFixture (readable writable)
open Tokenizer (word)

variable {r : Nat → Word}
open VerifySequenceFixture (kept live)
open Core.SequencePool (reader)
variable {sig hash signature key : List UInt8} {ptr address array fresh : Word} {x y z : State}
variable {first : Memory}
variable [supplied : Core.CallerMemory (BitVec 64)] {start : State → Prop}

/-- The original guard source remains intact after the SHA constructor. -/
theorem EmptyWriting.guard
    (entry : EmptyWriting sig hash signature key ptr address array fresh x start) :
    readLE x.mem 0xd04a98 8 = 0x6028 ∧ readLE x.mem 0x6028 8 = 0xc0ffee := by
  obtain ⟨_, _, _, _, _, v, w, before, init, _, mem, _⟩ := entry.prior
  obtain ⟨_, _, _, cell, value, _⟩ := before
  obtain ⟨_, _, _, _, _, _, state, _⟩ := init
  rw [mem, state]
  exact ⟨(constructed_read _ (away (by decide)) (away (by decide))).trans cell,
    (constructed_read _ (away (by decide)) (away (by decide))).trans value⟩

/-- Machine state at the constructor following the two SHA method calls.
The input temporary contains the full digest and all three original
items remain on the stack. -/
def EmptyRipemdEntry (sig hash signature key : List UInt8) (ptr address array fresh : Word)
    (first second : Memory) (x z t : State)
    (start : State → Prop) : Prop :=
  EmptyFinalizing sig hash signature key ptr address array fresh first x z start ∧
  CheckedTrace permissions (afterFinalize second z) t ∧
  t.mem = (afterFinalize second z).mem ∧
  (∀ j, j ∉ [1, 8, 10] → t.regs j = (afterFinalize second z).regs j) ∧
  t.pc = coreRV64Ripemd160CtorBase ∧ t.regs 1 = coreRV64EvalScriptBase + 13052 ∧
  t.regs 2 = child sp ∧ t.regs 10 = ripemdReceiver ∧ t.regs 8 = ripemdReceiver ∧
  t.regs 20 = intermediate ∧ t.regs 25 = reader 20 ∧
  (∀ i (hi : i < (Sha256.sha256 key).length),
    t.mem (intermediate + word i) = (Sha256.sha256 key)[i].toBitVec) ∧
  Span permissions.readable ripemdReceiver 96 ∧ Span permissions.writable ripemdReceiver 96 ∧
  DisjointRead ripemdReceiver 96 intermediate 32 ∧
  readLE t.mem 0xd04a98 8 = 0x6028 ∧ readLE t.mem 0x6028 8 = 0xc0ffee ∧
  Text.Mapped coreRV64EvalScriptBase coreRV64EvalScript t.mem ∧ HashText t.mem ∧
  ∃ r, r 10 = sp + 56 ∧ Eval.Payload.Sequence.Incoming permissions live t.mem r
    [(ptr, signature), (address, key), (fresh, key)] array 4

/-- The checked caller reaches RIPEMD-160 with the full SHA-256
result and the original stack of three items. -/
theorem EmptyFinalizing.ripemd
    (entry : EmptyFinalizing sig hash signature key ptr address array fresh
    first x z start) (second : Memory) :
    ∃ t, EmptyRipemdEntry sig hash signature key ptr address array fresh first second x z t
      start := by
  obtain ⟨y, hy⟩ : ∃ y, afterFinalize second z = y := ⟨_, rfl⟩
  obtain ⟨recent, total⟩ := entry.frames second
  have top : (afterFinalize second z).regs 2 = child sp := entry.top
  have temp : (afterFinalize second z).regs 20 = intermediate := entry.temp
  have dst : (afterFinalize second z).regs 25 = reader 20 := entry.dest
  have pc : (afterFinalize second z).pc = coreRV64EvalScriptBase + 13042 := entry.link
  have digest := entry.digest second
  rw [hy] at recent total top temp dst pc digest
  have image := framedText recent entry.image entry.writing.exec
  obtain ⟨t, run, target, link, ctx, base, same, mem⟩ := ripemdLink image entry.writing.exec top
  rw [← pc] at run
  change CheckedTrace permissions y t at run
  refine ⟨t, entry, ?_, ?_, ?_, target, link, (same 2 (by decide)).trans top,
    ctx, base, (same 20 (by decide)).trans temp, (same 25 (by decide)).trans dst,
    ?_, readable (by decide), writable (by decide) (by decide), away (by decide), ?_, ?_,
    run.mapped image entry.writing.exec.2, (entry.helpers.framed recent).after run, ?_⟩
  · rw [hy]; exact run
  · rw [hy]; exact mem
  · rw [hy]; exact same
  · rw [mem]; exact digest
  · rw [mem]; exact (total _ _ (away (by decide))).trans entry.writing.guard.1
  · rw [mem]; exact (total _ _ (away (by decide))).trans entry.writing.guard.2
  obtain ⟨r, header, stack⟩ := entry.writing.stack
  rw [mem]
  exact ⟨r, header, stack.afterFrame total (kept (by decide))
    (by rw [header]; exact away (by decide))⟩

end

section

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open Verify (child)
open VerifyWitness (sp)
open VerifySequencePool (permissions)

variable {r : Nat → Word}
variable [supplied : Core.CallerMemory (BitVec 64)] {start : State → Prop}

/-- The actual constructor guard test succeeds, and the checked
return reaches the caller with a zero count and all five IV words. -/
theorem EmptyRipemdEntry.initialize {sig hash signature key : List UInt8}
    {src address array fresh : Word} {one two : Memory} {x z v : State}
    (entry : EmptyRipemdEntry sig hash signature key src address array fresh one two x z v start) :
    ∃ w, RipemdInitialized v w := by
  obtain ⟨prior, _, _, _, pc, link, top, ctx, saved, _, _, _, _, _, _,
    cell, value, image, helpers, _⟩ := entry
  have exec := prior.writing.exec
  obtain ⟨code, ex, _⟩ := helpers.ripemd160Ctor
  obtain ⟨a, start, first, stack, ptr, ra, dst, same, memory⟩ :=
    ripemdPrologue (r := v.regs) code ex top cell value
  rw [← pc] at start
  obtain ⟨b, body, second, keep, written⟩ :=
    ripemdStores (start.mapped code ex.2) ex (dst.trans ctx)
  rw [← first] at body
  rw [memory, dst, ctx] at written
  have guard : readLE b.mem (child sp + -24) 8 = readLE b.mem 0x6028 8 := by
    rw [written]
    exact enteredRipemd_guard value
  obtain ⟨w, done, resume, spEq, held, finish⟩ :=
    ripemdReturn (body.mapped (start.mapped code ex.2) ex.2) ex
      ((keep 2 (by decide)).trans stack) ((keep 10 (by decide)).trans (dst.trans ctx))
      ((keep 14 (by decide)).trans ptr) ((keep 1 (by decide)).trans (ra.trans link)) guard
  rw [← second] at done
  have run : CheckedTrace permissions v w := start.trans (body.trans done)
  have equal (j : Nat) (hj : j ∉ [1, 2, 13, 14, 15]) : w.regs j = v.regs j := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    refine (held j ?_).trans ((keep j (by omega)).trans (same j ?_))
    all_goals simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
  have result : w.mem = constructedRipemd v.mem := by
    rw [finish, written, keep 1 (by decide), ra, link]
    rfl
  refine ⟨w, run, resume, spEq, (equal 8 (by decide)).trans saved,
    equal 20 (by decide), ?_, result, result.symm ▸ constructedRipemd_initial v.mem,
    run.mapped image exec.2, helpers.after run⟩
  intro j hj
  by_cases isSp : j = 2
  · subst j
    exact spEq.trans top.symm
  apply equal
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj ⊢
  omega

end

section

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open Verify (child)
open VerifyWitness (sp)
open VerifySequencePool (permissions)
open VerifySequenceFixture (readable)
open Tokenizer (word)

open Core.SequencePool (reader)
variable {sig hash signature key : List UInt8} {ptr address array fresh : Word}
  {x z v w u : State} {one two : Memory}
variable [supplied : Core.CallerMemory (BitVec 64)] {start : State → Prop}

/-- The reached Write receives the saved SHA digest, a fresh RIPEMD
receiver and the exact 32-byte length. The destination remains in s9. -/
def EmptyRipemdWriting (sig hash signature key : List UInt8) (ptr address array fresh : Word)
    (one two : Memory) (x z v w u : State)
    (start : State → Prop) : Prop :=
  EmptyRipemdEntry sig hash signature key ptr address array fresh one two x z v start ∧
  RipemdInitialized v w ∧ CheckedTrace permissions w u ∧ u.mem = w.mem ∧
  (∀ j, j ∉ [1, 10, 11, 12] → u.regs j = w.regs j) ∧
  u.pc = coreRV64Ripemd160WriteBase ∧ u.regs 1 = coreRV64EvalScriptBase + 13064 ∧
  u.regs 2 = child sp ∧ u.regs 10 = ripemdReceiver ∧ u.regs 11 = intermediate ∧
  u.regs 12 = 32 ∧ u.regs 25 = reader 20 ∧
  Core.Ripemd.Initial u.mem ripemdReceiver ∧ Span permissions.readable intermediate 32 ∧
  (∀ i (hi : i < (Sha256.sha256 key).length),
    u.mem (intermediate + word i) = (Sha256.sha256 key)[i].toBitVec) ∧
  Text.Mapped coreRV64EvalScriptBase coreRV64EvalScript u.mem ∧ HashText u.mem

/-- The checked constructor and caller reach Write with the exact
SHA-256 temporary as the argument and a zero initial count. -/
theorem EmptyRipemdEntry.write
    (entry : EmptyRipemdEntry sig hash signature key ptr address array fresh
    one two x z v start) :
    ∃ w u, EmptyRipemdWriting sig hash signature key ptr address array fresh
      one two x z v w u start := by
  obtain ⟨w, initialized⟩ := entry.initialize
  have original := entry
  obtain ⟨prior, _, _, _, _, _, _, _, _, temp, dst, digest, _⟩ := entry
  have ex := prior.writing.exec
  have init := initialized
  obtain ⟨_, pc, top, saved, src, abi, effect, ctx, image, helpers⟩ := initialized
  obtain ⟨u, run, target, link, recv, data, len, same, mem⟩ :=
    ripemdWriteLink image ex saved (src.trans temp)
  rw [← pc] at run
  refine ⟨w, u, original, init, run, mem, same, target, link, (same 2 (by decide)).trans top,
    recv, data, len, (same 25 (by decide)).trans ((abi 25 (by decide)).trans dst),
    mem.symm ▸ ctx, readable (by decide), ?_, run.mapped image ex.2, helpers.after run⟩
  intro i hi
  rw [mem, effect, constructedRipemd_digest _ i (hi.trans_le (Sha256.sha256_length key).le)]
  exact digest i hi

end

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
