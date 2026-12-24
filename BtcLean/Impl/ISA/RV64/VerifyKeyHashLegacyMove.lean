import BtcLean.Impl.ISA.RV64.VerifyKeyHashLegacyCopy

/-!
  # Checked transfer of the legacy constant

  The range supplied to memcpy is the linked uint256 constant.
  The service reads from that range before writing into the result
  buffer, which lies just above the hash routine's own frame.

  Checked claims:
  * The instruction path reaches the actual resolved memcpy service.
  * The response copies all 32 bytes and preserves every disjoint read.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access)
open VerifyWitness (away)
open Tokenizer (word)
open Scan (Framed)

set_option maxRecDepth 65536


open Core.Legacy (caller)
open Script.Sighash (isSingle)

variable {r q : Nat → Word} {m heap : Memory} {ptr address array : Word}
  {tx : Tx} {input : TxIn} {i : Nat} {coin : Coin} {script signature key : List UInt8}
  {method : UInt8} {s t u v w : State}

open VerifySequencePool (respond move)
open VerifySequenceFixture (readable writable)
open Tokenizer (Keeps)

/-- The reached copy call has a valid ABI, disjoint readable and writable
ranges, the concrete library response and the actual source snapshot. -/
def LegacyCopy (s t : State) : Prop :=
  s.pc = 0x5700 ∧ s.regs 1 = coreRV64SignatureHashBase + 1298 ∧ s.regs 2 = hashFrame ∧
  hashFrame.toNat % 16 = 0 ∧ s.regs 10 = hashResult ∧ s.regs 11 = coreRV64LegacyOneBase ∧
  s.regs 12 = 32 ∧ Span permissions.readable coreRV64LegacyOneBase 32 ∧
  Span permissions.writable hashResult 32 ∧ DisjointRead hashResult 32 coreRV64LegacyOneBase 32 ∧
  respond s = some t ∧ t.regs = s.regs ∧
  Core.Copy.Prefix s.mem t.mem coreRV64LegacyOneBase hashResult 32 32

/-- The checked client and stub reach the copy service, which returns the
32 pinned bytes to the checker result area and leaves the hash frame alone. -/
structure ConstantCopied (s t : State) : Prop where
  /-- A checked instruction trace precedes the exact service request. -/
  path : ∃ call, CheckedTrace permissions s call ∧ LegacyCopy call t
  /-- The next PC is the jump to the common epilogue. -/
  pc : t.pc = coreRV64SignatureHashBase + 1298
  /-- The inner frame and the platform registers are still live. -/
  regs : t.regs 2 = hashFrame ∧ t.regs 3 = s.regs 3 ∧ t.regs 4 = s.regs 4
  /-- No byte outside the result buffer changed. -/
  frame : Framed s.mem t.mem hashResult 32
  /-- The written result is the little-endian legacy constant. -/
  bytes : Core.ScriptRange t.mem hashResult (hashResult + 32) Script.Sighash.one.bytes

/-- The linked pointer, service arguments and copied bytes all come from
the same machine state reached on the missing-output branch. -/
theorem copyLegacyOne [supplied : Core.CallerMemory (BitVec 64)]
    (image : ScriptImage script s.mem) (size : script.length ≤ 10000)
    (pc : s.pc = coreRV64SignatureHashBase + 1278) (top : s.regs 2 = hashFrame)
    (dest : s.regs 10 = hashResult) : ∃ t, ConstantCopied s t := by
  obtain ⟨mapped, ex⟩ := image.signatureHash size
  obtain ⟨slot, bytes⟩ := image.legacyOne size
  obtain ⟨u, path, site, link, dst, src, count, stack, gp, tp, same⟩ :=
    legacyCopyCall mapped ex slot dest
  rw [← pc] at path
  obtain ⟨call, stub, entry, mem, kept⟩ := (image.trace path).memcpy size u.regs
  rw [← site] at stub
  have ra := (kept 1 (by decide) (by decide)).trans link
  have sp := (kept 2 (by decide) (by decide)).trans (stack.trans top)
  have output := (kept 10 (by decide) (by decide)).trans dst
  have input := (kept 11 (by decide) (by decide)).trans src
  have n := (kept 12 (by decide) (by decide)).trans count
  have reply := legacyCopyReply entry ra sp output input n
  have copy := movePrefix (width := 32) call n (by decide)
  rw [output, input] at copy
  have transfer : LegacyCopy call (move call) :=
    ⟨entry, ra, sp, by decide, output, input, n, readable (by decide),
      writable (by decide) (by decide), away (by decide), reply, rfl, copy⟩
  have eq := mem.trans same
  have frame : Framed s.mem (move call).mem hashResult 32 := eq ▸ copy.1
  refine ⟨move call, ⟨call, path.trans stub, transfer⟩, ra,
    ⟨sp, (kept 3 (by decide) (by decide)).trans gp, (kept 4 (by decide) (by decide)).trans tp⟩,
    frame, by rw [Script.Sighash.one_bytes]; rfl, bytes.bound, ?_⟩
  intro j hj
  rw [copy.2 j (by rw [Script.Sighash.one_bytes] at hj; exact hj), eq, bytes.contents j hj]

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
