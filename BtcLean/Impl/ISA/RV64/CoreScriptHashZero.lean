import BtcLean.Impl.ISA.RV64.CoreEvalHashCall
import BtcLean.Impl.ISA.RV64.CoreGuardLibrary
import BtcLean.Impl.ISA.RV64.CoreScriptHashFixed

/-!
  # The calls that prepare the frame of VerifyScript on RV64

  VerifyScript clears the hashes in the execution data with memset. It also
  asks if Core has already built its empty witness.

  Checked claims:
  * memset changes only the listed slot and the stack below the frame.
  * The guard is set, so the empty witness is not built again.
-/

namespace BtcLean.Impl.ISA.RV64.CoreScriptHash

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend hiding Linked
open StackBlock (spots)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m : Memory} {back o : Word} {R : VerifyCall} {mine : List (Word × Nat)} {k n : Nat}
  {g : Nat → Word} {u : State} {post : State → Prop}

/-- memset fills a slot of the frame. -/
theorem clearSlot (sha : lib.Covers (CoreSha.library p))
    (fixed : VerifyFixed p H lib S base start R) (work : HeapWork H S base u.mem mine k)
    (call : Calling R.sp g m coreRV64MemsetPLTBase back u) (even : back.toNat % 2 = 0)
    (dst : u.regs 10 = R.sp + o) (count : u.regs 12 = word n) (fit : o.toNat + n ≤ 720)
    (next : ∀ v, CallSite R.sp g back v →
      Changes (spots R.sp [(18446744073709547520#64, 4096), (o, n)]) u.mem v.mem →
      Served p lib post v) : Served p lib post u := by
  have room := fixed.frame.room fixed.ses
  have value : (word n).toNat = n := X86.Counts.value (by omega)
  have sum : (o + BitVec.ofNat 64 68496).toNat + n ≤ 68496 + 720 := by
    have small : (BitVec.ofNat 64 68496).toNat = 68496 := by decide
    rw [BitVec.toNat_add, small]
    omega
  have low : u.regs 2 - 4096 = R.sp + 18446744073709547520#64 := by
    rw [call.top]
    exact callStack_eq R.sp
  have entry : CoreSha.Entry p u .fill := by
    refine ⟨call.pc, fixed.ses.code work .fill, by rw [call.top]; exact fixed.frame.aligned,
      by rwa [call.link], ?_⟩
    rw [low]
    exact ⟨room.span _ _ (by decide), room.own _ _ (by decide)⟩
  have needs : CoreSha.Service.needs p u .fill := by
    refine ⟨?_, ?_⟩ <;> rw [dst, count, value]
    · exact room.own _ _ sum
    · rw [CoreSha.Below, low]
      have gap : SlotsApart (18446744073709547520#64, 4096) (o, n) := by
        have far : (18446744073709547520#64 : Word).toNat = 18446744073709547520 := by decide
        dsimp only [SlotsApart]
        rw [BitVec.toNat_sub, BitVec.toNat_sub, far]
        omega
      exact gap.spots.reads
  refine .cover sha ⟨.fill, entry, needs⟩ fun v reply => next v (call.returned reply.1) ?_
  have keep := (reply.2 .fill call.pc).1
  rwa [CoreSha.Service.writes, low, dst, count, value] at keep

/-- The empty witness of Core has been built. -/
theorem askGuard (guards : lib.Covers (guardLibrary p))
    (fixed : VerifyFixed p H lib S base start R) (work : HeapWork H S base u.mem mine k)
    (call : Calling R.sp g m coreRV64GuardAcquireBase back u) (even : back.toNat % 2 = 0)
    (arg : u.regs 10 = coreRV64WitnessGuard) (ready : readLE u.mem coreRV64WitnessGuard 1 = 1)
    (next : ∀ v, CallSite R.sp g back v → v.regs 10 = 0 → v.mem = u.mem →
      Served p lib post v) : Served p lib post u :=
  .cover guards ⟨call.pc, fixed.linked.work fixed.ses work .guardAcquire, by rwa [call.link],
    arg ▸ fixed.staticRead, arg ▸ ready⟩ fun v reply =>
      next v (call.returned reply.1) reply.2.2 reply.2.1

end BtcLean.Impl.ISA.RV64.CoreScriptHash
