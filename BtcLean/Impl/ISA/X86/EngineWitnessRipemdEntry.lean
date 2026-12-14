import BtcLean.Impl.ISA.X86.EngineWitnessRipemdWrite

/-!
  # The live x86-64 RIPEMD-160 state at Write

  Checked claims:
  * The selected caller reaches the mapped Write method once the
    SHA-256 service returns. The stack digest matches all five
    initial words of Lean's RIPEMD-160 and contains no pending data.
  * Both original items, the caller links and the output slot remain live.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment old live window separate outside initial)
open BtcLean.Impl.ISA.X86.NewEngine BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

open BtcLean.Impl.ISA.RV64.NewEngine (Loaded SliceAt)

variable {i count : Nat} {sig h : List UInt8} {signature key : Script.Token}

variable {v out : State} {m : Memory}

variable {u back t w : State}

/-- The machine's chaining words coincide with the independent
initialization vector, in the same order. -/
theorem WriteCall.words (call : WriteCall key t w) (j : Fin 5) :
    readLE w.mem (w.regs 0 + word (4 * j.val)) 4 =
      (Ripemd160.initialHash[j.val]'j.isLt).toBitVec.zeroExtend 64 :=
  Ripemd.StateAt.words call.init j

/-- At Write the receiver holds the initial state and the input slice
holds the SHA-256 result. The handler's result allocation is intact. -/
def WriteAt (m : Memory) (sig : List UInt8) (signature key : Script.Token)
    (u back t w : State) : Prop :=
  RipemdAt m sig signature key u back t ∧ WriteCall key t w ∧
    HashLive m w.mem sig signature key ∧ RipemdCode w.mem ∧
    readLE w.mem (w.regs 14 + 16) 8 = 0x7000 ∧
    readLE w.mem (hashFrame + 280) 8 = hashFrame + 392 ∧
    readLE w.mem (hashFrame + 288) 8 = btcdAMD64OpcodeHash160Base + 103 ∧
    readLE w.mem (hashFrame + 320) 8 = u.regs 0 ∧
    readLE w.mem (hashFrame + 384) 8 = window 4

/-- The checked initializer keeps the live caller data disjoint from
its local frame and argument area while preparing the real Write call. -/
theorem RipemdAt.toWrite (run : RipemdAt m sig signature key u back t)
    (src : ParseInput permissions live m old 0x6000 0xc000 (word sig.length) sig) :
    ∃ w, WriteAt m sig signature key u back t w := by
  obtain ⟨w, call⟩ := run.invoke
  have before := run
  obtain ⟨_, start, data, code, guard⟩ := before
  have saved (a : Word) (low : methodBase.toNat + 216 ≤ a.toNat) (fit : a.toNat + 8 ≤ 2^64) :=
    call.effect _ _ (separate (by decide) fit (.inl low))
  have kept : Core.Heap.Preserved live old 296 t.mem w.mem :=
    fun _ _ held gap => call.effect _ _ (outside (by decide) (by decide) held gap)
  refine ⟨w, run, call, data.afterStack src (by decide) (by decide) call.effect,
    code.after kept, ?_, (saved _ (by decide) (by decide)).trans start.saved,
    (saved _ (by decide) (by decide)).trans start.outer,
    (saved _ (by decide) (by decide)).trans start.spill,
    (saved _ (by decide) (by decide)).trans start.result⟩
  rw [start.thread.1] at guard
  rw [call.thread.1]
  exact (call.effect _ _ (separate (by decide) (by decide) (by decide))).trans guard

/-- The selected caller reaches Write after any choice of scratch
for the explicit SHA-256 reply. -/
def WriteEntry (i count : Nat) (sig h : List UInt8) (signature key : Script.Token) : Prop :=
  let m := DigestLayout.memory i count sig (Script.payToPubKeyHashScript h)
  ∃ u, ShaAt m i sig h signature key u ∧ ShaRequest u ∧
    ∀ scratch, ∃ back t w, shaReply scratch u = some back ∧
      WriteAt m sig signature key u back t w

/-- The mapped caller initializes the RIPEMD-160 receiver and passes
Write the exact SHA-256 digest of the second unlocking push. -/
theorem ripemdWriteEntry (valid : i < count) (fit : count ≤ 2 ^ 21)
    (unlock : PushSequence sig [signature, key]) (size : h.length = 20) :
    WriteEntry i count sig h signature key := by
  have small := unlock.pairLength.trans (by decide : 1050 ≤ 10000)
  have pkSmall := (keyHashLength size).le.trans (by decide : 25 ≤ 10000)
  have ok := DigestLayout.ordered valid fit small pkSmall
  have src := Split.parsed (data := 0xc000) (by decide) (by decide)
    (SplitFixture.unlocking ok) unlock.parses small
  obtain ⟨u, run, request, returns⟩ := ripemd valid fit unlock size
  refine ⟨u, run, request, ?_⟩
  intro scratch
  obtain ⟨back, t, reply, prev⟩ := returns scratch
  obtain ⟨w, enter⟩ := prev.toWrite src
  exact ⟨back, t, w, reply, enter⟩

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
