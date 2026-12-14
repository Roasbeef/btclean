import BtcLean.Impl.ISA.RV64.EngineWitnessRipemdWrite

/-!
  # The linked RV64 RIPEMD-160 Write entry on the selected input

  Checked claims:
  * The wrapper calls the mapped Write method on the selected key's
    SHA-256 output, with Lean's five IV words and zero counters.
  * Both unlocking items and the result allocation remain available
    for every choice of scratch in the modeled SHA-256 response.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

variable {i count : Nat} {sig h : List UInt8} {signature key : Script.Token}

variable {m : Memory} {u back : State}

open BtcLean.Impl.ISA.Scan (Framed)


variable {t w : State}

/-- Every initial word in the receiver matches Lean's RIPEMD-160 IV. -/
theorem WriteCall.words (call : WriteCall key t w) (j : Fin 5) :
    readLE w.mem (w.regs 10 + word (4 * j.val)) 4 =
      (Ripemd160.initialHash[j.val]'j.isLt).toBitVec.zeroExtend 64 :=
  Ripemd.StateAt.words call.init j

/-- The selected caller reaches Write with both unlocks and the
designated destination still present, before any method response. -/
def WriteAt (m : Memory) (sig : List UInt8) (signature key : Script.Token)
    (u back t w : State) : Prop :=
  RipemdAt m sig signature key u back t ∧ WriteCall key t w ∧
  HashLive m w.mem sig signature key ∧ RipemdCode w.mem ∧
  readLE w.mem (w.regs 27 + 16) 8 = 0x7000 ∧
  readLE w.mem (hashBase old + 168) 8 = u.regs 10 ∧
  readLE w.mem (hashBase old + 240) 8 = window 4

/-- The linked initializer preserves the selected scriptSig items,
saved caller slots, mapped methods and guard through the Write call. -/
theorem RipemdAt.toWrite (run : RipemdAt m sig signature key u back t) :
    ∃ w, WriteAt m sig signature key u back t w := by
  obtain ⟨w, call⟩ := run.invoke
  obtain ⟨_, start, data, code, guard⟩ := id run
  have held := data.afterStack (by decide) (by decide) call.effect
  have kept : Core.Heap.Preserved live old 296 t.mem w.mem :=
    fun _ _ h gap => call.effect _ _ (outside (by decide) (by decide) h gap)
  have same (a : Word) (lo : methodBase.toNat + 208 ≤ a.toNat) (hi : a.toNat + 8 ≤ 2^64) :=
    call.effect _ _ (separate (by decide) hi (.inl lo))
  refine ⟨w, run, call, held, code.after kept, ?_,
    (same _ (by decide) (by decide)).trans start.spill,
    (same _ (by decide) (by decide)).trans start.result⟩
  rw [start.thread] at guard
  rw [call.thread]
  exact (call.effect _ _ (separate (by decide) (by decide) (by decide))).trans guard

/-- All modeled SHA-256 returns lead into the same linked Write method. -/
def WriteEntryIn (m : Memory) (i : Nat) (sig h : List UInt8)
    (signature key : Script.Token) : Prop :=
  ∃ u, ShaAt m i sig h signature key u ∧ ShaRequest u ∧
    ∀ scratch, ∃ back t w, shaReply scratch u = some back ∧
      WriteAt m sig signature key u back t w

/-- The same checkpoint in the original zero-filled caller. -/
def WriteEntry (i count : Nat) (sig h : List UInt8) (signature key : Script.Token) : Prop :=
  WriteEntryIn (DigestLayout.memory i count sig (Script.payToPubKeyHashScript h))
    i sig h signature key

/-- For two nonempty pushes the wrapper passes Write the 32-byte
digest of the second item, with the actual initialized receiver. -/
theorem ripemdWriteEntryIn {initial : Memory}
    (valid : i < count) (fit : count ≤ 2 ^ 21)
    (unlock : PushSequence sig [signature, key]) (size : h.length = 20)
    (ok : Segment.Installed initial
      (DigestLayout.parts i count sig (Script.payToPubKeyHashScript h))) :
    WriteEntryIn initial i sig h signature key := by
  obtain ⟨u, run, request, returns⟩ := ripemdIn valid fit unlock size ok
  refine ⟨u, run, request, ?_⟩
  intro scratch
  obtain ⟨back, t, reply, prev⟩ := returns scratch
  obtain ⟨w, enter⟩ := prev.toWrite
  exact ⟨back, t, w, reply, enter⟩

/-- The original caller specializes this path to its initial memory. -/
theorem ripemdWriteEntry (valid : i < count) (fit : count ≤ 2 ^ 21)
    (unlock : PushSequence sig [signature, key]) (size : h.length = 20) :
    WriteEntry i count sig h signature key :=
  ripemdWriteEntryIn valid fit unlock size (stock valid fit unlock size)

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
