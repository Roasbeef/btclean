import BtcLean.Impl.ISA.X86.VerifyUnlockFlagBackupLiteralRuntime

/-!
  # The direct P2PKH read with the original caller flags

  The verified reader runs with the saved region included in
  its live set. Exactly one 20-byte allocation is required.

  Checked claims:
  * The cursor after the real read points at OP_EQUALVERIFY.
  * The active items, signature-check inputs and saved pair survive.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Core
open VerifyWitness (sp)

set_option maxRecDepth 65536

variable {second : Bool} {b c s t u v : State} {ptr : Word} {n : Nat}

open VerifyWitness (low)
open Core.SequencePool (reader Earlier)
open BtcLean.Impl.ISA.EvalImages

variable {hash signature key : List UInt8} {address : Word}
  {loop ended : State} [supplied : Core.CallerMemory (BitVec 64)]

/-- The exact commitment read returns a fresh 20-byte vector
and leaves the remainder of the script and both stacks intact. -/
theorem readCommitment
    (entry : AtCommitment hash signature key ptr address
      (Core.SequencePool.headers 4) (Core.SequencePool.payload 2) ended loop)
    (earlier : Earlier live (hashItems ptr address (Core.SequencePool.payload 2) signature key))
    (size : hash.length = 20) :
    ∃ ready, LiteralReady hash (Core.SequencePool.headers 4)
      (hashItems ptr address (Core.SequencePool.payload 2) signature key) loop ready ∧
      LiteralKeeps ended.mem ready.mem := by
  have path := entry.path
  have frame := path.frame
  have fit : 2 + (20 :: (hash ++ [136, 172])).length ≤ 25 := by simp [size]
  obtain ⟨last, rd, r, env⟩ := frame.source.inputs size fit (by decide)
  have code := region_mapped frame.image 0 2048
  have ex := region_span (executable (a := coreAMD64EvalScriptBase)
    (n := coreAMD64EvalScript.size) (by decide) (by decide +kernel))
    (by decide +kernel : 0 + 2048 ≤ coreAMD64EvalScript.size)
  rw [BitVec.add_zero, ← Eval.body_eq] at code ex
  have safe : DisjointRead sp 1848 (data + 2) (20 :: (hash ++ [136, 172])).length := by
    simp only [List.length_cons, List.length_append, List.length_nil, size]
    exact separate (by decide) (by decide) (by decide)
  let items := hashItems ptr address (Core.SequencePool.payload 2) signature key
  have runtime := readerRuntime earlier rfl loop
  have run := Eval.Payload.read (f := loop.flags) (response := respond)
    (live := readLive items) code (readable (by decide))
    (writable (by decide) (by decide)) path.regs.1 path.regs.2.1 frame.refs
    (by rw [path.regs.2.2]; exact last) (by rw [path.regs.2.2]; exact readable (by decide))
    (by rw [path.regs.2.2]; exact readable (by decide)) ex rd entry.rest path.iter safe
    (separate (by decide) (by decide) (by decide)) (literalRead size)
    (by simp [size]) (by simp [size]) entry.empty
    (env.extend fun _ h => .inl (.inl (.inl h)))
    (by rw [← path.pc, ← path.tls]; exact runtime)
  rw [← path.pc, ← path.tls] at run
  obtain ⟨buf, t, path', state⟩ := run
  change Eval.Payload.Allocated _ _ _ _ _ _ _ hash.length loop t at path'
  rw [size] at path'
  obtain ⟨rfl, supply⟩ := entry.supply.reader (by decide) path'
  rw [path.regs.2.2, path.tls] at state
  obtain ⟨read, kept⟩ := literalReadFrame path' state supply
  exact ⟨t, read.state frame entry.stack path.active entry.rest size,
    (LiteralKeeps.advance path.mem).trans kept⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
