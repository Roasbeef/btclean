import BtcLean.Impl.ISA.RV64.VerifyKeyHashSpare

/-!
  # The RV64 Core script pointer and guard cell

  Both script loads and the guard indirection lie outside the
  verifier writes, reader spills and all hash buffers.

  Checked claims:
  * The verifier retains the original script metadata and guard indirection.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open Verify (child)
open VerifyWitness (sp away)
open VerifySequencePool (permissions)
open VerifySequenceFixture (readable writable access)
open Tokenizer (word)

set_option maxRecDepth 65536

variable {r : Nat → Word} {m : Memory}


open VerifySequenceFixture (kept live)
open Core.SequencePool (reader)

variable {sig hash signature key : List UInt8} {ptr address array fresh : Word}
  {x z v w u y t : State} {one two three : Memory}
open Eval.Dup (LoopRegs)
open BtcLean.Impl.ISA.TokenizerImages

variable {s a b c out : State} {fourth : Memory}

open Core.SequencePool (headers payload)
open VerifySequencePool (respond)
open BtcLean.Impl.ISA.SpendImages
open Scan (Framed)
open Eval.Payload.Sequence (protectSpan)
open Core.StackItems (regionSpan)

open VerifySequenceFixture (regs outside)
open VerifyWitness (low)

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- A read from the script, checker or guard cell agrees with
the original image after all previous instructions and services. -/
theorem Stacked.readFrom {p : Word} {n : Nat}
    (run : Stacked ptr address array fresh signature key out t)
    (origin : HandlerHistory sig hash signature key ptr address array fresh out)
    (region : 0x3000 ≤ p.toNat ∧ p.toNat + n ≤ 0x4000000 ∧
      (p.toNat + n ≤ 0x4000 ∨ (0x4800 ≤ p.toNat ∧ p.toNat + n ≤ 0x4900) ∨
        0x8000 ≤ p.toNat)) :
    readLE t.mem p n =
      readLE (VerifySequenceFixture.memory (118 :: 169 :: 20 :: (hash ++ [136, 172]))) p n := by
  have held := VerifySequenceFixture.keptRegion region.2.1
  have ro : Span (fun x => ¬permissions.writable x) p n := by
    apply EngineWitness.interval (by omega)
    intro x lo hi
    simp only [permissions]
    omega
  have apart {q : Word} {k : Nat} (loc : q.toNat + k ≤ 2 ^ 64 ∧
      (0x4000 ≤ q.toNat ∧ q.toNat + k ≤ 0x4800 ∨
        0x4900 ≤ q.toNat ∧ q.toNat + k ≤ 0x8000 ∨ 0x4000000 ≤ q.toNat)) :
      DisjointRead q k p n := away (by omega)
  have safe : Verify.Protected live sp low (regs 15) p n :=
    ⟨held, apart (by decide), outside (by omega)⟩
  obtain ⟨_, _, _, frame, _, _, _, _, _, _, sub, keep, first, step, after⟩ := origin
  have trace {a b : State} (path : CheckedTrace permissions a b) :
      readLE b.mem p n = readLE a.mem p n := by
    have same : Tokenizer.Keeps (fun x => ¬permissions.writable x) a.mem b.mem :=
      fun _ h => path.frame h
    exact same.read ro
  rw [run.read held (apart (by decide)) (apart (by decide)),
    frame _ _ (apart (by decide)) (apart (by decide)),
    trace after, duplicateRead step (held.mono sub) ro (apart (by decide)),
    trace first, keep _ _ safe]
  exact Core.SplitScript.frame _ sig _ _ (Core.SplitScript.apart (by omega))

/-- The clear caller keeps the supplied script, checker and guard reads. -/
theorem Stacked.readOnly {p : Word} {n : Nat}
    (run : Stacked ptr address array fresh signature key out t)
    (origin : FromHandler sig hash signature key ptr address array fresh out)
    (region : 0x3000 ≤ p.toNat ∧ p.toNat + n ≤ 0x4000000 ∧
      (p.toNat + n ≤ 0x4000 ∨ (0x4800 ≤ p.toNat ∧ p.toNat + n ≤ 0x4900) ∨
        0x8000 ≤ p.toNat)) :
    readLE t.mem p n =
      readLE (VerifySequenceFixture.memory (118 :: 169 :: 20 :: (hash ++ [136, 172]))) p n :=
  run.readFrom origin.history region

/-- A read from the script object or the guard cell agrees with
the original image after all previous instructions and services. -/
theorem Stacked.constant {p : Word} {n : Nat}
    (run : Stacked ptr address array fresh signature key out t)
    (origin : FromHandler sig hash signature key ptr address array fresh out)
    (region : 0x3000 ≤ p.toNat ∧ p.toNat + n ≤ 0x4000000 ∧
      (p.toNat + n ≤ 0x4000 ∨ 0x8000 ≤ p.toNat)) :
    readLE t.mem p n =
      readLE (VerifySequenceFixture.memory (118 :: 169 :: 20 :: (hash ++ [136, 172]))) p n :=
  run.readOnly origin (by omega)

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
