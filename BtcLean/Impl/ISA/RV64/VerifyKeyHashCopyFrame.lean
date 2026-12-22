import BtcLean.Impl.ISA.RV64.VerifyKeyHashAllocate

/-!
  # Read-only caller data across the RV64 duplicate

  The caller can use an imported function after duplication
  even when a one-byte key bypasses the earlier bulk copy.

  Checked claims:
  * The duplicate preserves read-only live fields outside the helper frame.
  * The resolved memmove target survives both scripts through HASH160.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open Verify (child)
open VerifyWitness (sp away)
open VerifySequencePool (permissions)
open VerifySequenceFixture (imageIndex readable writable access)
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

open Eval.Payload.Sequence (protectSpan retainedSpan retainedCaller)
open BtcLean.Impl.ISA.SpendImages

variable {a₀ : Word} {k : Nat} {keep : Word → Prop}

private theorem across (ro : Span (fun x => ¬permissions.writable x) a₀ k)
    (path : CheckedTrace permissions s t) : readLE t.mem a₀ k = readLE s.mem a₀ k := by
  have frame : Tokenizer.Keeps (fun x => ¬permissions.writable x) s.mem t.mem :=
    fun _ h => path.frame h
  exact frame.read ro

private theorem throughNew {base link dst n p : Word}
    (ro : Span (fun x => ¬permissions.writable x) a₀ k) (held : Span keep a₀ k)
    (req : Eval.Numeric.ViaNew permissions keep VerifySequencePool.respond base link dst n p s t) :
    readLE t.mem a₀ k = readLE s.mem a₀ k := by
  obtain ⟨_, _, path, _, _, _, _, _, _, _, back, _, tail⟩ := req
  exact (across ro tail).trans ((back.2.2.read held).trans (across ro path))

private theorem throughCopy {fn link dst src p : Word} {n : Nat}
    (ro : Span (fun x => ¬permissions.writable x) a₀ k) (held : Span keep a₀ k)
    (via : if n = 1 then CheckedTrace permissions s t else
      Memmove.Via permissions keep VerifySequencePool.respond fn link dst src p n s t) :
    readLE t.mem a₀ k = readLE s.mem a₀ k := by
  split at via
  · exact across ro via
  obtain ⟨_, path, _, _, _, _, _, _, back, _⟩ := via
  exact (back.2.2.read held).trans (across ro path)

private theorem both {old dest : Word} {n : Nat} (held : Span keep a₀ k) :
    Span (StackCopy.bothArrays keep old dest n) a₀ k :=
  held.mono (fun _ h => .inl (.inl h))

/-- Every read-only caller field beyond the helper frame
survives the duplicate's allocations, copies and both releases. -/
theorem duplicateRead {old : Word} {live : Word → Prop}
    (step : Eval.Dup.Step permissions live VerifySequencePool.respond coreRV64EvalScriptBase
      0x5300 (child sp) old address array fresh [(ptr, signature), (address, key)] key v w)
    (held : Span live a₀ k) (ro : Span (fun x => ¬permissions.writable x) a₀ k)
    (gap : DisjointRead (child sp + -112) 112 a₀ k) :
    readLE w.mem a₀ k = readLE v.mem a₀ k := by
  obtain ⟨_, _, _, _, ⟨_, _, alloc, temp, ready⟩,
    ⟨_, _, _, ⟨_, _, ⟨_, grow, data⟩, move, trace, _⟩,
      ⟨_, request, _, resume⟩, tail, _, ret⟩,
    ⟨_, del, _, back⟩, last⟩ := step
  have one := throughNew ro (protectSpan held) alloc
  have two := throughCopy ro (protectSpan held) temp
  have three := throughNew ro (StackCopy.beforeMove_prior (retainedSpan held)) grow
  have four := throughNew ro (both (retainedSpan held)) data
  have five := throughCopy ro (both (retainedSpan held)) move
  have six := resume.2.2.read (StackCopy.afterMove_prior (retainedSpan held))
  have seven := back.2.2.read (retainedCaller _ _ _ held gap)
  rw [across ro last, seven, across ro del.1, across ro (tail.tail ret), six,
    across ro request.1, across ro trace, five, four, three, across ro ready, two, one]

/-- The loader's memmove jump slot is read-only on these paths. -/
theorem readonlyMove : Span (fun x => ¬permissions.writable x) coreRV64MemmoveSlot 8 := by
  apply EngineWitness.interval (by decide)
  intro x lo hi
  change 0xd04108 ≤ x.toNat at lo
  change x.toNat < 0xd04108 + 8 at hi
  simp only [permissions]
  omega

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The live memmove entry and its resolved target survive both
scripts up to the handler and all four hash calls. -/
theorem HandlerHistory.move
    (origin : HandlerHistory sig hash signature key ptr address array fresh out)
    (size : hash.length = 20) : Memmove.Resolved permissions 0 0x5300 out.mem := by
  obtain ⟨mapped, ex⟩ :=
    origin.code size .memmove (imageIndex coreRV64MemmovePLTBase) rfl (by decide +kernel)
  obtain ⟨_, _, _, frame, _, _, _, _, _, _, sub, keep, first, step, after⟩ := origin
  have small : (118 :: 169 :: 20 :: (hash ++ [136, 172])).length ≤ 10000 := by simp [size]
  obtain ⟨⟨_, _, read, value, bit⟩, _, _, slot, safe, _⟩ :=
    library (sig := sig) small 20 (by decide)
  have dup := duplicateRead step ((kept (by decide)).mono sub) readonlyMove
    (away (by decide))
  refine ⟨mapped, ex, read, ?_, bit⟩
  exact (frame coreRV64MemmoveSlot 8 (away (by decide)) (away (by decide))).trans
    ((across readonlyMove after).trans (dup.trans ((across readonlyMove first).trans
      ((keep _ _ ⟨slot, away (by decide), safe⟩).trans value))))

/-- The original execution preserves the resolved memmove target. -/
theorem FromHandler.move (origin : FromHandler sig hash signature key ptr address array fresh out)
    (size : hash.length = 20) : Memmove.Resolved permissions 0 0x5300 out.mem :=
  origin.history.move size

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
