import BtcLean.Impl.ISA.X86.VerifyUnlockHashFrame

/-!
  # The x86-64 heap and code at the hash return

  OP_DUP has already invoked sized delete. The hash allocation has
  already reached operator new. Both targets must still be available.

  Checked claims:
  * Both helper images remain mapped at the SHA-256 invocation.
  * The third payload begins beyond the earlier payloads.
  * Each continuation extends its original hash path.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Core.SplitScript (src)
open Core.SequencePool (headers Earlier)
open Core.StackItems (withItems Items)
open VerifyWitness (sp low)

set_option maxRecDepth 65536

variable {sig pk hash tail signature key : List UInt8} {tokens : List Script.Token}
  {m : Memory} {items : Items} {old stop ptr address : Word} {count : Nat} {v : State}

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Span)
open Core.SequencePool (reader)
open Scan (Framed)

variable {array fresh : Word} {last ctor back call out done : State} {heap scratch : Memory}

variable {ripemd fin wrote result : State}

open BtcLean.Impl.ISA.TokenizerImages
open Core.SequencePool (payload)
open Core.StackItems (withRegion)

variable {u t entry pop : State} {r : Nat → Word}

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The SHA-256 entry inherits the delete target from OP_DUP and
the allocator target from the twenty-byte vector request. -/
theorem Writing.heapText
    (h : Writing sig hash signature key array ptr address fresh last ctor back call) :
    Mapped coreAMD64SizedDeleteBase coreAMD64SizedDelete call.mem ∧
    Mapped coreAMD64OperatorNewBase coreAMD64OperatorNew call.mem := by
  obtain ⟨old, v, t, u, req, dest, _, copy, run, _, request, _, _, mem, _, ready, _⟩ :=
    h.prior.prior
  obtain ⟨_, _, _, _, ⟨_, _, _, _, ⟨del, out, ⟨_, pc, release, ex, _⟩,
    reply, _, next⟩, final⟩, _⟩ := copy
  have free : del.pc = coreAMD64SizedDeleteBase := pc
  rw [free] at release ex
  rw [deleteAt free, Option.some.injEq] at reply
  subst out
  have path := (next.trans final).trans (run.trans request.path)
  have code := Eval.preserve path release ex
  have alloc : Mapped coreAMD64OperatorNewBase coreAMD64OperatorNew req.mem := by
    have image := request.text
    rw [request.pc] at image
    exact image
  rw [← mem] at alloc code
  have start := (ready.path.trans h.prior.path.path).trans (h.init.trace.trans h.call.path)
  exact ⟨Eval.preserve start code ex,
    Eval.preserve start alloc (executable (by decide) (by decide +kernel))⟩

/-- The allocator history fixes the 96-byte array and copied key
slot. The two prior payloads end before that slot. -/
theorem Writing.pool {first second : Script.Token}
    (h : Writing sig hash first.data second.data array ptr address fresh last ctor back call)
    (seq : Spend.PushSequence sig [first, second]) (size : hash.length = 20) :
    array = headers 4 ∧ fresh = payload 2 ∧
    Earlier live [(ptr, first.data), (address, second.data)] := by
  obtain ⟨old, v, t, u, req, out, path, copy, _⟩ := h.prior.prior
  have init := Split.supply ((Spend.keyHashLength size).le.trans (by decide)) (sig := sig)
  obtain ⟨_, prior, ready⟩ := inherited init seq (by simp) path
  obtain ⟨_, _, _, _, calls, _⟩ := copy
  obtain ⟨slots, source, _⟩ := afterDup ready (seq.bounds second (by simp)).2 calls
  exact ⟨slots, source, prior⟩

/-- The postcondition may be extended at the same state for each
choice of all four private scratch regions. The original SHA call
and its continuation remain available for the next step. -/
theorem HashThrough.extend
    {P Q : Word → Word → Word → Word → State → State → Prop}
    (h : HashThrough sig hash signature key P)
    (step : ∀ {array ptr address fresh last ctor back call ripemd done fin result fourth},
      Writing sig hash signature key array ptr address fresh last ctor back call →
      RipemdAt key call done ripemd →
      RipemdFinished key fourth ripemd fin result →
      Hashed hash signature key array ptr address fresh call result →
      P array ptr address fresh call result → Q array ptr address fresh call result) :
    HashThrough sig hash signature key Q := by
  obtain ⟨array, ptr, address, fresh, last, ctor, back, call, entry, responses⟩ := h
  refine ⟨array, ptr, address, fresh, last, ctor, back, call, entry, fun first => ?_⟩
  obtain ⟨s, t, r1, f1, after⟩ := responses first
  refine ⟨s, t, r1, f1, fun second => ?_⟩
  obtain ⟨done, ripemd, doneAt, here, live, a, b, header, writer, more⟩ := after second
  refine ⟨done, ripemd, doneAt, here, live, a, b, header, writer, fun third => ?_⟩
  obtain ⟨out, fin, r2, f2, last⟩ := more third
  refine ⟨out, fin, r2, f2, fun fourth => ?_⟩
  obtain ⟨result, returned, reached, next⟩ := last fourth
  exact ⟨result, returned, reached, step entry here returned reached next⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
