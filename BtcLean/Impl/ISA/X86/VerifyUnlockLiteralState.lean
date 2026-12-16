import BtcLean.Impl.ISA.X86.VerifyUnlockLiteralRead

/-!
  # State after the x86-64 commitment read

  No stack insertion has run yet. The reader owns its allocation
  independently of the main stack. Both remaining opcodes still
  belong to the original locking bytes.

  Checked claims:
  * The prior items, source, position and control words survive.
  * The next unread byte is OP_EQUALVERIFY at offset 23.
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
open BtcLean.Impl.ISA.TokenizerImages
open Core.SequencePool (reader payload)
open Core.StackItems (withRegion)
open Eval.Payload.Sequence (occupied)

variable {array fresh : Word} {last ctor back call done ripemd fin result ended : State}
  {scratch heap : Memory} {r : Nat → Word} {a : Word} {n : Nat}

variable {loop ready : State}

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The direct push has a separate 20-byte buffer. The original
stack and interpreter control fields are ready for dispatch. -/
structure LiteralReady (hash : List UInt8) (array : Word) (items : Items)
    (loop ready : State) : Prop where
  /-- GetScriptOp has returned the commitment to the interpreter. -/
  via : LiteralRead hash array items loop ready
  /-- The caller's control words, slot and code remain intact. -/
  frame : LiteralFrame hash ready.mem
  /-- All earlier stack items are intact. -/
  stack : MainStack permissions live ready.mem sp array 4 items
  /-- The opcode is active. -/
  active : (readLE ready.mem (sp + 112#64) 4).truncate 32 = -1
  /-- The read itself did not advance the opcode position. -/
  pos : readLE ready.mem (sp + 108#64) 4 = readLE loop.mem (sp + 108#64) 4
  /-- The cursor moved past the length and all twenty data bytes. -/
  iter : readLE ready.mem (sp + 184#64) 8 = data + 23
  /-- Both remaining checks are present in order. -/
  rest : Core.ScriptRange ready.mem (data + 23) (data + 25) [136, 172]

/-- A reader protects the whole main stack in addition to the
external fields that the interpreter still needs. -/
theorem LiteralRead.state
    (read : LiteralRead hash array items loop ready)
    (frame : LiteralFrame hash loop.mem)
    (prior : MainStack permissions live loop.mem sp array 4 items)
    (active : (readLE loop.mem (sp + 112#64) 4).truncate 32 = -1)
    (rest : Core.ScriptRange loop.mem (data + 2) (data + 25) (20 :: (hash ++ [136, 172])))
    (size : hash.length = 20) : LiteralReady hash array items loop ready := by
  obtain ⟨_, _, _, keep, _, _, iter, alloc, _⟩ := read.2.1
  have fit : 2 + 23 ≤ 25 := by decide
  obtain ⟨_, _, r, env⟩ := frame.source.inputs size fit (by decide)
  have same := keep.slot (env.extend (more := occupied live array 4 items)
    fun _ h => .inl (.inl h)).reserved env.copy.depth
  have stack : Eval.Payload.Sequence.Stack permissions live loop.mem array 4 items
      (reader 20) hash.length :=
    ⟨List.length_pos_iff.mpr prior.nonempty, prior.fits, prior.storage, alloc⟩
  have stored : Eval.Payload.Sequence.Stack permissions live ready.mem array 4 items
      (reader 20) hash.length := stack.after alloc fun _ _ span gap =>
    keep.external span (gap _ _ (held (by decide))) (gap _ _ (held (by decide)))
  have outside {a : Word} {n : Nat} (safe : External a n) :
      readLE ready.mem a n = readLE loop.mem a n :=
    keep.external (safe.1.1.mono fun _ h => .inl (.inl h)) safe.1.2.1
      (stackPrefix safe.1.2.2.1 (by decide))
  refine ⟨read, frame.after (fun _ _ fit _ op hdr => same _ _ fit op hdr)
    (fun _ _ gap => outside gap), ⟨prior.nonempty, prior.fits, prior.header.after ?_,
    stored.stored⟩, ?_, same _ _ (by decide) (by decide) (by decide), ?_, ?_⟩
  · have lo : DisjointRead low 136 (sp + 1984#64) 24 :=
      separate (by decide) (by decide) (by decide)
    have hi : DisjointRead sp 1848 (sp + 1984#64) 24 :=
      separate (by decide) (by decide) (by decide)
    intro i bound
    exact keep.external (((held (by decide)).field i 8 bound).mono fun _ h => .inl (.inl h))
      (lo.field i 8 bound) (hi.field i 8 bound)
  · rw [same _ _ (by decide) (by decide) (by decide), active]
  · rw [iter, Script.Token.byteSize, size]
    rfl
  have tail := rest.drop (k := 21) (by simp [size])
  rw [List.drop_cons (by decide : 0 < 21), show 21 - 1 = 20 from rfl,
    List.drop_left' size] at tail
  change Core.ScriptRange loop.mem (data + 23) (data + 25) [136, 172] at tail
  apply tail.after
  intro i hi
  have src : External (data + 23) 2 :=
    ⟨⟨held (by decide), separate (by decide) (by decide) (by decide),
      separate (by decide) (by decide) (by decide),
      fun _ => separate (by decide) (by decide) (by decide)⟩,
      separate (by decide) (by decide) (by decide)⟩
  have eq := outside ⟨src.1.field i 1 hi, src.2.field i 1 hi⟩
  rw [Btcd.RiscV.readByte, Btcd.RiscV.readByte] at eq
  simpa [word, BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) eq

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
