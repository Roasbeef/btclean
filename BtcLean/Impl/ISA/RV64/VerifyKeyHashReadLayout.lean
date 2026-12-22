import BtcLean.Impl.ISA.RV64.VerifyKeyHashReadStack

/-!
  # The RV64 Core commitment insertion site

  The previous push grew the array to capacity four. The reader
  uses its own vector, so the remaining slot can hold a copy.

  Checked claims:
  * The linked in-place insertion can use the caller's actual slot and reader.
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

open Core.SequencePool (headers payload)
open VerifySequencePool (respond)
open BtcLean.Impl.ISA.SpendImages
open Scan (Framed)
open Eval.Payload.Sequence (protectSpan)
open Core.StackItems (regionSpan)

open Eval.Payload.Sequence (protect retain retainedSpan Store Registers)
open Core.StackItems (prior)
open Eval.Payload (Kept)
open Eval.Payload.Sequence (during duringSpan)

variable {reserved : Word → Prop} {flags : Word}
  {outer : (Nat → Word) → Memory → Prop}

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The checked read returns with the interpreter and allocator
text intact, the linked depth multiplier and a spare fourth slot. -/
theorem LiteralRead.layoutFrom
    (run : LiteralRead ptr address array hash signature key w u reserved)
    (cont : Continued ptr address array hash signature key t w flags outer)
    (stack : Stacked ptr address array fresh signature key out t)
    (origin : HandlerHistory sig hash signature key ptr address array fresh out)
    (done : Hashed signature key ptr address array fresh out)
    (res : Reservation reserved ptr address array signature key)
    (size : hash.length = 20) :
    let items := [(ptr, signature), (address, key), (payload 2, Hash160.hash160 key)]
    Eval.Payload.Spare.Layout permissions
      (during (retain reserved items (reader 20) 20) (child sp)) u.mem
      coreRV64EvalScriptBase u.regs array (reader 20) 3 4 20 hash := by
  have store := run.storeFrom cont res size
  have space := store.contents.2.1.withReader store.contents.2.2 store.reader
  have source := regionSpan reserved space.2.2.2.1.1
  have evalCode := stack.mapped (kept (by decide +kernel)) (away (by decide +kernel))
    (away (by decide +kernel)) done.2.2.2.2.1
  have ex := done.2.2.2.2.2.1
  have inv := stack.mapped (kept (by decide)) (away (by decide)) (away (by decide))
    (origin.inverse size)
  obtain ⟨alloc, ax⟩ :=
    origin.code size .allocate (imageIndex coreRV64OperatorNewBase) rfl (by decide +kernel)
  have allocCode := stack.mapped (kept (by decide)) (away (by decide)) (away (by decide)) alloc
  obtain ⟨_, _, mem, ctrl, _, _, dst, _, regs, _⟩ := cont
  rw [← mem] at evalCode allocCode inv
  have state := run.registers regs
  have top := state.1.1
  have head := state.1.2.2.2.1.trans dst
  obtain ⟨path, _, _, keep, _, _, _, _, data⟩ := run
  rw [regs.1.1] at keep data
  change Core.Output.Holds _ _ _ (reader 20 + word hash.length) hash at data
  rw [size] at data
  have frame := protectSpan (items := [(ptr, signature), (address, key),
    (payload 2, Hash160.hash160 key)]) (array := array) (count := 4)
    (res.span (a := child sp) (n := 1744) (by decide))
  have loaded := Eval.Numeric.ViaNew.mapped path evalCode ex
    (protectSpan (res.span (by decide +kernel)))
  have library := Eval.Numeric.ViaNew.mapped path allocCode ax (protectSpan (res.span (by decide)))
  have factor : Text.Mapped coreRV64InverseThreeBase coreRV64InverseThree u.mem := by
    have span : Span reserved coreRV64InverseThreeBase coreRV64InverseThree.size :=
      res.span (by decide)
    have low : DisjointRead (child sp + -112) 112 coreRV64InverseThreeBase
        coreRV64InverseThree.size := away (by decide)
    have high : DisjointRead (child sp) 1744 coreRV64InverseThreeBase
        coreRV64InverseThree.size := away (by decide)
    intro i hi
    have fit : i + 1 ≤ coreRV64InverseThree.size := hi
    have eq := Kept.external keep (protectSpan (span.field i 1 fit))
      (low.field i 1 fit) (high.field i 1 fit)
    rw [readByte, readByte] at eq
    apply Eq.trans _ (inv i hi)
    simpa [word, BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) eq
  refine ⟨loaded, ex, duringSpan (retainedSpan (res.span (by decide +kernel)))
      (away (by decide +kernel)), library, ax, factor, access (by decide),
    duringSpan (retainedSpan (res.span (by decide))) (away (by decide)),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    Core.StackItems.restrictFresh space.2.1 (fun _ h => h.1), by decide, by decide,
    by decide, duringSpan (prior _ source) (away (by decide)), ?_, ?_, size.le, ?_⟩
  all_goals try simp only [top, head]
  · exact duringSpan (retainedSpan (res.span (by decide))) (away (by decide))
  · exact readable (by decide)
  · decide
  · exact (Kept.slot keep frame 112 (by decide) (by decide) (by decide)).trans ctrl.2.2.1.2.2.2.1
  · exact (Kept.slot keep frame 336 (by decide) (by decide) (by decide)).trans ctrl.2.2.2.1
  · exact (Kept.slot keep frame 344 (by decide) (by decide) (by decide)).trans ctrl.2.2.2.2.1
  · exact duringSpan (retainedSpan (res.span (by decide))) (away (by decide))
  · exact readable (by decide)
  · exact writable (by decide) (by decide)
  · decide
  · exact away (by decide)
  · exact store.header
  · exact away (by decide)
  · rw [size]
    exact space.2.2.1.2.1
  exact data

/-- The original commitment reader supplies the same spare-slot layout. -/
theorem LiteralRead.layout (run : LiteralRead ptr address array hash signature key w u)
    (cont : Continued ptr address array hash signature key t w)
    (stack : Stacked ptr address array fresh signature key out t)
    (origin : FromHandler sig hash signature key ptr address array fresh out)
    (done : Hashed signature key ptr address array fresh out)
    (size : hash.length = 20) :
    let items := [(ptr, signature), (address, key), (payload 2, Hash160.hash160 key)]
    Eval.Payload.Spare.Layout permissions
      (during (retain live items (reader 20) 20) (child sp)) u.mem
      coreRV64EvalScriptBase u.regs array (reader 20) 3 4 20 hash :=
  run.layoutFrom cont stack origin.history done .original size

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
