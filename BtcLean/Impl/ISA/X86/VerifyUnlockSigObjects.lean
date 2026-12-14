import BtcLean.Impl.ISA.X86.VerifyUnlockSigFrames
import BtcLean.Impl.ISA.X86.OneByte

/-!
  # The two live CScript objects at the x86-64 builder

  The direct-mode size words denote 25 scriptCode bytes and an
  empty destination. Both are read from the actual stack after the
  nested CALL pushes its return link.

  Checked claims:
  * The two inline sizes agree with the copied and empty ranges.
  * Each of the 25 copied bytes equals the original locking script.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Core.StackItems (Items withRegion withItems prior)
open Core.SequencePool (reader payload headers)
open StackCopy (DataAllocation)
open BtcLean.Impl.ISA.TokenizerImages
open VerifyWitness (sp low)

set_option maxRecDepth 65536

variable {sig pk hash tail signature key : List UInt8} {tokens : List Script.Token}
  {m : Memory} {items : Items} {old stop ptr address : Word} {count : Nat} {v : State}

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Span)
variable {array fresh : Word} {last ctor back call done ripemd fin result ended : State}
  {scratch heap : Memory} {r : Nat → Word} {a : Word} {n : Nat}

variable {checked next start entry w u out req alloc : State} {yes : Bool}

open Eval.Payload.Sequence (occupied)
open BtcLean.Impl.Btcd.RiscV (storeLE)
variable {t point sent target before : State}

open Eval.CheckSig
variable {s : State}

/-- Earlier fields outside the script copy, new object and return
link keep the contents installed by EvalChecksig. -/
theorem BuilderPath.kept (path : BuilderPath s t) {a : Word} {n : Nat}
    (args : DisjointRead (helperSP - 8) 8 a n)
    (target : DisjointRead (helperSP + 80) 32 a n)
    (source : DisjointRead (helperSP + 48) 25 a n) :
    readLE t.mem a n = readLE
      (localScript s.mem helperSP 0x4800 (readLE s.mem (0x6000 + 40) 8) s.regs) a n := by
  obtain ⟨_, _, mem, _, entry⟩ := path.via
  obtain ⟨_, copied, _, store⟩ := entry.stores
  rw [store, builderRead _ args target, copied _ _ source, mem]

/-- The signature builder receives an empty inline CScript. -/
theorem BuilderPath.blank (path : BuilderPath s t) :
    Core.Storage t.mem (t.regs 7) (t.regs 7) 0 := by
  obtain ⟨_, _, _, _, entry⟩ := path.via
  obtain ⟨_, _, _, store⟩ := entry.stores
  have last : readLE t.mem (helperSP + 104) 8 = 0 := by
    rw [store, atBuilder, DisjointRead.read_store
      (separate (by decide) (by decide) (by decide)), Eval.CheckSig.blank, Scan.read_eight]
  refine .inl ⟨?_, by decide, rfl⟩
  rw [path.args.1, ← Next.readFour]
  exact congrArg (BitVec.zeroExtend 64)
    (Eval.Hash.readHalves.2.trans (congrArg (fun v : Word => (v >>> 32).truncate 32) last))

/-- The measured scriptCode object stays in direct mode with size 25. -/
theorem BuilderPath.inlineSize (path : BuilderPath s t) :
    Core.Storage t.mem (helperSP + 48) (helperSP + 48) 25 := by
  refine .inl ⟨?_, by decide, rfl⟩
  change readLE t.mem (helperSP + 76) 4 = word 25
  rw [path.kept, localScript, inlineMemory, ← Next.readFour, Btcd.RiscV.readLE_store32]
  · rfl
  all_goals exact separate (by decide) (by decide) (by decide)

/-- The inline scriptCode is exactly the locking program that supplied
the original interpreter's RDX and RCX. -/
theorem BuilderPath.inlineView (path : BuilderPath s t)
    (src : Core.ScriptRange s.mem data (data + 25) (Script.payToPubKeyHashScript hash))
    (size : hash.length = 20) :
    Core.ScriptRange t.mem (helperSP + 48) (helperSP + 73)
      (Script.payToPubKeyHashScript hash) := by
  have n := Spend.keyHashLength size
  refine ⟨by rw [n]; decide, src.bound, fun i hi => ?_⟩
  have fit : i < 25 := n ▸ hi
  obtain ⟨_, _, mem, _, entered⟩ := path.via
  rw [entered.bytes i fit, mem]
  have apart : DisjointRead helperSP 184 data 25 :=
    separate (by decide) (by decide) (by decide)
  exact ((localFrame _ _ _ _ _).byte apart fit).trans (src.contents i hi)

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
