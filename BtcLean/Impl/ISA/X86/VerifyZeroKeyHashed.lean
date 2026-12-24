import BtcLean.Impl.ISA.X86.VerifyZeroKeyRipemdMethods

/-!
  # The key hash at the x86-64 return from RIPEMD

  The four service calls preserve the signature and both null keys.
  The finalization result lies in the separate digest buffer.

  Checked claims:
  * The client resumes at +9658 with the exact key hash and unread suffix.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.Core
open VerifyWitness (sp low)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open Core.SequencePool (reader)
open StackItems (Items)
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.TokenizerImages
open StackItems (withItems withRegion Contents Backed restrictFresh)
open Eval.Payload.Initial (zeroKeyItems)

variable {second : Bool} {b c s t u v : State} {ptr : Word} {n : Nat}
  {flags : Script.Flags} {signature sig pk hash : List UInt8} {token : Script.Token}
  {address : Word} {m out heap : Memory} {empty : Bool}

variable {array fresh : Word} {call ripemd fin result done : State} {scratch : Memory}

/-- The linked interpreter resumes with the actual output vector,
the three still-live items and its unread script and loader state. -/
structure ZeroKeyHashed (hash signature : List UInt8) (array : Word)
    (call result : State) : Prop where
  /-- The finalizer returned through its pushed link. -/
  pc : result.pc = coreAMD64EvalScriptBase + 9658
  /-- The stack and thread live at the same addresses. -/
  top : result.regs 4 = sp ∧ result.regs 5 = sp + 1840 ∧ result.fsBase = 0x6000
  /-- The script register, output address and ABI direction flag survive. -/
  saved : result.regs 12 = call.regs 12 ∧ result.regs 13 = reader 20 ∧
    result.directionFlag = false
  /-- The local vector holds the specification digest of the second push. -/
  digest : Core.Output.Holds result.mem (sp + 960#64) (reader 20) (reader 20 + 20)
    (Hash160.hash160 [])
  /-- This allocation cannot overlap any live payload or stack storage. -/
  space : StackCopy.DataAllocation (Core.StackItems.withRegion
    (withItems live (zeroKeyItems signature ++ [(0, [])])) array 96)
    permissions (reader 20) 20
  /-- The signature, empty key and copy remain represented. -/
  stack : ItemStack permissions live result.mem sp array 4
    (zeroKeyItems signature ++ [(0, [])])
  /-- The next 23 locking bytes still hold the committed push and checks. -/
  rest : Core.ScriptRange result.mem (data + 2) (data + 25) (20 :: (hash ++ [136, 172]))
  /-- The interpreter text remains mapped. -/
  code : Mapped coreAMD64EvalScriptBase coreAMD64EvalScript result.mem
  /-- The interpreter text remains executable. -/
  exec : UserSpan permissions.executable coreAMD64EvalScriptBase coreAMD64EvalScript.size
  /-- The allocator and resolved helper state still account for three occupied slots. -/
  supply : Supply result.mem 3
  /-- The first 960 bytes of the interpreter frame, including the stack
  argument, cursor and counters, agree with entry to SHA-256 Write. -/
  fields : ∀ i n : Nat, i + n ≤ 960 →
    readLE result.mem (sp + word i) n = readLE call.mem (sp + word i) n

/-- The complete result vector is available to the subsequent interpreter
code without changing the original stack, script or active loop fields. -/
theorem hashedZeroKey (h : RipemdFinished [] scratch ripemd fin result)
    (h₀ : RipemdAt [] call done ripemd)
    (live : ZeroKeyLive hash signature array ripemd.mem)
    (size : hash.length = 20) : ZeroKeyHashed hash signature array call result := by
  obtain ⟨fs, bp, script, buf⟩ := h.saved
  refine ⟨h.pc, ⟨h.top.1, bp, fs⟩, ⟨script.trans h₀.regs.2.2, buf, h.top.2⟩,
    zeroKeyDigestHolds h live, live.space, nullRipemdStack h.effects live.stack live.space,
    live.rest.after ?_, h.effects.image live.code, executable (by decide) (by decide +kernel),
    live.supply.frame h.effects.keeps, ?_⟩
  · intro i hi
    have bound : i < 23 := by simpa [size] using hi
    exact h.effects.byte (separate (by decide) (by decide) (by decide))
      (separate (by decide) (by decide) (by decide))
      (separate (by decide) (by decide) (by decide)) bound
  intro i n bound
  refine (h.effects _ _ ?_ ?_ ?_).trans (h₀.effects _ _ ?_ ?_ ?_)
  all_goals
    refine DisjointRead.field (base := sp) (n := 960) ?_ i n bound
    exact separate (by decide) (by decide) (by decide)

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
