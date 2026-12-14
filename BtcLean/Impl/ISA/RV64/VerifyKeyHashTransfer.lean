import BtcLean.Impl.ISA.RV64.VerifyKeyHashCopyFrame

/-!
  # Core's RV64 bulk copy request for HASH160

  The local vector is twenty bytes long. The interpreter stores
  the allocation pointers and takes the multi-byte copy branch.

  Checked claims:
  * The linked call reaches the memmove stub with the correct pointers and length.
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

/-- The newly allocated vector initially has an empty payload
and capacity for the twenty digest bytes. -/
def reserved (m : Memory) : Memory :=
  let a := headers 4
  store64 (store64 (store64 m (a + 48) (payload 2))
    (a + 56) (payload 2)) (a + 64) (payload 2 + 20)

/-- The linked bulk call passes both addresses and exactly twenty
bytes after writing the new vector's three header words. -/
theorem transfer
    (mapped : Text.Mapped coreRV64EvalScriptBase coreRV64EvalScript m)
    (ex : TextAccess permissions coreRV64EvalScriptBase coreRV64EvalScript.size)
    (top : r 2 = child sp) (dst : r 10 = payload 2)
    (slot : r 8 = headers 4 + 48) (len : r 20 = 20)
    (write : Span permissions.writable (headers 4) 96)
    (beginPtr : readLE m (child sp + 816) 8 = reader 20)
    (finish : readLE m (child sp + 824) 8 = reader 20 + 20) :
    CheckedArrives permissions ⟨coreRV64EvalScriptBase + 1912, r, m⟩ (fun call =>
      call.pc = 0 + coreRV64MemmovePLTBase ∧ call.regs 1 = coreRV64EvalScriptBase + 1960 ∧
      call.regs 10 = payload 2 ∧ call.regs 11 = reader 20 ∧ call.regs 12 = 20 ∧
      LoopRegs r call.regs ∧ call.regs 8 = headers 4 + 48 ∧ call.regs 20 = 20 ∧
      call.regs 25 = reader 20 ∧ call.mem = reserved m) := by
  rv_window mapped ex
  rw [slot, dst]
  refine resumeStore ex (Spend.rvSlot write (by decide) (by decide) (by decide) (by decide))
    mapped ?_
  intro first
  rv_window first ex
  rw [len, slot, BitVec.add_assoc, show (48 : Word) + 8 = 56 from rfl]
  refine resumeStore ex (Spend.rvSlot write (by decide) (by decide) (by decide) (by decide))
    first ?_
  intro second
  rv_window second ex
  rw [top, slot, BitVec.add_assoc, show (48 : Word) + 16 = 64 from rfl]
  refine ⟨access (by decide), ?_⟩
  have h1 : DisjointRead (headers 4 + 48) 8 (child sp + 816) 24 := away (by decide)
  have h2 : DisjointRead (headers 4 + 56) 8 (child sp + 816) 24 := away (by decide)
  have h3 : DisjointRead (headers 4 + 64) 8 (child sp + 816) 24 := away (by decide)
  erw [(h2.field 0 8 (by decide)).read_store, (h1.field 0 8 (by decide)).read_store, beginPtr]
  refine resumeStore ex (Spend.rvSlot write (by decide) (by decide) (by decide) (by decide))
    second ?_
  intro third
  rv_window third ex
  rw [top]
  refine ⟨access (by decide), ?_⟩
  erw [(h3.field 8 8 (by decide)).read_store, (h2.field 8 8 (by decide)).read_store,
    (h1.field 8 8 (by decide)).read_store, finish]
  rw [ite_eq_left (by decide)]
  rv_window third ex
  refine ⟨_, .refl, rfl, rfl, rfl, rfl, rfl, ?_, slot, rfl, rfl, rfl⟩
  intro j hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> rfl

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
