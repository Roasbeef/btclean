import BtcLean.Impl.ISA.X86.VerifyUnlockCommitment

/-!
  # The x86-64 GetScriptOp call on the 20-byte commitment

  The first data-bearing read of the locking script starts with
  a nil vector. The old digest temporary is no longer live. The
  reader can allocate the same address for this separate copy.

  Checked claims:
  * The deterministic service meets the reader allocation contract.
  * The actual linked read reaches +533 with a fresh copy of
    the 20 bytes followed by OP_EQUALVERIFY and OP_CHECKSIG.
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

/-- The three occupied payloads in the deterministic heap precede
the next available payload address. -/
theorem Writing.earlier {first second : Script.Token}
    (h : Writing sig hash first.data second.data array ptr address fresh last ctor back call)
    (seq : Spend.PushSequence sig [first, second]) (size : hash.length = 20) :
    array = headers 4 ∧ Earlier live (hashItems ptr address fresh first.data second.data) := by
  obtain ⟨slots, rfl, prior⟩ := h.pool seq size
  exact ⟨slots, prior.append (by simp) ((Hash160.hash160_length second.data).le.trans
    (by decide))⟩

omit supplied in
/-- The released temporary can serve a new reader allocation
without overlapping any live item or its array. -/
theorem literalRuntime (earlier : Earlier live items) (depth : items.length = 3)
    (slots : array = headers 4) (loop : State) :
    Eval.Payload.Runtime permissions (occupied live array 4 items) respond
      coreAMD64EvalScriptBase sp low loop := by
  subst array
  intro call _ pc _ top link n pos bound arg
  exact ⟨_, readAt pc top link arg bound, VerifyPairExample.resumed _ _ _,
    Core.SequencePool.reader_fresh (cap := 0) access
      (earlier.belowReader (by omega) (by decide)) (by decide) pos bound⟩

/-- The real reader allocated the 20-byte buffer, returned through its
checked link and published a copy of the selected commitment. -/
def LiteralRead (hash : List UInt8) (array : Word) (items : Items) (loop ready : State) : Prop :=
  let keep := occupied live array 4 items
  Eval.Payload.Allocated permissions keep respond coreAMD64EvalScriptBase sp low (reader 20)
    20 loop ready ∧
  Eval.Payload.Read permissions keep coreAMD64EvalScriptBase sp low 0x6000
    (registers 6) (data + 2) (reader 20) ⟨20, hash⟩ loop.mem ready ∧ Supply ready.mem 3

/-- The checked reader follows the direct push, allocates through
the actual caller and returns the original twenty bytes. -/
theorem AtCommitment.read
    (entry : AtCommitment hash signature key ptr address array fresh ended loop)
    (slots : array = headers 4) (earlier : Earlier live (hashItems ptr address fresh signature key))
    (size : hash.length = 20) :
    ∃ ready, LiteralRead hash array (hashItems ptr address fresh signature key) loop ready := by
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
  have runtime := literalRuntime earlier (by simp [hashItems]) slots loop
  have run := Eval.Payload.read (f := loop.flags) (response := respond)
    (live := occupied live array 4 (hashItems ptr address fresh signature key))
    code (readable (by decide))
    (writable (by decide) (by decide)) path.regs.1 path.regs.2.1 frame.refs
    (by rw [path.regs.2.2]; exact last) (by rw [path.regs.2.2]; exact readable (by decide))
    (by rw [path.regs.2.2]; exact readable (by decide)) ex rd entry.rest path.iter safe
    (separate (by decide) (by decide) (by decide)) (literalRead size)
    (by simp [size]) (by simp [size]) entry.empty
    (env.extend fun _ h => .inl (.inl h))
    (by rw [← path.pc, ← path.tls]; exact runtime)
  rw [← path.pc, ← path.tls] at run
  obtain ⟨buf, t, path', state⟩ := run
  change Eval.Payload.Allocated _ _ _ _ _ _ _ hash.length loop t at path'
  rw [size] at path'
  obtain ⟨rfl, supply⟩ := entry.supply.reader (by decide) path'
  rw [path.regs.2.2, path.tls] at state
  exact ⟨t, path', state, supply⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
