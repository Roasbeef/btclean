import BtcLean.Impl.ISA.LoopWitnessItems
import BtcLean.Impl.ISA.RV64.WitnessStartAsk

/-!
  # What a call of verifyWitnessProgram finds in the engine on RV64

  Checked claims:
  * `Seated`: the code, the frame, the witness, the main stack and the list of scripts,
    for every kind of program.
-/

namespace BtcLean.Impl.ISA.RV64.WitnessStart

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Handler (Stage home)
open BtcLean.Impl.ISA.Loop (Witnessed)
open BtcLean.Impl.ISA.Multisig (Seen)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- What the call finds in the engine for every kind of program. The builder of the key
hash script may use `e` bytes of stack for its calls, and the hash function `depth`
bytes. -/
structure Seated (A : Ask) (lib : Library) (e depth fee : Nat) : Prop where
  /-- The code and the library, for more inputs and in a later memory. -/
  code : ∀ J m, (∀ x, A.G.I x → m x = A.G.start x) → StartCode (A.G.later J m) lib e depth fee
  /-- The stack, the goroutine and the main stack. -/
  stage : Stage A.G ⟨A.f + word 384, 384 + A.d, 48⟩ A.G.start
  /-- The stack covers all callees. -/
  deep : 328 ≤ A.d ∧ e + 144 ≤ A.d ∧ depth ≤ A.d
  /-- The engine can be written. -/
  engine : Span A.G.p.writable A.G.vm 440
  /-- The witness. -/
  witness : Witnessed A.G.p A.G.I A.G.start A.wit A.items
  /-- btcd reads at most 4,000,000 items from the network. -/
  few : A.items.length < 2 ^ 29
  /-- The number of items that are on it now. -/
  before : ∃ k ≤ 1000, readLE A.G.start (A.G.vm + 296) 8 = word k
  /-- The list of scripts. -/
  list : NewEngine.SliceAt A.G.start (A.G.vm + 128) A.table (word A.count) (word A.capacity) ∧
    A.table.toNat % 8 = 0 ∧ A.table.toNat + 24 * A.capacity ≤ 2 ^ 64
  /-- Its entries. -/
  records : Span (Seen A.G.p A.G.I) A.table (24 * A.count)
  /-- The list has room for one more script, or it is full with two. -/
  space : (A.count = 2 ∧ A.capacity = 2) ∨ (A.count < A.capacity ∧ A.capacity < 2 ^ 31)
  /-- The function may write the header of the list and the free row. -/
  mine : ∀ r ∈ A.own, GoOwned A.G.p A.G.H ⟨A.f + word 384, 384 + A.d, 48⟩ A.G.I r.1 r.2 A.G.start
  /-- They do not meet each other or the main stack. -/
  apart : A.own.Pairwise Apart ∧ ∀ r ∈ A.own, ∀ x, Hits r x → Outside (home A.G) x

end BtcLean.Impl.ISA.RV64.WitnessStart
