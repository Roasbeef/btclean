import BtcLean.Impl.ISA.LoopWitnessItems
import BtcLean.Impl.ISA.RV64.WitnessStartAsk

/-!
  # The premises of a call of verifyWitnessProgram on RV64

  Checked claims:
  * `Asked.now`: the words of the program stay in the engine as long as the inputs
    keep their values.
-/

namespace BtcLean.Impl.ISA.RV64.WitnessStart

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Handler (Stage home)
open BtcLean.Impl.ISA.Loop (Witnessed)
open BtcLean.Impl.ISA.Multisig (Seen)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The premises of a call. The builder of the key hash script may use `e` bytes of
stack for its calls, and the hash function `depth` bytes. The amount `turn` pays for
the errors of the parser, and `copy` for a copy of the stack. -/
structure Asked (A : Ask) (lib : Library) (e depth fee turn copy : Nat) : Prop where
  /-- The code and the library, for more inputs and in a later memory. -/
  code : ∀ J m, (∀ x, A.G.I x → m x = A.G.start x) → StartCode (A.G.later J m) lib e depth fee
  /-- The stack, the goroutine and the main stack. -/
  stage : Stage A.G ⟨A.f + word 384, 384 + A.d, 48⟩ A.G.start
  /-- The stack covers all callees. -/
  deep : 328 ≤ A.d ∧ e + 144 ≤ A.d ∧ depth ≤ A.d
  /-- The return address is even. -/
  even : A.link &&& ~~~1 = A.link
  /-- The engine can be written. -/
  engine : Span A.G.p.writable A.G.vm 440
  /-- It holds a version-zero program. -/
  known : Known A.G.p A.G.start A.G.vm A.prog A.program.length
  /-- The words of the program are inputs. -/
  fields : Span A.G.I (A.G.vm + 384) 32
  /-- The version of the output script is zero. -/
  version : Span A.G.I (A.G.vm + 80) 2 ∧ readLE A.G.start (A.G.vm + 80) 2 = 0
  /-- The program. -/
  program : Span (Seen A.G.p A.G.I) A.prog A.program.length ∧
    ∀ i (h : i < A.program.length), A.G.start (A.prog + word i) = A.program[i].toBitVec
  /-- The program has a Go length. -/
  short : A.program.length < 2 ^ 63
  /-- The witness. -/
  witness : Witnessed A.G.p A.G.I A.G.start A.wit A.items
  /-- The main stack has room for its items. -/
  few : A.items.length ≤ 1000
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
  /-- A valid assertion cache is there for each memory with room for the key hash
  script. -/
  cached : ∀ m, WitnessKeyHash.payCost A.G.H ≤ A.G.H.room m → writerAssert.Cached A.G.p A.G.H m
  /-- The errors of the parser. -/
  turns : ∀ n ≤ 128, A.G.H.charge n + A.G.H.charge 24 ≤ turn
  /-- A copy of the stack. -/
  copies : ∀ n ≤ 1000, A.G.H.charge (24 * n) ≤ copy
  /-- There is enough heap. -/
  rich : WitnessKeyHash.payCost A.G.H + turn + A.G.H.charge 96 + A.G.H.charge 24 + copy +
    A.G.H.charge 24 ≤ A.G.H.room A.G.start

variable {A : Ask} {lib : Library} {e depth fee turn copy : Nat} {m : Memory}

/-- The engine still holds the program. -/
theorem Asked.now (H : Asked A lib e depth fee turn copy)
    (same : ∀ x, A.G.I x → m x = A.G.start x) :
    Known A.G.p m A.G.vm A.prog A.program.length ∧ readLE m (A.G.vm + 80) 2 = 0 := by
  have at_ (o : Nat) (fits : o + 8 ≤ 32) :
      readLE m (A.G.vm + 384 + word o) 8 = readLE A.G.start (A.G.vm + 384 + word o) 8 :=
    Taproot.read_kept same (H.fields.field o 8 fits)
  have one := at_ 0 (by decide)
  have two := at_ 8 (by decide)
  have three := at_ 16 (by decide)
  rw [show A.G.vm + 384 + word 0 = A.G.vm + 384 from BitVec.add_zero _] at one
  rw [show A.G.vm + 384 + word 8 = A.G.vm + 392 from BitVec.add_assoc _ _ _] at two
  rw [show A.G.vm + 384 + word 16 = A.G.vm + 400 from BitVec.add_assoc _ _ _] at three
  have k := H.known
  exact ⟨⟨k.1, k.2.1, two.trans k.2.2.1, k.2.2.2.1, three.trans k.2.2.2.2.1,
    one.trans k.2.2.2.2.2⟩, (Taproot.read_kept same H.version.1).trans H.version.2⟩

end BtcLean.Impl.ISA.RV64.WitnessStart
