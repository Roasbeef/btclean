import BtcLean.Impl.ISA.RV64.LegacyEnv
import BtcLean.Impl.ISA.Spend.BodyMoved
import BtcLean.Impl.ISA.Spend.BodyWitness
import BtcLean.Impl.ISA.WitnessFixture
import BtcLean.Impl.ISA.X86.ModelSeat

/-!
  # A memory at the entry of Execute for a witness program on x86-64

  The memory of the example gets the witness of the selected input, the cached hashes of the
  transaction, and the engine that NewEngine makes for an output with a witness program. The
  input script is empty, so Execute starts with the output script. The witness lies above the
  stack.

  Checked claims:
  * The program, the scripts and the transaction are still there.
  * The transaction in the engine is the one of the example, and its record for the selected
    input refers to the witness.
-/

namespace BtcLean.Impl.ISA.X86.Model

open BtcLean.Serialize
open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Multisig (Seen)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment)
open BtcLean.Impl.ISA.Spend (flagWord)
open BtcLean.Impl.ISA.Spend.TxFixture (BodyAt Held Loader Misses Slice)
open BtcLean.Impl.ISA.Spend.TxRead (Spans Aligned Sized SameHeader count)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.WitnessFixture (Room)

/-- The address of the witness. It lies above the stack. -/
def ledge : Word := 0x7e0000000000

/-- The first memory with the witness of the input `i`. The input script is empty, unless the
program is inside P2SH. -/
def laden (body : TxBody) (i : Nat) (input : TxIn) (pk : List UInt8)
    (items : List (List UInt8)) (sig : List UInt8 := []) : Memory :=
  Segment.loadWith (start body i input sig pk) (WitnessFixture.parts ledge body items)

/-- The word `k` of the engine and of the list of scripts behind it. The output script has
`size` bytes, and its witness program starts with the third one. -/
def nativeWord (base : Memory) (flags : Script.Flags) (index size : Nat) (amount : Word)
    (k : Nat) : Word :=
  if k = 0 then flagWord flags
  else if k ≤ 8 then readLE base (0x2000 + BitVec.ofNat 64 (8 * (k - 1))) 8
  else if k = 9 then word index
  else if k = 12 then WitnessFixture.cache ledge
  else if k = 16 then spot 55
  else if k = 17 ∨ k = 18 then 2
  else if k = 19 then 1
  else if k = 22 ∨ k = 58 then 0x9000
  else if k = 23 ∨ k = 24 ∨ k = 59 ∨ k = 60 then word size
  else if k = 26 then 0xffffffff
  else if k = 36 then spot 61
  else if k = 38 then word 1003
  else if k = 40 then spot 3070
  else if k = 42 then word 1000
  else if k = 49 then 0x9002
  else if k = 50 ∨ k = 51 then word (size - 2)
  else if k = 52 then amount
  else if k = 55 then 0xc000
  else 0

/-- The memory at the entry of Execute. -/
def nativeBoard (body : TxBody) (i : Nat) (input : TxIn) (pk : List UInt8)
    (items : List (List UInt8)) (flags : Script.Flags) (amount : Word) : Memory :=
  ground (nativeWord (laden body i input pk items) flags i pk.length amount)
    (laden body i input pk items)

/-- What the program reads and never writes: the memory below the arena without the records of
the allocator, the stack bound of the goroutine, and the witness. -/
def Stored (x : Word) : Prop :=
  (x.toNat < 0x4000000 ∨ 0x79fffffffff8 ≤ x.toNat ∧ x.toNat < 0x7a0000000000) ∧
    ¬arena.Record x ∨ 0x7e0000000000 ≤ x.toNat ∧ x.toNat < 0x800000000000

variable {body : TxBody} {i n : Nat} {input : TxIn} {sig pk : List UInt8} {a x : Word}
  {items : List (List UInt8)} {E : Nat → Word} {low m : Memory}

/-- These bytes are inputs of the loop. -/
theorem stored_settled (h : Stored x) : settled x :=
  h.elim (fun h => .inl (.inl h)) fun h => .inr (.inl h)

/-- The stack bound of the goroutine is one of them. -/
theorem guard_stored : Span Stored (thread + 16) 8 :=
  guard_held.mono fun _ h => .inl (lasting_low h)

/-- The engine and the stack do not change them. -/
theorem stored_same (h : Stored x) : ground E low x = low x := by
  rcases h with h | h
  · exact ground_same (h.1.elim (fun low => lasting low h.2) fun bound => lasting_guard bound)
  exact ground_high h.1

/-- A range outside the records is stored. -/
theorem Low.stored (h : Low a n) : Span (Seen permissions Stored) a n :=
  h.held.mono fun _ h => ⟨h.1, .inl (lasting_low h.2)⟩

/-- Below the stack, the witness changes only one slice. -/
theorem laden_same (r : Room ledge items) (few : x.toNat < 0x7e0000000000)
    (away : x.toNat < 0x4040 ∨ 0x4058 ≤ x.toNat) :
    laden body i input pk items sig x = start body i input sig pk x :=
  WitnessFixture.outside r few away

/-- The linked program is still there. -/
theorem rooted_native (r : Room ledge items) (h : Rooted x) :
    settled x ∧ ground E (laden body i input pk items sig) x = start body i input sig pk x := by
  have here : Stored x := .inl ⟨.inl (h.2.1.trans (by decide)), h.2.2⟩
  refine ⟨stored_settled here, (stored_same here).trans (laden_same r ?_ (.inr ?_))⟩
  · have := h.2.1
    omega
  exact Nat.le_trans (by decide) h.1

/-- The scripts are still there. -/
theorem script_native (r : Room ledge items) (base : 0x4058 ≤ a.toNat)
    (top : a.toNat + n ≤ 0xf000) :
    Span (Seen permissions settled) a n ∧ ∀ j < n,
      ground E (laden body i input pk items sig) (a + word j) =
        Spend.TxFixture.memory body i input sig pk segments (a + word j) := by
  have here := Low.stored (a := a) (n := n) (.inl (by omega))
  refine ⟨here.mono fun _ h => ⟨h.1, stored_settled h.2⟩, fun j lt => ?_⟩
  have at_ : (a + BitVec.ofNat 64 j).toNat = a.toNat + j := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  exact ((stored_same (here.2 j lt).2).trans (laden_same r (by omega) (.inr (by omega)))).trans
    (start_low (by omega))

/-- A memory that differs from the first one only in the slice of the witness, or above the
transaction, still holds the transaction. -/
theorem posted_below (l : Fits body i input sig pk) (same : ∀ x : Word, x.toNat < 0x4000000 →
      (x.toNat < 0x4040 ∨ 0x4058 ≤ x.toNat) → m x = start body i input sig pk x) :
    Spans (Seen permissions Stored) m 0x2000 ∧ Sized m 0x2000 ∧ Aligned m 0x2000 ∧
      Spend.TxRead.body m 0x2000 = body ∧
      count m (0x2000 + 8) = body.inputs.val.length ∧
        Spend.TxRead.entry m (0x2000 + 8) i = 0x4000 := by
  classical
  let first : Memory := fun x =>
    if Slice x.toNat then start body i input sig pk x else m x
  have load : Loader first body i input sig pk segments := { l with
    kept := fun x h => by
      refine Eq.trans ?_ (l.kept x h)
      change (if _ then _ else _) = _
      split
      · rfl
      rename_i away
      unfold Spend.TxFixture.Region at h
      unfold Slice at away
      exact same x (by omega) (by omega) }
  have seen : BodyAt first 0x2000 i body := load.complete
  have small : (body.inputs.val[i]'seen.valid).scriptSig.code.val.length ≤ 10000 := by
    rw [(List.getElem?_eq_some_iff.mp l.selected).choose_spec, l.script]
    exact l.sigSmall
  obtain ⟨spans, lined, full, eq, rest⟩ := seen.sliced (P := Seen permissions Stored)
    (heap := m) small (fun x away => (ite_eq_right away).symm)
    (by unfold Misses; decide) (by decide) (Low.stored (.inl (by decide))) fun x h => by
      unfold Held at h
      have here : Low x 1 := by unfold Low; omega
      simpa using here.stored.2 0 (by decide)
  exact ⟨spans, ⟨full, by rw [eq]; exact l.bounds.short⟩, lined, eq, rest⟩

/-- With the witness, the memory still holds the transaction. -/
theorem posted_native (l : Fits body i input sig pk) (r : Room ledge items) :
    Spans (Seen permissions Stored) (laden body i input pk items sig) 0x2000 ∧
      Sized (laden body i input pk items sig) 0x2000 ∧
      Aligned (laden body i input pk items sig) 0x2000 ∧
      Spend.TxRead.body (laden body i input pk items sig) 0x2000 = body ∧
      count (laden body i input pk items sig) (0x2000 + 8) = body.inputs.val.length ∧
        Spend.TxRead.entry (laden body i input pk items sig) (0x2000 + 8) i = 0x4000 :=
  posted_below l fun _ low away => laden_same r (by omega) away

/-- An engine that holds the eight header words of a stored transaction holds the
transaction. -/
theorem engine_body (head : ∀ k < 8, E (k + 1) = readLE low (0x2000 + BitVec.ofNat 64 (8 * k)) 8)
    (spans : Spans (Seen permissions Stored) low 0x2000) (sized : Sized low 0x2000)
    (lined : Aligned low 0x2000) :
    Spans (Seen permissions settled) (ground E low) (spot 0 + 8) ∧
      Sized (ground E low) (spot 0 + 8) ∧ Aligned (ground E low) (spot 0 + 8) ∧
      Spend.TxRead.body (ground E low) (spot 0 + 8) = Spend.TxRead.body low 0x2000 ∧
      count (ground E low) (spot 0 + 16) = count low (0x2000 + 8) ∧
        ∀ j < count low (0x2000 + 8),
          Spend.TxRead.entry (ground E low) (spot 0 + 16) j =
            Spend.TxRead.entry low (0x2000 + 8) j := by
  have same (x : Word) (h : Seen permissions Stored x) : ground E low x = low x :=
    stored_same h.2
  have moved : SameHeader (ground E low) 0x2000 (spot 0 + 8) := fun k => by
    have lt := k.isLt
    have one := spans.header.field (8 * k.val) 8 (by omega)
    refine Eq.trans ?_ (Spans.keep same one).symm
    rw [show spot 0 + 8 + BitVec.ofNat 64 (8 * k.val) = spot 0 + word (8 * (k.val + 1)) by
      rw [BitVec.add_assoc, show (8 : Word) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add,
        Nat.mul_succ, Nat.add_comm 8], ground_word (by omega)]
    exact head _ lt
  have pointer : readLE (ground E low) (spot 0 + 16) 8 = readLE low (0x2000 + 8) 8 :=
    (moved 1).trans (Spans.keep same (spans.header.field 8 8 (by decide)))
  have size : count (ground E low) (spot 0 + 16) = count low (0x2000 + 8) :=
    congrArg BitVec.toNat
      ((moved 2).trans (Spans.keep same (spans.header.field 16 8 (by decide))))
  refine ⟨moved.spans (RV64.Legacy.spans_mono (fun _ h => ⟨h.1, stored_settled h.2⟩)
      (spans.kept same)) ?_, moved.sized (sized.kept same spans),
    moved.aligned (RV64.Legacy.aligned_after same spans lined) (by decide),
    moved.body.trans (spans.body same), size, fun j lt => ?_⟩
  · refine seat_reach (by decide) fun x lo hi => .inr (.inr (.inl ?_))
    have at_ : (spot 0 + 8).toNat = 0x4000008 := by decide
    omega
  have slot := spans.ins.field (8 * j) 8 (by omega)
  rw [Spend.TxRead.entry, Spend.TxRead.entry, pointer]
  exact Spans.keep same slot

end BtcLean.Impl.ISA.X86.Model
